import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s22784 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214463926324) (lf 57349) (lf 57349)) (node (lf 57728185999397) (lf 8264952085320225423400) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114947084) (lf 666607517010395144) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 134705476960436)) (node (node (lf 9740205152083657170948) (lf 1144001176435408926) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 4362461225) (lf 8265006135112823734324) (lf 4362461225) (lf 4362461225)) (node (lf 53332287348761) (lf 101165002326036) (lf 53332287348761) (lf 53332287348761)) (lf 3244301)) (node (node (lf 1204243) (lf 11543085080) (lf 1204243) (lf 1204243)) (node (lf 499739) (lf 10403020812) (lf 499739) (lf 499739)) (node (lf 1826975) (lf 13153910852) (lf 1826975) (lf 1826975)) (lf 3490139)) (node (node (lf 846763051944411276) (lf 954848888547278876) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 614467) (lf 91269867634726) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 972878680488017976) (lf 16040927463) (lf 16040927463)) (lf 548888))) (node (node (node (lf 1597579) (lf 109964249628744) (lf 1597579) (lf 1597579)) (node (lf 828755251310133384) (lf 8265105207707556298792) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14430150867) (lf 140746616209416) (lf 14430150867) (lf 14430150867)) (lf 2056427)) (node (node (lf 11476770955) (lf 1008905282241953844) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 954868679756578880) (lf 31339638464533) (lf 31339638464533)) (node (lf 761931) (lf 1153002877057892372) (lf 761931) (lf 761931)) (lf 3490079)) (node (node (lf 83418980840614172431630340) (lf 13422362648) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227824150015983770) (lf 882790749048438804) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 15570108496) (lf 843877) (lf 843877)) (lf 3277173)) (node (node (lf 319523) (lf 9371702681051725103134) (lf 319523) (lf 319523)) (node (lf 12027736550504451858498) (lf 107762542051396) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040960235) (lf 1098986069003206724) (lf 16040960235) (lf 16040960235)) (lf 10940022812))) (node (node (node (lf 10000343173) (lf 14227767363) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238057828838834188) (lf 8265006130714777223212) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311307415701) (lf 1044909887320539144) (lf 119311307415701) (lf 119311307415701)) (lf 1056895)) (node (node (lf 95118293082253) (lf 17046831230) (lf 95118293082253) (lf 95118293082253)) (node (lf 9002839869819446395028) (lf 139651399532616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056395) (lf 1062931982679932950) (lf 2056395) (lf 2056395)) (lf 3522875)) (node (node (lf 118208171532435) (lf 6641539521041959993372) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058205) (lf 16845684774) (lf 12685058205) (lf 12685058205)) (node (lf 1990819) (lf 130857722298476) (lf 1990819) (lf 1990819)) (lf 3539325)) (node (node (lf 99517145063557) (lf 7084360459103108497438) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874309) (lf 138004279394374) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523735087) (lf 1153040260453302352) (lf 8523735087) (lf 8523735087)) (lf 1144003926154002462))) (node (node (node (lf 4764852231) (lf 92368640737304) (lf 4764852231) (lf 4764852231)) (node (lf 4228243495) (lf 864786791067549742) (lf 4228243495) (lf 4228243495)) (node (lf 103366625961301253300994070) (lf 127552744914956) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17248813248)) (node (node (lf 96216999387271) (lf 1008893184392282136) (lf 96216999387271) (lf 96216999387271)) (node (lf 1107989974287270038) (lf 16845438984) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14832803997) (lf 11140726822) (lf 14832803997) (lf 14832803997)) (lf 3293511)) (node (node (lf 48932092846089) (lf 94568469331996) (lf 48932092846089) (lf 48932092846089)) (node (lf 12819226783) (lf 16846323828) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 9445777891021384646692) (lf 16443613413) (lf 16443613413)) (lf 1335440)) (node (node (lf 15503581351) (lf 117658348077086) (lf 15503581351) (lf 15503581351)) (node (lf 1044953874296242312) (lf 138005219033168) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1056877) (lf 900814494413422636)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12080930868) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766601) (lf 8265006128515753967656) (lf 7046766601) (lf 7046766601)) (node (lf 16040845455) (lf 675614716265152520) (lf 16040845455) (lf 16040845455)) (lf 1684415537856004198)) (node (node (lf 110510650499205) (lf 11275468840) (lf 110510650499205) (lf 110510650499205)) (node (lf 368681) (lf 109963242962996) (lf 368681) (lf 368681)) (node (lf 48933972287513) (lf 134150351650836) (lf 48933972287513) (lf 48933972287513)) (lf 3211543)) (node (node (lf 12013707411) (lf 1008901980485435416) (lf 12013707411) (lf 12013707411)) (node (lf 1548467) (lf 882790748511567884) (lf 1548467) (lf 1548467)) (node (lf 12986944728738600517712) (lf 129755526299716) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408225)) (node (node (lf 8117414155484147122316) (lf 117658213859356) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 1130531060959739942) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 1098979471933440056) (lf 16040911015) (lf 16040911015)) (lf 878294296783290396))) (node (node (node (lf 1089541) (lf 13423370312) (lf 1089541) (lf 1089541)) (node (lf 1044936279962452104) (lf 9371954888128416448552) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16309182611) (lf 747672310303211528) (lf 16309182611) (lf 16309182611)) (lf 2089087)) (node (node (lf 7453250302387237781643) (lf 1008911879311720512) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93089501971846011145191444) (lf 7896161332227578953792) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827037) (lf 107762206408726) (lf 1827037) (lf 1827037)) (lf 3227941)) (node (node (lf 117108525670533) (lf 139646433067032) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575901) (lf 137998642053140) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 16509747280) (lf 1925349) (lf 1925349)) (lf 3277175)) (node (node (lf 1368227) (lf 774706002426953758) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 1130531062973005892) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 118753162035270) (lf 15772246187) (lf 15772246187)) (lf 1144000075715338268))) (node (node (node (lf 11074117765) (lf 14362001475) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 109962706092076) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117540287063797563540) (lf 1044909887320621064) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8658083905)) (node (node (lf 774698310208405636) (lf 783712100156669976) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12416606359) (lf 15033172044) (lf 12416606359) (lf 12416606359)) (node (lf 6510321749) (lf 91270471270436) (lf 6510321749) (lf 6510321749)) (lf 3506497)) (node (node (lf 14429708439) (lf 86871887822876) (lf 14429708439) (lf 14429708439)) (node (lf 4362592287) (lf 16845930564) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 135255903092846) (lf 7047258181) (lf 7047258181)) (lf 3506559)) (node (node (lf 6641602578041397330052) (lf 9371756724247253647390) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259970569) (lf 138005219033158) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718439) (lf 1071986461069115472) (lf 17114718439) (lf 17114718439)) (lf 810740295393411107))) (node (node (node (lf 9597689991) (lf 109960827043864) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 105564793733166) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415255) (lf 828739302619283468) (lf 135804250415255) (lf 135804250415255)) (lf 3219847)) (node (node (lf 11745239183) (lf 810740295393411096) (lf 11745239183) (lf 11745239183)) (node (lf 1515577) (lf 137997836664840) (lf 1515577) (lf 1515577)) (node (lf 6510338079) (lf 130853024677926) (lf 6510338079) (lf 6510338079)) (lf 3391829)) (node (node (lf 253979) (lf 95667980976156) (lf 253979) (lf 253979)) (node (lf 4362592313) (lf 17181925504) (lf 4362592313) (lf 4362592313)) (node (lf 16443547813) (lf 882796791798988838) (lf 16443547813) (lf 16443547813)) (lf 107212852920344)) (node (node (lf 31338833174565) (lf 139648580960286) (lf 31338833174565) (lf 31338833174565)) (node (lf 1925323) (lf 1130537661385048152) (lf 1925323) (lf 1925323)) (lf 1056849) (lf 107213927055404)))) (node (node (node (node (lf 1335429) (lf 954868679756505152) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 7822320299542938452008) (lf 128104447402149) (lf 128104447402149)) (node (lf 130856783528078) (lf 107761266884616) (lf 130856783528078) (lf 130856783528078)) (lf 17114783987)) (node (node (lf 900799099506311300) (lf 864785696119324716) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1482931) (lf 8265096207105371308084) (lf 1482931) (lf 1482931)) (node (lf 119311441764553) (lf 747678907372978196) (lf 119311441764553) (lf 119311441764553)) (lf 3424537)) (node (node (lf 7748434236364146507923) (lf 12080021528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564851) (lf 1062934733606715404) (lf 1564851) (lf 1564851)) (node (lf 12987084341976316444752) (lf 655430) (lf 12987084341976316444752) (lf 12987084341976316444752)) (lf 3539297)) (node (node (lf 10551960982613777399822) (lf 6346436652957855711262) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 1130534359494672422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282128667113555558440) (lf 107757508804676) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 900805692213452828))) (node (node (node (lf 4630585349) (lf 123156241842252) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 9371729710346070769708) (lf 15772000427) (lf 15772000427)) (node (lf 64327403610133) (lf 828737103596027912) (lf 64327403610133) (lf 64327403610133)) (lf 14093884494345342271550)) (node (node (lf 42333143932933) (lf 13422952520) (lf 42333143932933) (lf 42333143932933)) (node (lf 101716973625493) (lf 9371909865326282195008) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810587) (lf 129752439291926) (lf 1810587) (lf 1810587)) (lf 3260711)) (node (node (lf 954862087519248530) (lf 1144030862041055256) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 499765) (lf 1130511268676403222) (lf 499765) (lf 499765)) (node (lf 1925351) (lf 130856380121176) (lf 1925351) (lf 1925351)) (lf 3187075)) (node (node (lf 29140078370853) (lf 6641611579735509680158) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 1130537660042870852) (lf 40136939708425) (lf 40136939708425)) (node (lf 892973) (lf 134148203872326) (lf 892973) (lf 892973)) (lf 774708756708950046))) (node (node (node (lf 13221798021) (lf 15033172035) (lf 13221798021) (lf 13221798021)) (node (lf 846771849111306380) (lf 116559775957036) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002018649834291348) (lf 1107960283043332104) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 8657838145)) (node (node (lf 1171471) (lf 10469212184) (lf 1171471) (lf 1171471)) (node (lf 12416508055) (lf 123159530176596) (lf 12416508055) (lf 12416508055)) (node (lf 6241820749) (lf 118758262374436) (lf 6241820749) (lf 6241820749)) (lf 3195205)) (node (node (lf 31337759301653) (lf 7822176177757792567324) (lf 31337759301653) (lf 31337759301653)) (node (lf 8523341855) (lf 655387) (lf 8523341855) (lf 8523341855)) (node (lf 7315693605) (lf 6789149506826970382372) (lf 7315693605) (lf 7315693605)) (lf 85771571191836)) (node (node (lf 8412526040113556504708) (lf 8265006123018195828766) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745161) (lf 127553751547984) (lf 57730333745161) (lf 57730333745161)) (node (lf 1144045712696983726) (lf 1153056753127964752) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 954870334661230632))) (node (node (node (lf 11208351879) (lf 810733704497758236) (lf 11208351879) (lf 11208351879)) (node (lf 855780147877691534) (lf 11677564974) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1108004270019068054) (lf 1098955282677628940) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3416479)) (node (node (lf 6420178585566483398790) (lf 1008898681950502936) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737953443865) (lf 1044920334828765192) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101321431) (lf 12348604472) (lf 15101321431) (lf 15101321431)) (lf 3359063)) (node (node (lf 1269899) (lf 98966515908636) (lf 1269899) (lf 1269899)) (node (lf 106115624304824) (lf 90170355925028) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274567) (lf 9445705834526858215462) (lf 7047274567) (lf 7047274567)) (lf 94568939094040)) (node (node (lf 7046766631) (lf 8264916056523206393896) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921869) (lf 1130533264412213352) (lf 44535388921869) (lf 44535388921869)) (lf 16577880275) (lf 864786796906020910)))) (node (node (node (node (lf 1335431) (lf 13087801408) (lf 1335431) (lf 1335431)) (node (lf 101716168319113) (lf 954855485617045544) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436448841) (lf 127552476479496) (lf 5436448841) (lf 5436448841)) (lf 16577781975)) (node (node (lf 900812294115631236) (lf 1144008873016803372) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1990835) (lf 123157382692916) (lf 1990835) (lf 1990835)) (node (lf 119311374647496) (lf 972858889278717972) (lf 119311374647496) (lf 119311374647496)) (lf 3490077)) (node (node (lf 29139004497941) (lf 1008911876090232856) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466523) (lf 1130537656284774412) (lf 1466523) (lf 1466523)) (node (lf 1153045214564942040) (lf 15972810822) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211625)) (node (node (lf 999903581552459918) (lf 756691603917439006) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 954873085387358340) (lf 138001057972280) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1049465172316979368) (lf 972885277557784644) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 954852741669879836))) (node (node (node (lf 2483200005) (lf 1597516) (lf 2483200005) (lf 2483200005)) (node (lf 3020201997) (lf 8264952087519248678956) (lf 3020201997) (lf 3020201997)) (node (lf 119311307530437) (lf 8707745983091911983112) (lf 119311307530437) (lf 119311307530437)) (lf 9445881521099733975230)) (node (node (lf 95117487743115) (lf 1144030863249358932) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322458773) (lf 13422395464) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826971) (lf 882787995705966614) (lf 1826971) (lf 1826971)) (lf 3195187)) (node (node (lf 1237015) (lf 1144037459110920216) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 1130533258909286422) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 129757942218856) (lf 1990891) (lf 1990891)) (lf 3416479)) (node (node (lf 88255274414891845003001860) (lf 7895990176750040891422) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333745223) (lf 16844980294) (lf 57730333745223) (lf 57730333745223)) (node (lf 130307833233580) (lf 1044953867785797712) (lf 130307833233580) (lf 130307833233580)) (lf 963857187447791646))) (node (node (node (lf 2617319431) (lf 17046683715) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763625100) (lf 7896017207143898185774) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426915254295) (lf 666609716033650700) (lf 65426915254295) (lf 65426915254295)) (lf 17249059008)) (node (node (lf 87420906365067) (lf 783713199668314136) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819161239) (lf 139653010145376) (lf 12819161239) (lf 12819161239)) (node (lf 6241755165) (lf 135250937036836) (lf 6241755165) (lf 6241755165)) (lf 3162439)) (node (node (lf 48932092846103) (lf 9371702679952213475356) (lf 48932092846103) (lf 48932092846103)) (node (lf 17114341567) (lf 15570526312) (lf 17114341567) (lf 17114341567)) (node (lf 15906709733) (lf 9445480653445977653284) (lf 15906709733) (lf 15906709733)) (lf 109960827043907)) (node (node (lf 10847144904496058220550) (lf 954849988058906654) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668906121) (lf 138004682096720) (lf 128107668906121) (lf 128107668906121)) (node (lf 1056879) (lf 9003083094431732973676) (lf 1056879) (lf 1056879)) (lf 13087604776))) (node (node (node (lf 9740205143286557491204) (lf 810734804009386014) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071961176664227982) (lf 123156980039726) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332287348821) (lf 972855590743834638) (lf 53332287348821) (lf 53332287348821)) (lf 3211529)) (node (node (lf 79724123619464) (lf 864785690750451736) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953526441) (lf 1130534357481406472) (lf 12953526441) (lf 12953526441)) (node (lf 1827031) (lf 129754720993336) (lf 1827031) (lf 1827031)) (lf 3359067)) (node (node (lf 10478164998020038606868) (lf 105563585773596) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 140750441922744) (lf 1062939682415673380) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449927719) (lf 7969876246530466807864) (lf 7449927719) (lf 7449927719)) (lf 5100822552)) (node (node (lf 3825541157) (lf 7084360464600666636328) (lf 3825541157) (lf 3825541157)) (node (lf 59928551661581) (lf 1130534364192292972) (lf 59928551661581) (lf 59928551661581)) (lf 13724904574675183108148) (lf 1008901984982138926))))) (node (node (node (node (node (lf 90119) (lf 954862087988478004) (lf 90119) (lf 90119)) (node (lf 57727112224777) (lf 98967321215016) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939107644646129676) (lf 82472499068936) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2023543)) (node (node (lf 92918464454791) (lf 774711504548495400) (lf 92918464454791) (lf 92918464454791)) (node (lf 385065) (lf 105565196386356) (lf 385065) (lf 385065)) (node (lf 48934106505241) (lf 9932767252) (lf 48934106505241) (lf 48934106505241)) (lf 3244303)) (node (node (lf 1543675923) (lf 1144008871808172056) (lf 1543675923) (lf 1543675923)) (node (lf 516147) (lf 738675560435449868) (lf 516147) (lf 516147)) (node (lf 17114587295) (lf 13153992772) (lf 17114587295) (lf 17114587295)) (lf 3539291)) (node (node (lf 990878240020267148) (lf 10469605404) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 680003) (lf 137999850012710) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 1044936275599687736) (lf 16577798375) (lf 16577798375)) (lf 1597464))) (node (node (node (lf 1335443) (lf 954873077803057219) (lf 1335443) (lf 1335443)) (node (lf 1044936279962468516) (lf 117659019165736) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16309199059) (lf 8707601867903835865096) (lf 16309199059) (lf 16309199059)) (lf 8658002029)) (node (node (lf 13624254603) (lf 12080775220) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864357) (lf 963875879145537600) (lf 64325255864357) (lf 64325255864357)) (node (lf 778323) (lf 9003056024455457079316) (lf 778323) (lf 778323)) (lf 3522847)) (node (node (lf 99516339626131) (lf 117653516156952) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548349) (lf 1130511268542185492) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 15838576720) (lf 942181) (lf 942181)) (lf 3162487)) (node (node (lf 352291) (lf 6420241643651337650206) (lf 352291) (lf 352291)) (node (lf 12027664485213765386246) (lf 138001863278660) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906726059) (lf 1107993268392165444) (lf 15906726059) (lf 15906726059)) (lf 10469531676))) (node (node (node (lf 11074084997) (lf 14228676692) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 105564659515436) (lf 95119232770189) (lf 95119232770189)) (node (lf 134704738771093) (lf 1062924286098456584) (lf 134704738771093) (lf 134704738771093)) (lf 8658083937)) (node (node (lf 95118293049477) (lf 711654505045000216) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857884217955877012) (lf 963886874261880908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1663131) (lf 1107967979624726550) (lf 1663131) (lf 1663131)) (lf 3350935)) (node (node (lf 14429642899) (lf 7084261378811794538524) (lf 14429642899) (lf 14429642899)) (node (lf 12684992669) (lf 12349300792) (lf 12684992669) (lf 12684992669)) (node (lf 8929278100447367282850) (lf 134156257230956) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359103)) (node (node (lf 125906229469349) (lf 810734799445983262) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120437257) (lf 129752774836294) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718443) (lf 1062977062656868432) (lf 17114718443) (lf 17114718443)) (lf 1144021518340046878))) (node (node (node (lf 2617434119) (lf 94567664025624) (lf 2617434119) (lf 2617434119)) (node (lf 3154436111) (lf 7822284274044454305838) (lf 3154436111) (lf 3154436111)) (node (lf 103367511432038939215151126) (lf 129751768203276) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162371)) (node (node (lf 9731956871) (lf 10603446296) (lf 9731956871) (lf 9731956871)) (node (lf 1107986675349635222) (lf 1130494775062216712) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1826911) (lf 118758396592166) (lf 1826911) (lf 1826911)) (lf 3342663)) (node (node (lf 10330573028832560988180) (lf 6641611578635998052380) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17114325167) (lf 16510050422) (lf 17114325167) (lf 17114325167)) (node (lf 15906676933) (lf 828753596270444582) (lf 15906676933) (lf 15906676933)) (lf 1179715)) (node (node (lf 8486285992611741450374) (lf 9371909846634584522782) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127557845983368) (lf 140754333728848) (lf 127557845983368) (lf 127557845983368)) (lf 893009) (lf 900814488306475052)))) (node (node (node (node (lf 1106053) (lf 13087703092) (lf 1106053) (lf 1106053)) (node (lf 57728185999369) (lf 105564391079976) (lf 57728185999369) (lf 57728185999369)) (node (lf 15973728458) (lf 90169080578056) (lf 15973728458) (lf 15973728458)) (lf 1684411689229664342)) (node (node (lf 110512261111941) (lf 1144006673993547816) (lf 110512261111941) (lf 110512261111941)) (node (lf 532525) (lf 954862082686812212) (lf 532525) (lf 532525)) (node (lf 53332287234073) (lf 135249863294996) (lf 53332287234073) (lf 53332287234073)) (lf 3277079)) (node (node (lf 14161191059) (lf 11677319192) (lf 14161191059) (lf 14161191059)) (node (lf 1548459) (lf 85221547048972) (lf 1548459) (lf 1548459)) (node (lf 12987084341976450695256) (lf 130855037943876) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3440993)) (node (node (lf 10551816850382935736334) (lf 9371909845535072895004) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 46734412161093) (lf 1062940781927301158) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 1153022668267192376) (lf 16577781927) (lf 16577781927)) (lf 783715955829489692))) (node (node (node (lf 872488965) (lf 1144024264971190339) (lf 872488965) (lf 872488965)) (node (lf 3154485291) (lf 139649252048936) (lf 3154485291) (lf 3154485291)) (node (lf 1744981) (lf 8707610875103090622472) (lf 1744981) (lf 1744981)) (lf 14093889002893308969054)) (node (node (lf 1155085) (lf 12886081600) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 116561118134336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810643) (lf 10066903062) (lf 1810643) (lf 1810643)) (lf 3309861)) (node (node (lf 117110136348821) (lf 963886874261880856) (lf 117110136348821) (lf 117110136348821)) (node (lf 532541) (lf 1044920335634071572) (lf 532541) (lf 532541)) (node (lf 1990885) (lf 17180917840) (lf 1990885) (lf 1990885)) (lf 3309943)) (node (node (lf 1400995) (lf 7895981169550786134046) (lf 1400995) (lf 1400995)) (node (lf 44535120453701) (lf 1062957274601717828) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234301610) (lf 127550328799302) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1144021518205829148))) (node (node (node (lf 13221601413) (lf 14362894422) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884133) (lf 963864884029259820) (lf 130304812884133) (lf 130304812884133)) (node (lf 9003002018649834406036) (lf 1062924286098538504) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 70927023611969)) (node (node (lf 774704907479523466) (lf 864776894657298456) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16577405107) (lf 17046683724) (lf 16577405107) (lf 16577405107)) (node (lf 6510321741) (lf 101166076067876) (lf 6510321741) (lf 6510321741)) (lf 3522881)) (node (node (lf 14429642887) (lf 9371657643955939688476) (lf 14429642887) (lf 14429642887)) (node (lf 8523358271) (lf 573467) (lf 8523358271) (lf 8523358271)) (node (lf 7047258149) (lf 140753461313646) (lf 7047258149) (lf 7047258149)) (lf 3539327)) (node (node (lf 8412526040113757855906) (lf 864777994974527518) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57730333810761) (lf 140754333728838) (lf 57730333810761) (lf 57730333810761)) (node (lf 140203773452463) (lf 1099008059235991632) (lf 140203773452463) (lf 140203773452463)) (lf 810740296400142376))) (node (node (node (lf 10134560903) (lf 1179672) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 109962840309806) (lf 131403384971407) (lf 131403384971407)) (node (lf 1108007568621101266) (lf 8707691942095406694412) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3227907)) (node (node (lf 10671480971) (lf 864783491727163416) (lf 10671480971) (lf 10671480971)) (node (lf 35737953542185) (lf 85221278613512) (lf 35737953542185) (lf 35737953542185)) (node (lf 8523604055) (lf 135251071254566) (lf 8523604055) (lf 8523604055)) (lf 3424597)) (node (node (lf 1286299) (lf 9371729701549977747484) (lf 1286299) (lf 1286299)) (node (lf 8657575993) (lf 747687708499165220) (lf 8657575993) (lf 8657575993)) (node (lf 15369543845) (lf 972868784883367974) (lf 15369543845) (lf 15369543845)) (lf 89620801110040)) (node (node (lf 22542605918217) (lf 7379472340983537303592) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663115) (lf 1153040260453302299) (lf 1663115) (lf 1663115)) (lf 7986913395) (lf 1008900885470511148)))) (node (node (node (node (lf 1597573) (lf 963875879145463872) (lf 1597573) (lf 1597573)) (node (lf 101716168335497) (lf 7896107275837910876200) (lf 101716168335497) (lf 101716168335497)) (node (lf 15973728398) (lf 9127378952) (lf 15973728398) (lf 15973728398)) (lf 140204310323415)) (node (node (lf 7379454313395251101828) (lf 900814493138354220) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12148170899) (lf 116560312827956) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509769) (lf 8707610881700160389140) (lf 123709622509769) (lf 123709622509769)) (lf 3375389)) (node (node (lf 1220629) (lf 1144013269854748696) (lf 1220629) (lf 1220629)) (node (lf 1564843) (lf 1130533258238197772) (lf 1564843) (lf 1564843)) (node (lf 141302345490649) (lf 14496235590) (lf 141302345490649) (lf 141302345490649)) (lf 3195235)) (node (node (lf 855771350710796430) (lf 6420223629252828135454) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115943859833552900) (lf 1153059504457252902) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108474212521) (lf 972885277557702724) (lf 128108474212521) (lf 128108474212521)) (lf 900827138327379996))) (node (node (node (lf 1409392645) (lf 123158389325900) (lf 1409392645) (lf 1409392645)) (node (lf 11745452171) (lf 810742496027377708) (lf 11745452171) (lf 11745452171)) (node (lf 64327135043605) (lf 882780299124572168) (lf 64327135043605) (lf 64327135043605)) (lf 141304358953199)) (node (node (lf 42334217805837) (lf 1179724) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025317) (lf 123158187999296) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827027) (lf 135249997512726) (lf 1827027) (lf 1827027)) (lf 3309863)) (node (node (lf 954862087049461892) (lf 14362001432) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094009373) (lf 85222218055702) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 134154915053656) (lf 1990887) (lf 1990887)) (lf 3219847)) (node (node (lf 88253503491431971867082756) (lf 7084333437505344225310) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933703852103) (lf 1130538759554515012) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315497005) (lf 135247849717830) (lf 7315497005) (lf 7315497005)) (lf 878307491057238046))) (node (node (node (lf 1105927) (lf 15033983072) (lf 1105927) (lf 1105927)) (node (lf 1062952877763674276) (lf 117659287601196) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1761367) (lf 1152996279988125704) (lf 1761367) (lf 1761367)) (lf 8657838145)) (node (node (lf 25840603750411) (lf 1144000075715018776) (lf 25840603750411) (lf 25840603750411)) (node (lf 16577405095) (lf 139652204838996) (lf 16577405095) (lf 16577405095)) (node (lf 761941) (lf 127554355527716) (lf 761941) (lf 761941)) (lf 3227973)) (node (node (lf 48929945346069) (lf 7895963154052764991516) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581247) (lf 1269840) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 8560036937906308562980) (lf 7852564549) (lf 7852564549)) (lf 107212853870620)) (node (node (lf 1368103) (lf 105563719991326) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 138004279394384) (lf 128107668906181) (lf 128107668906181)) (node (lf 909421) (lf 9445831962804215513176) (lf 909421) (lf 909421)) (lf 963877533915988008))) (node (node (node (lf 11208417415) (lf 900805697045331996) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260774) (lf 1144009971320061998) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108007568621101206) (lf 8707836057283482812428) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3514795)) (node (node (lf 79724190736521) (lf 11274616856) (lf 79724190736521) (lf 79724190736521)) (node (lf 1405154423310975000) (lf 1130531058946473992) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1843423) (lf 12348686392) (lf 1843423) (lf 1843423)) (lf 3408215)) (node (node (lf 1286173) (lf 864776895462899740) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151800) (lf 137999715713060) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 9445777892120896274470) (lf 7047274535) (lf 7047274535)) (lf 95660598911000)) (node (node (lf 31338833174537) (lf 7895990182247599030312) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162629) (lf 1071984265065775208) (lf 59928820162629) (lf 59928820162629)) (lf 9224480056519836713138) (lf 900815587818102830)))) (node (node (node (node (lf 1597575) (lf 1144019866924638272) (lf 1597575) (lf 1597575)) (node (lf 128105521160357) (lf 963862685006004264) (lf 128105521160357) (lf 128105521160357)) (node (lf 6510223437) (lf 129751499767816) (lf 6510223437) (lf 6510223437)) (lf 1144050111280365782)) (node (node (lf 1138699) (lf 864786795630952494) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 9371954894725486215220) (lf 1482805) (lf 1482805)) (node (lf 123159866687688) (lf 1044916484390387732) (lf 123159866687688) (lf 123159866687688)) (lf 3522845)) (node (node (lf 46731190542357) (lf 12885426200) (lf 46731190542357) (lf 46731190542357)) (node (lf 2056371) (lf 85221681184782) (lf 2056371) (lf 2056371)) (node (lf 140752589668572) (lf 16509747270) (lf 140752589668572) (lf 140752589668572)) (lf 3285391)) (node (node (lf 8191210140077751713934) (lf 7895963155152276619294) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026930679425286276) (lf 1044936279022436408) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108541313192) (lf 1044942872669454404) (lf 128108541313192) (lf 128108541313192)) (lf 954870333855924252))) (node (node (node (lf 4630683653) (lf 139646433067075) (lf 4630683653) (lf 4630683653)) (node (lf 7315234853) (lf 98967589650476) (lf 7315234853) (lf 7315234853)) (node (lf 119311307530389) (lf 9002893888271801679880) (lf 119311307530389) (lf 119311307530389)) (lf 9445881521099197104318)) (node (node (lf 95118293049483) (lf 14362476630) (lf 95118293049483) (lf 95118293049483)) (node (lf 6936804533563976614036) (lf 116561655005256) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728715) (lf 82468741365782) (lf 1728715) (lf 1728715)) (lf 3424565)) (node (node (lf 47830836387863) (lf 17046683672) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559213) (lf 11007123492) (lf 12953559213) (lf 12953559213)) (node (lf 1925315) (lf 130857453863016) (lf 1925315) (lf 1925315)) (lf 3441021)) (node (node (lf 99517413531813) (lf 8264925058224903012382) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166964745) (lf 118757658394694) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906717868) (lf 1062968266563715152) (lf 15906717868) (lf 15906717868)) (lf 10940039198))) (node (node (node (lf 4764803079) (lf 17047249022) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 8264952088618760306734) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 90169349013516) (lf 47834326425623) (lf 47834326425623)) (lf 141304291655872)) (node (node (lf 96216999387275) (lf 864777994168942616) (lf 96216999387275) (lf 96216999387275)) (node (lf 16577257623) (lf 698134917183275016) (lf 16577257623) (lf 16577257623)) (node (lf 761885) (lf 140748495257636) (lf 761885) (lf 761885)) (lf 3211591)) (node (node (lf 31337759285257) (lf 6420241642551826022428) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564847) (lf 16846225512) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 8560118002699601379364) (lf 16443580645) (lf 16443580645)) (lf 9664299075)) (node (node (lf 11745435815) (lf 963857187447865374) (lf 11745435815) (lf 11745435815)) (node (lf 127557845983428) (lf 134150821412944) (lf 127557845983428) (lf 127557845983428)) (lf 909393) (lf 783720904101576748))) (node (node (node (lf 9740205152082650513412) (lf 86871082893342) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8781505959233624260750) (lf 139649654702126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106603593) (lf 82473304375316) (lf 48934106603593) (lf 48934106603593)) (lf 3293449)) (node (node (lf 9731948684) (lf 94563100622872) (lf 9731948684) (lf 9731948684)) (node (lf 106115288703145) (lf 1130538755527983112) (lf 106115288703145) (lf 106115288703145)) (node (lf 17114587351) (lf 130854232637496) (lf 17114587351) (lf 17114587351)) (lf 3391835)) (node (node (lf 10478164998020038606860) (lf 9371810766343270563868) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 140750441906360) (lf 1130511269750145062) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986798663) (lf 8707746009480191049784) (lf 7986798663) (lf 7986798663)) (lf 116559171977240)) (node (node (lf 2751766537) (lf 7379508369780556333096) (lf 2751766537) (lf 2751766537)) (node (lf 100344827939109294114947140) (lf 1130537662727225452) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 134706416615636) (lf 11678277678))))) (node (node (node (node (node (lf 548871) (lf 954862082686738484) (lf 548871) (lf 548871)) (node (lf 3825541129) (lf 9371756729744811786280) (lf 3825541129) (lf 3825541129)) (node (lf 100344827939109294114897932) (lf 6124994647185017716744) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 69826975260759)) (node (node (lf 110510650499207) (lf 900812294115098664) (lf 110510650499207) (lf 110510650499207)) (node (lf 532527) (lf 900818886621462580) (lf 532527) (lf 532527)) (node (lf 53332287332425) (lf 118757188632596) (lf 53332287332425) (lf 53332287332425)) (lf 3277077)) (node (node (lf 3422740499) (lf 864786790262095896) (lf 3422740499) (lf 3422740499)) (node (lf 11584834534455200006170) (lf 747682759690207244) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1843297) (lf 118760409858116) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 990895282651873428) (lf 8265096193911231774748) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1614019) (lf 1130522264866586662) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 1062950674377605176) (lf 15638257831) (lf 15638257831)) (lf 711654507528044572))) (node (node (node (lf 1597587) (lf 13422362659) (lf 1597587) (lf 1597587)) (node (lf 1044928033423917192) (lf 9371909852132142661672) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14295916691) (lf 9002749773083725561864) (lf 14295916691) (lf 14295916691)) (lf 1711438234930348092)) (node (node (lf 11476787339) (lf 1144013271063314484) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864341) (lf 1008911876090331200) (lf 64325255864341) (lf 64325255864341)) (node (lf 680011) (lf 9003074038853966594068) (lf 680011) (lf 680011)) (lf 3178789)) (node (node (lf 117108525670547) (lf 123151745384472) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575925) (lf 85222083837972) (lf 4362575925) (lf 4362575925)) (node (lf 106994141370981130044981282) (lf 15972810832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211639)) (node (node (lf 417827) (lf 6641602572536254922782) (lf 417827) (lf 417827)) (node (lf 12027736542807803314182) (lf 1130522266879852612) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040943819) (lf 8560262135479863541828) (lf 16040943819) (lf 16040943819)) (lf 13087506460))) (node (node (node (lf 13221568645) (lf 1144030862041055299) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 900814488574951468) (lf 130303739125925) (lf 130303739125925)) (node (lf 134704470204565) (lf 1098953083654291464) (lf 134704470204565) (lf 134704470204565)) (lf 8658083905)) (node (node (lf 6346382602072256233604) (lf 756690501989793816) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9002857885867424645268) (lf 14227767372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956932425629850) (lf 9002983967960930648086) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3375425)) (node (node (lf 10671546503) (lf 7895918118056491204636) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 16845832248) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 135255768875116) (lf 1876069) (lf 1876069)) (lf 3383707)) (node (node (lf 99517413499013) (lf 8264952079822667284510) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745221) (lf 130852286480454) (lf 57730333745221) (lf 57730333745221)) (node (lf 140203773485231) (lf 1071984262045827152) (lf 140203773485231) (lf 140203773485231)) (lf 774711505823563816))) (node (node (node (lf 4764917767) (lf 95667175669784) (lf 4764917767) (lf 4764917767)) (node (lf 7449468967) (lf 7896071250339426730030) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748119) (lf 135249326424076) (lf 119311441748119) (lf 119311441748119)) (lf 3187075)) (node (node (lf 96217938927759) (lf 1144001175226662936) (lf 96217938927759) (lf 96217938927759)) (node (lf 1107989974287171734) (lf 882790748243132424) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6510338135) (lf 127554489745446) (lf 6510338135) (lf 6510338135)) (lf 3457357)) (node (node (lf 10330573028832560971784) (lf 7084333436405832597532) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 17114325151) (lf 16846340214) (lf 17114325151) (lf 17114325151)) (node (lf 15906676901) (lf 8560118003799113007142) (lf 15906676901) (lf 15906676901)) (lf 1597584)) (node (node (lf 1384489) (lf 123155906297886) (lf 1384489) (lf 1384489)) (node (lf 1044953874296242312) (lf 1044953871208480856) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1056873) (lf 94568939356204)))) (node (node (node (node (lf 1138821) (lf 1144013272338382900) (lf 1138821) (lf 1138821)) (node (lf 101716168335525) (lf 9371810772940340330536) (lf 101716168335525) (lf 101716168335525)) (node (lf 14899822734) (lf 91268592222216) (lf 14899822734) (lf 14899822734)) (lf 13798732086116386390102)) (node (node (lf 110512261177481) (lf 783720902826508332) (lf 110512261177481) (lf 110512261177481)) (node (lf 532521) (lf 1008905279020564532) (lf 532521) (lf 532521)) (node (lf 12691760790363645214744) (lf 140747421515796) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3326231)) (node (node (lf 12013723795) (lf 1144009971319816216) (lf 12013723795) (lf 12013723795)) (node (lf 1548443) (lf 1044920335097200652) (lf 1548443) (lf 1548443)) (node (lf 12987084341976450695248) (lf 135253084520516) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3490145)) (node (node (lf 10551960965571011592206) (lf 123155772080156) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926090784102505085681668) (lf 1130533259983028262) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 9445795916415010439224) (lf 1908841) (lf 1908841)) (lf 810737553593761820))) (node (node (node (lf 1409359877) (lf 116553870311491) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 783720898263105580) (lf 11745468587) (lf 11745468587)) (node (lf 64327403610181) (lf 9002758780282980319240) (lf 64327403610181) (lf 64327403610181)) (lf 14093889002893308837950)) (node (node (lf 24740957888523) (lf 1144019868133081152) (lf 24740957888523) (lf 24740957888523)) (node (lf 101716973740197) (lf 8265105220901695832128) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810635) (lf 10066984982) (lf 1810635) (lf 1810635)) (lf 3326245)) (node (node (lf 810733704834072708) (lf 1008922871206674456) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094074925) (lf 1130533258775068692) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 127557845188696) (lf 1876163) (lf 1876163)) (lf 3342711)) (node (node (lf 1466531) (lf 94568603549726) (lf 1466531) (lf 1466531)) (node (lf 48933166964805) (lf 1130533261996294212) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 129749620490310) (lf 1941613) (lf 1941613)) (lf 756694358199435294))) (node (node (node (lf 11074183301) (lf 1144031966183538774) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 1008900880974053420) (lf 130303739076749) (lf 130303739076749)) (node (lf 9002984002601856041108) (lf 1071931485487497224) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1056865)) (node (node (lf 774704907278172292) (lf 85767007469592) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819308711) (lf 117661971955796) (lf 12819308711) (lf 12819308711)) (node (lf 794717) (lf 11006427172) (lf 794717) (lf 794717)) (lf 3547567)) (node (node (lf 963857191810515078) (lf 6641584557038233780252) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228243487) (lf 1269830) (lf 4228243487) (lf 4228243487)) (node (lf 7852630117) (lf 135256305746036) (lf 7852630117) (lf 7852630117)) (lf 1335363)) (node (node (lf 8412490009117514285188) (lf 7822284265248361283614) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933703852041) (lf 118757658394704) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911023) (lf 1153051255569743952) (lf 16040911023) (lf 16040911023)) (lf 900827139132686376))) (node (node (node (lf 11208302727) (lf 139647641436184) (lf 11208302727) (lf 11208302727)) (node (lf 131404458746023) (lf 963865983540887598) (lf 131404458746023) (lf 131404458746023)) (node (lf 999917878962176150) (lf 7969876222341210996748) (lf 999917878962176150) (lf 999917878962176150)) (lf 3260675)) (node (node (lf 11745222791) (lf 92364077334552) (lf 11745222791) (lf 11745222791)) (node (lf 35737953542169) (lf 137997836746760) (lf 35737953542169) (lf 35737953542169)) (node (lf 6376054815) (lf 140748629475366) (lf 6376054815) (lf 6376054815)) (lf 3473749)) (node (node (lf 1302683) (lf 810733699934355484) (lf 1302683) (lf 1302683)) (node (lf 11806492703664705601592) (lf 1130494776941264932) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 1044926379995037734) (lf 1892455) (lf 1892455)) (lf 107213658325016)) (node (node (lf 3825541159) (lf 774711499985092648) (lf 3825541159) (lf 3825541159)) (node (lf 15772246155) (lf 1153059507812696152) (lf 15772246155) (lf 15772246155)) (lf 7852679219) (lf 11544059948)))) (node (node (node (node (lf 1138823) (lf 12886237248) (lf 1138823) (lf 1138823)) (node (lf 128105521160359) (lf 8265042157312772997160) (lf 128105521160359) (lf 128105521160359)) (node (lf 130856783528078) (lf 9127460872) (lf 130856783528078) (lf 130856783528078)) (lf 17114783975)) (node (node (lf 900812293645844612) (lf 94567664287788) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16308936883) (lf 117659824472116) (lf 16308936883) (lf 16308936883)) (node (lf 123709622493385) (lf 8707691946493453205524) (lf 123709622493385) (lf 123709622493385)) (lf 3391773)) (node (node (lf 15944596496403) (lf 105558217064472) (lf 15944596496403) (lf 15944596496403)) (node (lf 2056383) (lf 1071941932861472780) (lf 2056383) (lf 2056383)) (node (lf 141302345474265) (lf 15570108486) (lf 141302345474265) (lf 141302345474265)) (lf 3260771)) (node (node (lf 999886538786652302) (lf 6641584558137745408030) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 117111478853765) (lf 101165472202808) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108541542600) (lf 1062957271447289924) (lf 128108541542600) (lf 128108541542600)) (lf 85767007789084))) (node (node (node (lf 2483134469) (lf 1335372) (lf 2483134469) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 7822230229749414133804) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102762089264516544363790356) (lf 7969876220142187741192) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141304358887615)) (node (node (lf 9887797121270128132100) (lf 1008922874427998292) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702591025301) (lf 9371954901322555981888) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827019) (lf 140747555733526) (lf 1827019) (lf 1827019)) (lf 3326247)) (node (node (lf 7822230220957683957892) (lf 1144031961552699416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499757) (lf 85222218137622) (lf 499757) (lf 499757)) (node (lf 1892547) (lf 135254426697816) (lf 1892547) (lf 1892547)) (lf 3375485)) (node (node (lf 88255274414894044227608610) (lf 783713201681711134) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874311) (lf 1153059506470518852) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906717924) (lf 140746078945350) (lf 15906717924) (lf 15906717924)) (lf 900806791725080606))) (node (node (node (lf 1006706695) (lf 1144037463741677664) (lf 1006706695) (lf 1006706695)) (node (lf 1062944631225090188) (lf 123156845821996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426915254343) (lf 8560262102494514708488) (lf 65426915254343) (lf 65426915254343)) (lf 141304358772929)) (node (node (lf 25840603750407) (lf 756691601501437976) (lf 25840603750407) (lf 25840603750407)) (node (lf 16577405079) (lf 123159664394326) (lf 16577405079) (lf 16577405079)) (node (lf 6241820701) (lf 129753378816036) (lf 6241820701) (lf 6241820701)) (lf 3293509)) (node (node (lf 31337759301641) (lf 8264898035527627112476) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575599) (lf 2056272) (lf 12953575599) (lf 12953575599)) (node (lf 7852564517) (lf 8707610890496253411364) (lf 7852564517) (lf 7852564517)) (lf 94568939913260)) (node (node (lf 10847144907794660253730) (lf 9371810767442782191646) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 119310502109321) (lf 129752774836304) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449944145) (lf 8781713156148537688168) (lf 7449944145) (lf 7449944145)) (lf 1008898681950502947))) (node (node (node (lf 1122313) (lf 10470162460) (lf 1122313) (lf 1122313)) (node (lf 1071952929991475342) (lf 9371900848231422787630) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1108007568553951382) (lf 9445705820233207054348) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3547567)) (node (node (lf 79724123619464) (lf 1144006672784883736) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953526453) (lf 1062934733338279944) (lf 12953526453) (lf 12953526453)) (node (lf 17114603743) (lf 118759604551736) (lf 17114603743) (lf 17114603743)) (lf 3539287)) (node (node (lf 10478020865789331144716) (lf 7896071240443822080028) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1153027620231151800) (lf 1044925283906158628) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986864231) (lf 882806686732550200) (lf 7986864231) (lf 7986864231)) (lf 95668450738200)) (node (node (lf 57728185999399) (lf 8264925063722461151272) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388872717) (lf 1099005862830047336) (lf 44535388872717) (lf 44535388872717)) (lf 2007157) (lf 95662612439086)))) (node (node (node (node (lf 1204363) (lf 1144021520621748288) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 11274911784) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510223433) (lf 130851011411976) (lf 6510223433) (lf 6510223433)) (lf 2089211)) (node (node (lf 1006739467) (lf 11678122030) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864371) (lf 139650057355316) (lf 64325255864371) (lf 64325255864371)) (node (lf 123159866671304) (lf 1098959680724140052) (lf 123159866671304) (lf 123159866671304)) (lf 3359007)) (node (node (lf 46732801155093) (lf 1144019866924613656) (lf 46732801155093) (lf 46732801155093)) (node (lf 1400987) (lf 10403086356) (lf 1400987) (lf 1400987)) (node (lf 140752589668568) (lf 17180917830) (lf 140752589668568) (lf 140752589668568)) (lf 3482023)) (node (node (lf 1335331) (lf 8264898036627138740254) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 107762541969476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108407095464) (lf 1062957271447371844) (lf 128108407095464) (lf 128108407095464)) (lf 963856087936163868))) (node (node (node (lf 4630814725) (lf 139651063988300) (lf 4630814725) (lf 4630814725)) (node (lf 7315234829) (lf 864785691555921964) (lf 7315234829) (lf 7315234829)) (node (lf 121510599237781) (lf 74772159971336) (lf 121510599237781) (lf 121510599237781)) (lf 9408965512754617893054)) (node (node (lf 86321394720901) (lf 15033565280) (lf 86321394720901) (lf 86321394720901)) (node (lf 9002857885867424759972) (lf 9371909869724328706120) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056403) (lf 972859988790345750) (lf 2056403) (lf 2056403)) (lf 3277113)) (node (node (lf 10256777027746147745798) (lf 6198817663272125448220) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12953559197) (lf 16845668388) (lf 12953559197) (lf 12953559197)) (node (lf 1925283) (lf 135255500439656) (lf 1925283) (lf 1925283)) (lf 3473789)) (node (node (lf 95119098552453) (lf 95668115193886) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259986953) (lf 138003205521478) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906668716) (lf 1098997064119550032) (lf 15906668716) (lf 15906668716)) (lf 10603749406))) (node (node (node (lf 1543626759) (lf 85771570872344) (lf 1543626759) (lf 1543626759)) (node (lf 3154468903) (lf 98967723868206) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 107761535320076) (lf 52232641372183) (lf 52232641372183)) (lf 141304291655872)) (node (node (lf 9731956875) (lf 86866519113752) (lf 9731956875) (lf 9731956875)) (node (lf 855785096216887446) (lf 1130480481410842632) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 15101305045) (lf 107763280150566) (lf 15101305045) (lf 15101305045)) (lf 3227975)) (node (node (lf 48929945329673) (lf 6641602571436743295004) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564831) (lf 15838961772) (lf 1564831) (lf 1564831)) (node (lf 15638241477) (lf 9445705833427346587684) (lf 15638241477) (lf 15638241477)) (lf 13087408204)) (node (node (lf 11342766215) (lf 10603823134) (lf 11342766215) (lf 11342766215)) (node (lf 118760746287240) (lf 138005084799056) (lf 118760746287240) (lf 118760746287240)) (lf 7315726417) (lf 810742501865848876))) (node (node (node (lf 79791760605869319544422404) (lf 1008893187614048286) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4362461229) (lf 864790089602433076) (lf 4362461229) (lf 4362461229)) (node (lf 48934106603545) (lf 675621313334919188) (lf 48934106603545) (lf 48934106603545)) (lf 3326217)) (node (node (lf 9731948680) (lf 963864884028997656) (lf 9731948680) (lf 9731948680)) (node (lf 105565532881064) (lf 1130484879725854732) (lf 105565532881064) (lf 105565532881064)) (node (lf 14967038111) (lf 135252279214136) (lf 14967038111) (lf 14967038111)) (lf 3440987)) (node (node (lf 85837127663780156267462668) (lf 900805692481929244) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 565315) (lf 91269867552806) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 101160439038008) (lf 7986798631) (lf 7986798631)) (lf 116553870237720)) (node (node (lf 7046766629) (lf 7822230227550390878248) (lf 7046766629) (lf 7046766629)) (node (lf 100344237589254090412032012) (lf 630578719991365640) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 134706416615604) (lf 11677491246))))) (node (node (node (node (node (lf 286739) (lf 963869287243235380) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 7896071247040891846696) (lf 7046897705) (lf 7046897705)) (node (lf 16040681615) (lf 675614715594063880) (lf 16040681615) (lf 16040681615)) (lf 69826975162455)) (node (node (lf 92918464454789) (lf 92368641032232) (lf 92918464454789) (lf 92918464454789)) (node (lf 4362444841) (lf 7896107282434980642868) (lf 4362444841) (lf 4362444841)) (node (lf 53332287332377) (lf 129752305074196) (lf 53332287332377) (lf 53332287332377)) (lf 3162391)) (node (node (lf 10134659219) (lf 95662612267032) (lf 10134659219) (lf 10134659219)) (node (lf 1564861) (lf 1130494775330652172) (lf 1564861) (lf 1564861)) (node (lf 106390194929471084095537232) (lf 127556503011396) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3375457)) (node (node (lf 990895282651873420) (lf 116558702215196) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1663171) (lf 1044926383417786406) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 1071957873766563896) (lf 16577847527) (lf 16577847527)) (lf 878288799225069596))) (node (node (node (lf 7158066364012550996100) (lf 13422362691) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936279962468488) (lf 123156577386536) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14430134419) (lf 747672309632122888) (lf 14430134419) (lf 14430134419)) (lf 1711438234393477180)) (node (node (lf 13624270987) (lf 105562780565568) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 12885524544) (lf 64324987297813) (lf 64324987297813)) (node (lf 12765570287955020955674) (lf 101165136543766) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3195173)) (node (node (lf 99516339626117) (lf 622616) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575917) (lf 85222083919892) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 16375513168) (lf 1892581) (lf 1892581)) (lf 3252619)) (node (node (lf 1351843) (lf 7084324430306089467934) (lf 1351843) (lf 1351843)) (node (lf 98531217821732469624815622) (lf 1044942876092203076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 8707836088069808390212) (lf 16040943787) (lf 16040943787)) (lf 1144003926019784732))) (node (node (node (lf 10000375941) (lf 14362632278) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 7896107278036934131756) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002018649834406084) (lf 972852292208951304) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8658083937)) (node (node (lf 702640716170477700) (lf 774704900767711256) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416606375) (lf 14362001484) (lf 12416606375) (lf 12416606375)) (node (lf 1810525) (lf 8781713111068560949270) (lf 1810525) (lf 1810525)) (lf 3408193)) (node (node (lf 118208171532423) (lf 8264852999531353325596) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592303) (lf 13154607172) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 140753327095916) (lf 7852597349) (lf 7852597349)) (lf 3408255)) (node (node (lf 125906229502117) (lf 98966650126366) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 134150821412934) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943791) (lf 1099005860212703312) (lf 16040943791) (lf 16040943791)) (lf 878296496611885096))) (node (node (node (lf 4765048839) (lf 105562780467224) (lf 4765048839) (lf 4765048839)) (node (lf 7449468943) (lf 8265006131814288850990) (lf 7449468943) (lf 7449468943)) (node (lf 122610110881943) (lf 7231952416195958210572) (lf 122610110881943) (lf 122610110881943)) (lf 3195139)) (node (node (lf 10671497359) (lf 774711497837576216) (lf 10671497359) (lf 10671497359)) (node (lf 1107989973884518550) (lf 1130511267736879112) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 8523620447) (lf 129753513033766) (lf 8523620447) (lf 8523620447)) (lf 3490125)) (node (node (lf 237595) (lf 7895990175650529263644) (lf 237595) (lf 237595)) (node (lf 1581121) (lf 17181139072) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 9445561719338782097446) (lf 16443547845) (lf 16443547845)) (lf 89620666875928)) (node (node (lf 2751782949) (lf 9371954882630858309662) (lf 2751782949) (lf 2751782949)) (node (lf 5167996939) (lf 1130533263338471512) (lf 5167996939) (lf 5167996939)) (lf 860241) (lf 94563100811308)))) (node (node (node (node (lf 1204357) (lf 1144013269854871604) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 900812289551695912) (lf 92919941079177) (lf 92919941079177)) (node (lf 15973564558) (lf 101164197019656) (lf 15973564558) (lf 15973564558)) (lf 140204310421719)) (node (node (lf 756683911430455428) (lf 810742500590780460) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11289920812058490978322) (lf 12080218164) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 123709622509781) (lf 8707601874500905631764) (lf 123709622509781) (lf 123709622509781)) (lf 3408153)) (node (node (lf 14161207443) (lf 1008905279020367896) (lf 14161207443) (lf 14161207443)) (node (lf 2056381) (lf 1130531059214909452) (lf 2056381) (lf 2056381)) (node (lf 12987084341976450662480) (lf 140750642741316) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3514795)) (node (node (lf 10551960982613777399830) (lf 139648446742556) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 1071947981182058534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047028777) (lf 9445804923614265196600) (lf 7047028777) (lf 7047028777)) (lf 864776894858919964))) (node (node (node (lf 2483101701) (lf 116561319460940) (lf 2483101701) (lf 2483101701)) (node (lf 11611234443) (lf 7895990184446622285868) (lf 11611234443) (lf 11611234443)) (node (lf 48933972254741) (lf 9445480638052814864392) (lf 48933972254741) (lf 48933972254741)) (lf 14093889002892771967038)) (node (node (lf 42333143932939) (lf 109960827076680) (lf 42333143932939) (lf 42333143932939)) (node (lf 103916265447589) (lf 117660629778496) (lf 103916265447589) (lf 103916265447589)) (node (lf 2056413) (lf 118757322850326) (lf 2056413) (lf 2056413)) (lf 3162407)) (node (node (lf 954848892909928580) (lf 14227767320) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094074909) (lf 10403102742) (lf 4094074909) (lf 4094074909)) (node (lf 1876131) (lf 129756868477016) (lf 1876131) (lf 1876131)) (lf 3449251)) (node (node (lf 1351717) (lf 9371720695450234617886) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 1098986071620747332) (lf 57729259987013) (lf 57729259987013)) (node (lf 893005) (lf 130849266335814) (lf 893005) (lf 893005)) (lf 878294296917508126))) (node (node (node (lf 13221666949) (lf 15033720928) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884109) (lf 11543347244) (lf 130304812884109) (lf 130304812884109)) (node (lf 9003002017000365523092) (lf 1098953083654373384) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1056833)) (node (node (lf 774704907479523460) (lf 1008892084880637976) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12819308695) (lf 9371909876321398472788) (lf 12819308695) (lf 12819308695)) (node (lf 6510321693) (lf 11006509092) (lf 6510321693) (lf 6510321693)) (lf 3178821)) (node (node (lf 13745439023113) (lf 7084306414808068325404) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341871) (lf 2056262) (lf 8523341871) (lf 8523341871)) (node (lf 7315693637) (lf 140753863966836) (lf 7315693637) (lf 7315693637)) (lf 10939924504)) (node (node (lf 8412526037914533249156) (lf 7896071241543333707806) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874249) (lf 138003205521488) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718383) (lf 1099009158747635792) (lf 17114718383) (lf 17114718383)) (lf 107213658619944))) (node (node (node (lf 10134610055) (lf 756690508969213980) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 1008901980485681198) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571222) (lf 972854491232206860) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3350935)) (node (node (lf 11745353871) (lf 963862685005709336) (lf 11745353871) (lf 11745353871)) (node (lf 31339638497305) (lf 1130522262853320712) (lf 31339638497305) (lf 31339638497305)) (node (lf 8523603999) (lf 107764488110136) (lf 8523603999) (lf 8523603999)) (lf 3539285)) (node (node (lf 1269907) (lf 8264952078723155656732) (lf 1269907) (lf 1269907)) (node (lf 141300197728441) (lf 882795697320525860) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986815079) (lf 1107976775717748774) (lf 7986815079) (lf 7986815079)) (lf 94560953065496)) (node (node (lf 2751782921) (lf 7822194198753371848744) (lf 2751782921) (lf 2751782921)) (node (lf 44535388921925) (lf 1062977065811017832) (lf 44535388921925) (lf 44535388921925)) (lf 16577896691) (lf 1144021519279570988)))) (node (node (node (node (lf 1204359) (lf 12885450816) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 109962437656616) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750395977) (lf 118756383326216) (lf 53331750395977) (lf 53331750395977)) (lf 17114783959)) (node (node (lf 900812294115631238) (lf 11543904300) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1466515) (lf 9371909858729212428340) (lf 1466515) (lf 1466515)) (node (lf 123159866687700) (lf 882786896194338836) (lf 123159866687700) (lf 123159866687700)) (lf 3440925)) (node (node (lf 46731190509587) (lf 963875879145439256) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466539) (lf 1130534357749841932) (lf 1466539) (lf 1466539)) (node (lf 123709958095064) (lf 15838576710) (lf 123709958095064) (lf 123709958095064)) (lf 3178857)) (node (node (lf 999903581552459926) (lf 7084306415907579953182) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026937276696404162) (lf 101165472284728) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108541542568) (lf 1098986069003124804) (lf 128108541542568) (lf 128108541542568)) (lf 107212853313564))) (node (node (node (lf 4630618117) (lf 622659) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 7896017206044386557996) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632852) (lf 8560172030501967134728) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445881521099734106334)) (node (node (lf 86321394720907) (lf 14228258900) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702859460757) (lf 139650862661696) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056415) (lf 747680006213517334) (lf 2056415) (lf 2056415)) (lf 3457325)) (node (node (lf 954862087519248516) (lf 15033171992) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 499741) (lf 1044920335768289302) (lf 499741) (lf 499741)) (node (lf 1892515) (lf 140751984918616) (lf 1892515) (lf 1892515)) (lf 3391869)) (node (node (lf 88255274378863047984037892) (lf 7822203200455068467230) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453641) (lf 10402529350) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307833233580) (lf 1044953867785797702) (lf 130307833233580) (lf 130307833233580)) (lf 954849988058832926))) (node (node (node (lf 1543577607) (lf 17046986878) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763674252) (lf 139649520484396) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48934106488855) (lf 9445777875628221857800) (lf 48934106488855) (lf 48934106488855)) (lf 17249059040)) (node (node (lf 1215997189164187654) (lf 774706000279355416) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12013854871) (lf 139652339056726) (lf 12013854871) (lf 12013854871)) (node (lf 761933) (lf 130852890460196) (lf 761933) (lf 761933)) (lf 3342661)) (node (node (lf 48929945346057) (lf 92369446043676) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575583) (lf 14496784472) (lf 12953575583) (lf 12953575583)) (node (lf 6778560549) (lf 9002758795676143108132) (lf 6778560549) (lf 6778560549)) (lf 95668451541038)) (node (node (lf 88859811084653856798556166) (lf 109961766567966) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595131529) (lf 138004547862608) (lf 128106595131529) (lf 128106595131529)) (node (lf 909417) (lf 9445795942803289505896) (lf 909417) (lf 909417)) (lf 11275624488))) (node (node (node (lf 9740061028098481635332) (lf 1144000076923781148) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1071961176664260750) (lf 9371909855430677545006) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1777753) (lf 135249460641806) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 79724123619464) (lf 783720896249823256) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416622761) (lf 1130533257969762312) (lf 12416622761) (lf 12416622761)) (node (lf 15101321375) (lf 127555697705016) (lf 15101321375) (lf 15101321375)) (lf 3178841)) (node (node (lf 10478164980977407000588) (lf 8265006121918684200988) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140750441922748) (lf 1130531060825522212) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927751) (lf 882806687403638840) (lf 7449927751) (lf 7449927751)) (lf 98966985670680)) (node (node (lf 57727112241161) (lf 9371729708147047514152) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162573) (lf 1130537662458789992) (lf 59928820162573) (lf 59928820162573)) (lf 7852433461) (lf 107214061273134)))) (node (node (node (node (lf 1335435) (lf 109956263641123) (lf 1335435) (lf 1335435)) (node (lf 128105521160329) (lf 116559507521576) (lf 128105521160329) (lf 128105521160329)) (node (lf 5839167571) (lf 135249057988616) (lf 5839167571) (lf 5839167571)) (lf 2056435)) (node (node (lf 9597722763) (lf 1144009972528431150) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 109964048269376) (lf 29140480991253) (lf 29140480991253)) (node (lf 778333) (lf 1107966880113098772) (lf 778333) (lf 778333)) (lf 3408159)) (node (node (lf 46732801187861) (lf 954873077803057176) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056363) (lf 738675560972320788) (lf 2056363) (lf 2056363)) (node (lf 140752589652184) (lf 14496235600) (lf 140752589652184) (lf 140752589652184)) (lf 3195253)) (node (node (lf 303139) (lf 92369580261406) (lf 303139) (lf 303139)) (node (lf 1026937276495052932) (lf 138001863196740) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449976939) (lf 1071964470836330564) (lf 7449976939) (lf 7449976939)) (lf 963877533110681628))) (node (node (node (lf 9463472261) (lf 14228414548) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 7896071249239915102252) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704738771141) (lf 972852292208869384) (lf 134704738771141) (lf 134704738771141)) (lf 2105473)) (node (node (lf 95117487743109) (lf 1144037460319125600) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857885867424759956) (lf 123158724870216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728667) (lf 1044917583902015510) (lf 1728667) (lf 1728667)) (lf 3359035)) (node (node (lf 10671546515) (lf 6346391615862070296604) (lf 10671546515) (lf 10671546515)) (node (lf 12685058221) (lf 11141341222) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 140753058660456) (lf 1990851) (lf 1990851)) (lf 3506557)) (node (node (lf 125905692598437) (lf 9371729702649489375262) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933703852101) (lf 127553751547974) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 1108004263508508752) (lf 1957999) (lf 1957999)) (lf 13087522846))) (node (node (node (lf 2617368583) (lf 86871082516504) (lf 2617368583) (lf 2617368583)) (node (lf 3154468879) (lf 9371756733043346669614) (lf 3154468879) (lf 3154468879)) (node (lf 65426780905495) (lf 9395896332) (lf 65426780905495) (lf 65426780905495)) (lf 141304291655872)) (node (node (lf 87420906365063) (lf 963857187447488536) (lf 87420906365063) (lf 87420906365063)) (node (lf 1107989974287270054) (lf 10402988040) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15101304989) (lf 11140644902) (lf 15101304989) (lf 15101304989)) (lf 3260743)) (node (node (lf 48932092846101) (lf 774704902915325980) (lf 48932092846101) (lf 48932092846101)) (node (lf 2089151) (lf 16846258284) (lf 2089151) (lf 2089151)) (node (lf 15638241445) (lf 8707908128071660404772) (lf 15638241445) (lf 15638241445)) (lf 123158389719136)) (node (node (lf 11745419399) (lf 116558836432926) (lf 11745419399) (lf 11745419399)) (node (lf 127556839309448) (lf 135250333057104) (lf 127556839309448) (lf 127556839309448)) (lf 893033) (lf 864785697394393132))) (node (node (node (lf 9740205152083657170950) (lf 10604380190) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 385069) (lf 7896071253637961613364) (lf 385069) (lf 385069)) (node (lf 53332287348809) (lf 90169885884436) (lf 53332287348809) (lf 53332287348809)) (lf 3178765)) (node (node (lf 9731932296) (lf 1008900880973791256) (lf 9731932296) (lf 9731932296)) (node (lf 516157) (lf 1130485979237498892) (lf 516157) (lf 516157)) (node (lf 2089183) (lf 140749837434936) (lf 2089183) (lf 2089183)) (lf 3473755)) (node (node (lf 103914386137229) (lf 109961632350236) (lf 103914386137229) (lf 103914386137229)) (node (lf 581699) (lf 137999849930790) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 972878680487936056) (lf 6912794663) (lf 6912794663)) (lf 1335320)) (node (node (lf 31338833158153) (lf 7896017203845363302440) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827885064449117683724) (lf 81372987424776) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 134706416484532) (lf 13087653934))))))
set_option maxRecDepth 524288 in
private def p22784 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1afe2208ef4860b1d1435f83049e4f0cfc1614f258bde186a37bc4570ded3c8e2ac8e209e3f19f436186e307470dfc1d146f786fe07cc2bf8f1f1ded1b661ac8de2891b1b6439886f709193bc60338ef11ded1146221849c889b113425584509ddf019c7774ef19de21ad2790c55b0e6d0e761c2839c9e3f3b9c1d346dd81ae1a0c36e4f1d89c2060a78dc5830b2d3c6625d84b508d53c5e18b82709e2b15fc03384729e270d4c16e830906e13c462c282171e070f5c7814687807610bc0818391027a1b3c39886869e1f0e14025839a9ddf3bbc7738efa9de73bcc03e46098bd61822773cee70dc13c362bb83a49e17016c7774f0989fe18f2783c5211cf13c162bd837f1db2117c370860d0e571c1439547238e621c8a781c55d0b313be600e80cc8103068402c8ef880ff01fc00080809e030df401883909deb0e1477a4eff8afe39e276fcedf0b693bf607480fc9cf71a5434f46d19cf61b4209ac17f02693bee0d08ef98afa076277ac04f1de93bde0d0857f03b13bd61e9839c9d0b06840aa8e8500fd3bce33e8ef18d861b8c7454eef86fe15ec22a83a69ddb0d9428181969dd7117c2f5860a9dd338ac36d447388e61ad2773c7050d651196233846509893b962c88e690e2d3b8e13281d69dc316dc76fc5390bf511ce36186e3074911c623884b308e53b7606e80fa9db7159c21f8e6e9beb0e146fa4ed98af6117c1d3467b8e0a19ea172c06b01290b8e171831105c91c9e01f80f31d551a0e39386829daf002c0a6468b8e361a2a162c21f07b2025a160c2c506120b0276ac16909ce0d443168de5031d3b4e27c846a9da3137427885169d9f13cc28d4e2f86c638ba766c6510c8a28a2765cecb1902057467a4ecb82b605846424ec985d63b0a100c2011d92334c0ff8cf69d93080c1058cca84033064607820118153b1e6a78cdb054e3232762c1a700920722761c91105e22a0a760cec1190a33d40a88cae9d833b04640815918f53b060af8153194d1806083812c8bff137424a85168b7b180429585fe8b7716f429485ba8d6f1cf438e86b69d7f15c42c84ebd8ad60742062c09f01893aee2f785fc9d730d6c16e4eb7820e053275ac5271d6714a42e84eb18ae6019c2c8823f8cca1c5a0dbc19f006a08fc0db4eaf820e04ca756c4f909893aae04f80c89d53187432d4ea1824a3a82753c3551c653a8e2548ea29d4b13cc28b8ea3895a102a28fc38509ba0e7a28ec51f09521472360c3050d9a1b02750c4e1030906661b081989d3f0b54236418782d6061a74ec3550ba13a6e27b85169d33027c0634e9782e205ac063471f8e661c7a74ac1ab045e009a749c6330ba139e602d8e789d23378c0964e8f86aa0dc2332c6650db20e92746c0190a853a2e2bf83a586fe0e92744c37f00ce0e9a390c71b0e413a1e0d485890a853a160ec8e838d5e19da740c4f3081939fe109858900da078a73ec07b0d4f1a9c73dc7330cf139e61bf83a51cef01ec73ac6d90e6219da739c22d04e11bae39786ea9ce3173c078840c9cdf0e141ea8045073939b628286609cd70f4c2ca47378b02165a338c7370ce21c24285438f86fa0e3a1d0c37f074139a639886d89ccf399c67281e719a5399e0fe81f1199139960cf81b69cc701ac0484e6180d2103272fc37d0a920f041c74e5d8d021aa2067c4f30a2d032e083812e801b032c00680ce9cb7187427d86170c7118ee19a85b30c4d1016386870f0d91065e0b6819686f713d41bd43ff87fe1284202437b8c3a19541ac863a826f190456c41318262003c09b4379834e010c2b482b30432073a04cc37b060e0de204bc0990016025a334c04f0731199e00486690ccd39662868e578c5e39563a187068d231cbc3484e5386c618f2728c55d072d38f62a581b6800b00140008e3c9c9f0a641904e4d85220b7a725c01d029918f630e863c8d7b1c6c35e4e4980b63442723c385034e01440134e458ac60e5a721c56b00a20e6a720c7330d4d38fe08483208d5b041c02682b9026519be33786ac815305c40544e3d8a92164471183909c7306f401346758d46143433a87108d3b38e434e4e3b8b7e09da34cc4df0d3138e63a287069c6f04a409280269c6b03bc719c22d04ed38c6713850c833314040b680ef033138be30e84ff0b9e18ea716c33d06ed1a0639386809c4b05ac71246858e361a12715c7330da11bc63a286f09c531a543844e279bd61c22712c33d030d1b5636a87050d55388e36887330e3138862d085b69c3f1aec397873a9c3b08b41394e1b8b0616522cec55b0bfa14cc2ca459b8b36149c2ce4e198ce61cfa70bc0ab0b5a383a701c3331c0538563a187349c270cec1b8427b85ce0c5c13d4e11835606b41904e0f845a095a706cdfb06d9382e36386958e721a52704c1bb1c0f0cfc1284e05870e0e242624463883e118a701c4db0b62189a700c2911bff08b419f83209bfb059c26d81789bf737ac3634df9830e060c1a081329bef136c3124df58ace0e726f9c6a50d5f1cc435746cb8cea1b2a6f8c107004d37be0b681989bdb10842254deb8e721cda6f4c6c51bcf1d1434e4de58e921a8638786a08e871d143a14de385f6378619c83709bbf0cfc12946998686061a339c6730d31377644b80b3116506160b581848a23059c267832902f1143e0b484e90692063a24fc511093e143a6edc3e90815) (q (ReplayFast.packedGroup 6 0x72a603c4df1c49301626f818680c732dc031806700ca3012031ccb7184e018c6034cb780ae016402d8cb69ceb01641dd857f00fa39d40eb4fef8aae3ec27f6c55f008607327d7c15b1f5e1a9c03f4df180de37c27f5ce7d1f613fa62b9805903b13f9e2af85969fcb012407f4f6388663d8a7b0c4531ec110f6038843c9fc715cc2c84f9d805a0f1c7ce4fe1809207320d9c2a103653f3e2b58fce9fbf1acc1d4867b00f53f760fd8555054e01dc7edc6a703713f1e0268fc683ef155c0fb4135808e04d215cc04d0ad20ae40e74fd980960e627ebc54b1f613f562b58051073d169e2d382349fa7015403d4fd1820e0ac40994fcf80a20e727e6c4410cd13aae2ab8e65046e3aaa7e5c0511cb137d60278df4880310047e4c6e50df53e4e2aa8fb09cb308447c945798af239627e3c21b0abe3f1615881ce9f7f0a8c7df4fc38ab616527e0c557071d3efe2aa81b89ea7155c7a94fbd8aee00ac73c4f9585220b82358c3a91f291a1634286b09f7715741e985989f7316142cc4fb780e63e4a124c2af049119fe331867f01693ed61fa8a0e9f6703cc0484fb1806a08e47324faf80763eb615081b885cb0f64021821d05c91bf637586fc9f5715a40e74fa1807a0ebc7d081b89f530a441ad82e09f4f0cfc7074fa5843a010c0368f929f47157c0e64fa19c821c6475f4ead88423ab236bc4b30a2d19be01e85571f3a0a8436b866f03713e7e10f80949f3b10bc1c84f9b9eca1a92124c24903913e662c085949f2f010c12a4f958aae399436a83909f2716142af8f9183c6073c70081cc9f1f15ac0e74f8d8626095a771c56b03991236771845709193e2e02181c89f1314040cb4f87808a0f5c0494f3d85d20b8a0fbc03d072206e42158f3c834315cc0fb81a09f0b15fc03382650e713dce01d8f728e4b15243928e5e9e8b041c7a28eb6887b09bc398443b887a10ea771c0651dc5091e12385a31ef13e0e1a983729f03142c33687089eff0a4415d458b8b16078a7bec4b909861032774cee91e191116222839e9ef714c42da4f79814208d27bbc3ef0cd93dd62c08f709ee710bc1c64f718ab2165a7b7c35f06413db634a85109ed70c2c0c34f6989e617fa7b3c4dd08913d967348e8a9dcb15c41d285491dc9397e01b8e5e9ec7154c1c84f6183b23b9c0eb46bd84c60682335c6bd0011035e33580d69ebf12d428d4f5d8b0616627adc1ed1de13c9619e81849ab7085c03680929aa3160c7924733852e0442341c7331ab607c46a8466b8d0619aa7acc4b50a2d37d62228df49eaf01147994f558a06066a5b9cb7116e6131213dc35b04f53d4e1fa838e9ea301ac38e4f338aba0e6a787cee71ded397e1fa8e5e856f0adc2234e6b80c239aa39cc7391d153c162b1839a9abf179c2f18d5e9db312cc25d840c9d930d6c16f4e85816e009a735ce8b0afe098c39c4e3d8e8e37ac7014df986ba354e27b8dee8e8b137c0c147398dc61ad40d04733840e07b46a947318b12078a397c4dd1d9d1ca628083651bdd1c760a6835d0a0237ba38dc0cf09e63c3a343c1530d0d1c560f98e848e1f05ac6fc470d82da3cca382c0651e091bde03386f68e070dfc76c470186ce3b22366c19f1c790e9e2ae8e6a82f3059c0bc418b82d2062a0c8c169032106d60cf81b48367067c0d941b9833e06e20bdc16702f505f60b3817c82eb059c0ba417782ce05da1c6c37d07190e4e1be8392831f05a40c7418d82d206320ebc37f074d06860d081d683ab06840ea46a38d9a1a8a34dc6cd0d351ae638786b88dcf1c3c38646c38e1e1b9a33ec6c30cf91b8638286e08dcb1c7437246bb8e5e1aea336c7390cd91be63a286f88dff1c6c394428f8e660a3a331c7310cc5149638a8524894f1c0c25346fd8dfa129a37dc6ff094d1be637c84a68d731c04253466d8df6129a147c6b9051d002633680088cd719ac00446638cc60022770c5611dc13d3e29c85b69e3b05ac78e4f0d80c23c3274dc4df1d353b462478ed09def019c77b4f0b87763c2a75ec1a71d7906de2a881b69d17019c7454669870a19a27a6c3551c2539161c28e449ca30e14728469982d61a62088c16f022117ce30f85f2846b06ac11a46378c3a18da31cc61d0c71078e0d481e2830305ac0c0418382d6060a0c4c16b031107460d381d0839f069c0e741cb834e072a0e6c1a703990e661c28398873f0e141cf45ab8c4216aa0e4c1a7039106560b68194833705b40cd419382da064a6fbc3371bed0e6e1c2839a872f0e141cb468d89fe1a3272dc35f1cb5390e1c28e429e970c5c18982de9e93009c29a81e29e8f10842354f4581b2009a12cc4e10265095612a830b04b13d0e12783209e8303a407d4f3f89523c3e256840c9cff158c787472b8e561b82700c35b1c0109b60d48e7f04d209b479d4f3d853604ca35ac6c30d693cee16383209e5f161c7974f39808a0f541724f378b42376a239c57108e53cd62b8823e9e670d740c946e98e721ba2771c37f1dc50e461be83909e63151c2c841d983420762797c6330c353cb62b883a49e5700b40ae807c9dc7115c1d34e5983423b8a729c0a309891c967118ebe8e2716842da468d8b9e394a21dc43b098915d62738e588827121449740078aea167c30587250e5a1ccc36187130d1a1494003813c881f103c25a84129e53010404a46bf8aba1afa77ac4f50a35) (ReplayFast.packedGroup 6 0x1f3c59f81f103da2d645a183d91f8e11245ab8b1d085e20ba3e2c16f02e21f143e380268d5707bc77f40ad80061aac0568a458ab21c4c57a497d81d203e240fc1e5098612e47ba840a822f16142cb40ad82de05ac0b88b0d15e22f445df802b076e0dfc02d8e77148a08e45ba81a71c8e0f7c5d3897d103e20840568027009a2cac08b867900f601e40f78205029e2e1c5728b9a822f38ac3338117071929165868af117a22efc73b805b076e00ac0b7816b02e239745ba81a71c8e0f7c5d3897d148a2084013804d038a2cac5428119023e01e4368838c9cbb016c1db802b1cb939de02d83b7005605bc0b883f5174e391c5ba8e5d83f63c1c7f54bcd84a216ea5ddc0e911092eae03d8e830af12cde1028b9a95cb0b4459b489b805600c458448918b0a2b92446c88d050a09fc448488d911a0a2c44d4b118aee39e2572c2150b2d2b6e2ac85b90a62165205ace5d0169257602d8e771e15225610885968fcb1f941e48b108fcb2bac1e08ae48d57179c5a946a98cfa01fa33dc07b00b62d32331c63d0cbd16460fe8fd68adf016c0eb443182de05ac026812e874f168474341b78ade16420d7c05b03fe058403e41158aba0f4c7dc400380062d7203bc09d0169000e186831d04ae06dc0018adf00ee01145a3823d177501de56d804500861f9484440039602000c11e8075061a0c7412b807701fe225203bc3f70bbe2f42001c23d15ea06dc014830d063a095c0b58319210606bc0cf855103f63ec435286ab0cf62eac001837f00b63fac03b83b1076e2e845ed804f05862c9c153895d146602bc08a866280072eac2c08029074e07ec2a88fb10d521a0411e8feb000602d41fb8bb6874f0c3411e831d04ae10c41d38b9d17770fe45274431978e06bc18684b1063212fc5dd83c7173a013c1618b2508960a9c2188a3497572eac11e830d063a095c5274bab83f6154401483f71756013c5e683a91fd6016c5db4bcd87ee07ec2a88fb10d5619ec728843f164e2f340ae807f07762eda841c23d061a0c7412b816f02e2420c72390899756293a843c38f210b1b4403d50838bc6333a5c0c4e920dd2de62c281e296230f3c5d04af5898612e420547e58fca420c58847e5847208f45bc41b795ea0c3418e8257210a06dc0f287e5160a079c0f88b031f462c323f2c16f02e208f43f28bab07ee391c5c08bef83ce333a0dbc16f02e22fbc11e87e517560fdc1c28e4717022edc0138ccf0afe019c29781b707361a94332c3a90cc92fbe2f18b0a97ab3a0c03d4bc386920db23f2c16f02e21f943f4802697572eac1fb83f316112eae58583f917412e2e5c581fd03e22daa5c5cb7503ce2e1a57ac30d063a095c842816f02e22e2c5ea8027034e2de40f38bef17562f0c2bf8b11034e2de411c87c5006a14bc1cd83a90eaa39e40468af497df0c3418e8257034e2de45888239210e1f925eac30d063a095c8428b11070a2eac5ea908916f12f565c58bc30afe0e145d580370a5a07340f28bd517de087457a83b11cf12f562f38bd4a10b05bc0b881a9004e0e14296908516222eac5e1803721162de40e681e5041e084457a8bef079242362b88e78a1170e145d5908984721fa4843c3f517a94216842838504761fa48438b0907e62c2a843c385210d42162968385210a08f43f4908787f20fdc5d050859606073410885df1619420e11d8b02a10304ec0c6507f816605ea2d2c6210b4a131283ec1ab035209c2053c4e1014e027c262830f030d051e2678e1e828305040a38026a0f711c423a8421093941e62108491089141de1198276a0eb0d7427e8149032d41ce27284e7156141c61ae8145032511be25d84b508dd41be0c8906d8d3a142a835c7431bce0d4482c81910b7e034420a4ed5884213e42488ed308da180c09c8ed4a0d3139c27489d4a0cf038c20750658156034407d502f8c9e40ba21bc41f08fa10da252c4ff0c710fbe25283ef086909e62e7827584f20c4c13a50638b9e1972830c1db05c540be8178626a0bf3d2c139505d8abe0742825c35906e11cee825873aa0b7170482cc35109de18ba82bc4d70c4d415626f80cea0a3137c82850538672402a828c6551de938ee0688e3a839715940e5429f853e05f2827c4df1d9d400626e9000a09b076c139463b89ae18ea825c6eb086d40d61f59034a093077c75c5047869618b2822c0e904e1410e19885f70c49410617c8370a06f02fc81b503f845a03a42e7836304ed40f631f851ca07706ec15d50398b8218ba81bc0b9004d40d606e80a8a06706ec11050318a3a145c27a8658873b158c1ce502f8d721cfa816c1dd05b91b0e36183fa85570cc41558624a057137c0c2502586864092814c297084b1094088502783be0384138502589be3ffa811c565039d40860dd82bca03f0cec805501d884211b229cc52b0a71406e15a85bca00b0d84802501986a218b480bcde50321387e08c81788557387c15550158586404e18b8252a0230dc41898252a01f0d6432a8376a01b04ac0c2500b86aa0dda804c35504ed401e26f8f24a00313c48004fc99f920fea802c0e51aa5400e26e8518a003123c28c46c38d861cfa7ffc0c1030d1a3e34a868e9ffb09447fdc2310b693fe60278f048a7314e42da4de186a60bd46f04ff7888616f27fac04d03913fce09c860305c13fc60ed8270996f0be42cd4c278abe))) (q (ReplayFast.packedGroup 6 0x102a5efc04b073d17c62f8854297b716bc6a34bd196ce3802390c2ad0641140e28183650c7914962fc87210a492f1e09581888b97172c2a14bc58c22150a590c4e116412efe365836c976f0d741904b4386822d0a5d7c5af20ad070e0e18228975708b46ef4ba78b66318a5d0c34103092e7627c8410973708b41294b9780723f72250c3ab1e69029e0b580a687df12841f741af877606ba4aec3bb12b92e562ab8fa08e4b0ed43924b8f84223eda5c5c3af1dc91c5602c8714948b0d3c81c454789ca29120dbc547036d2e1e276908096fb13bc80c4b75865e387a592c33f204106ce01c81b28d7b00d47a9405f80be1af2147c1a5051d0cce1998b248c5b13bc3164893866e224a5b9c03d1f812dc6269904296df00ec7b14b5980d63ada5abc3431ffd2d0e270900c84930124124470380ca1c0a59fc3571aa5066e280819a90df159443744458ace111259dc0511dc52cde10e8fec966b0f5c7ab4b3380a23af2595c4cb08361432592c4d920fd2c860c28187013e38da58fc1dd00d2089258dc12903112c5613390588c5b0d443164b0d89a6046c19b81789617076c75c419b86c203bc0cd4b098cc238ba582c4e5099e142a0a4c1490e192c0e189830704a52c06276813b031d2bd627486470a1a15d438385bf1bce3a9c068819095e31404572c0e71bdd291623c846293df0d6c7f849eb8a060d9431c489b867e404c15e489389b605ea441c1bb045121ce1b28f5490df012412681d08df715841d3430186021bea09ac04702fe3be409a41a180b206820fbce2b1c8207da222c04f0889208601e85570721080e0b7817104051f962b08ede8fc301a44414739968e2d5c1d68b4c80ab015443987e110de3a5a25cc0670971015602a8ade8def00f42ab8e648cf7084444344c380363a3202acb5d148a015225cc57f0e7110562ac8712854f155c7d7405580ea2d7420a8055075239fc3f28b588407069c024802680ab01545ac40f1823a06e202ac41500ea2d7457a8055005200c4017802d02d605c4066824d16de2c7c2b18e7f073e11041f1405580aa080c07886790cf503c61018b5d098605ac25c84b1097e05c472080cd046e093436686f716e501565ae85a1054e01240058203046e02fc02a8e410d9a2cea02ac0550db63cb45a6405582e205b402d805900aa2df458d826f01e10a9e02480470096080c153867900f6016c02c8057173a2c945b88b7d166615247d782d117290a9e1018b5d1c8220845908b6f0a9606e42dc82a70ac22eba410ce2b16ba1bdc5928f63178e15842dc46f78406423220ac20300063df403886f7082a20845828b7d1f7a2e3a410c20300063df403886f7082a2084449802b0bae2c52449c00300a6080c03d86770d5e068413282030ae639e45e248218006014c5868b8717e600ac5d546f780063df403884150dee2efc5868b87103f00ac35546f7840610545ae85a10dee15c473c889b0ac616d237bc5e7176d105620a83bd076e2f4220acbbf079e2eda18cc64d1c62189a101cb5d03ca207c4108203110e000c37b80711042130c25c84150b42207c0f28319097e1bdc447820903f62dd42b288870006006c0058e87039e0acc16985f2911f082459b48878092221a07bc04701ed20864108ade84072cec1018b58910f159412681cc910703cc0014821904221ce005803f000502b60b781710159208641081e5011e000c437c0f31ef9208626184b91cc11f8626184b91cc2000a3eec6d11e551f4e6f98e648f9f0c74186816b02e2031c006804904a51f1e2ab803d0f8b39f473247af83d601ea3c4c4ef03211db626d83370c4d1d566ee88748def07bc1048b868dab0eec37b443182ae115c73a439d807a155c36a8fee815b14b42978026800702b4001839d15ea1f3c2188bd1042e3dd2218c0ad073a06a43aa87cf1742000c0b784b9096212fc0b8858d0fc21f142b28043039e009c5db83af0862081c5cb82d305a20de41588bdf166a11d45ed8b27089e117c2198acc886305bc0b5816d0f121ebc3e683db0eda10c43e88491029a1f4c09d8b34886310ac08d8431164d1f163e78b0b073a2bd43f080ad03521d545d080030b4212c418e830d02d612fc12887c7199e07f43e289ed00821f744f5838b0b7227bc2b0844e8fc302b41ce81a90f9e000c57a85a1063a05bc18681710426083c12887c70fc2009c29685b88fc3333c5cb830d063201040438b2705760a8444747cf815a0e740d4875516021f3c0f28217041e179c5d38b75177e0fd401b82390aae39941d586d58daa0e3a3e7c39d15ea10f47be47c7961608e4667475582de05c41c28045004d0e765a687cf061a0c743e3825116a602b4001882115ea2b941ce8755076a0eac5d34755971605ac3aa87dd0fc2021c7da8b468fc322bc43980b311251f76045808910de221c05988828eab2e2c0b781710eaa009a1cecb8b02de05c40228027073a1d563ee8b3b04721f1404687548fbb1f8411c8b3a873b0c3418c83a9076a0ecc1ce8b7517ca10fc220823917ea2cac16182a70fb92b96001830d063a1f1c1288f2290432c1458181e702de05c44108b090ac601140138a858a7a16e2410c3ab1f0a2c5479185e716191f3e186831d0f8e0944001852d0a7616e23e3cb53015a2d34580817102de069c02180271c8e2d1c25884bf07ea0eac3ae8821011a) (q (ReplayFast.packedGroup 6 0x6a4110512d8d2a0cca895cda91b720ef462350e589fe162c8725015867e4052894cdeb21f1449e2b18bdea1cb0d7c31e4d319a62338c6688d1303ce3e12308c35f0c22439234ec69d031d1c86274906d031d0abe15787209edf18741488f6e88f344444998479125d2aee243848b1575449603780712085448e7158f009cbb384472e8320a23b0d2488e51218a66149c2fd511f91c6121c4ef511d86560db288dcdeb0c7544662748190a22f13a41a491158a1a1a740c851138c7626b2849c91b090e2aaa11ac34d170102960528ddb046941be274834920dd3a5e15f85ef21263a5a888c481090e2b32887c7431bce38ee116835b1c7544362708b56a2170d7457849e786960d244f350c381ce1ca26feca991bfa0d647168dfd1c5e22f45728e5b13ca430c1a68a78a187263488589369bfb430c6fe510784ae013481150c3867a43aa6feca99218643ac19d898d026e37f2875c35306ed37f66fe828914a937f619789f111e204648838dfc9d671cdc2c08eb29e0f0cdc34a8deb11263c1c05590eaa217136c5ba86931bce2c0456a5109948a38545d74ae58a020d5c57251079c32380a882c1db2089440e70a8626a15b136c8568e02a20315a42fe50ff80fa1a9c7324fc189c2061a62cc1bd1f812ff65fe8c6f02ba316287ec043011d17c670285f1098942d60d68023003205341734b9d86760d5485a446f88de2e7258dc4e10686030c58d50fb8bee2b424c2c119130942de1ad90b6a1f30cac31350f7867a0dca526c5af149943d62e790e0a1e7043c26250f184a21684877c5650b6943b634a8b74a1d716b412a42a9865e04641548b74a1d313fc2a18bc50b9218f2873c63f203d439614c82dea1c7076c62bc35b18ad43860ed8e1d86b6387286fcbbf0c5d437600e800f018d436e6f387431c750aae2fb84d3023a0aaa86cc5bf0c55435e32b901ea0830d4c8204985823a261286ac331175d3e3e7c78e1916e12efe19b8bbea1a70bb43478b74977f1d1c3a582a5177d43460d381a90445433e01f80c6a19b149c2e850cb86ae432619d8376a18f185c34650c58276058a7d8c35520813e9e1af8fb086e70d4c17c837284f7076c13d426983b627bc13a831704d1169e1a884ef06aa076c17c85a7218a1a8431f874906e60c2418582df1f4e09ca862c35b03b60be42d386a10e9218b482c86030b7e417a2d3c2f906a213bc3c4818f01a204e42d389ee9cef063409c9061161618cc73b45a7862e2c2a152c337054909ae13585a6a1870be404c50c184a242e62b290b8a17f077c13850bd809242ee2af81cea173010c0e750b79bce1d0c7ab83171c7542d61168e170e8e1a7c71d50b38ab6165c29985fca163157c12a42a58d2a37ac6fe82a51bed3e3e19784d5023e05e270bc33709b61a546f58e169c770d4471d4e179126385c31346bb80a23e3a154c6970d760aa2857c35506e542b639f867316e942ae0078017011d42a60248faa8b97012402382ba8b8b17142e550a789de0d440c7478986a21e225b9c3a916e542962998596a1470ce47474fb789f23eda134c63304d1428627d863c9fc30d045e3812b1fc1427e82c901786a213bc80b46b78576424c0e642418d6e09022e6c5650b6d09a613482de8b8f171c2e68542a13b15642cb909b8a6216da84cc5bf20b1425e0a2813f004d42563278ab28b4f02942d3483395b2191455944378bea044c21b4831906220cc0134fe1a1263f8415d4f5789de0d446f387431ead424e15d8569057d42463018474a11f0d7416f4fdd86ba3f725dbc291176d4236020812e9c431594710508b9bf637da844c3f316e541fe25e84af08913ffe0fa907f181d382e2c08ffe8d1f382c1b641658d1e0592840c4d5210118362f5860ca10713541949081823605e27d7cfaf156540e619f82ad207141fe10481ef1ac9415e19b8dfc9ec7195c04c4de586a213bc7b1905898af0d446f24c2f985e07c462b4f2d866e3cb2821c29105b9391e19b8e46a0730914190502d818e0942810c19700de37ba80cc33f024e030c0c05013807e023a806c7370b2e3ffe2c1863c9fe713e42054ff1862e09427f7c03f0121082e10581ff03e63322105cc0d03d2302a0fac20b03ea07cc60c420b99ca082c6064fed867e071409382ba9fd7180c3184de5845a09c470e80d10b7e37943c4489b838e226a6f2cde520b13f760a2902c9faf13ac5224dff86c237fa7e0c0c304a1118e23e8462978f13845e34fbd89ae0fdc3134fb79db211b2723cdfd1bee044c7234fb5865618927d8c6170c793ebe49b82f1144d3aa67548b689f4f180c2df86309f4306ec12a45ab87d2170c2d54f639bca063a7abc62d1fe6063a7aac1ad1cb938ee82c8e3b0f113d4e1fc8d769e6b38644494f2d9bd61a5426d88930c4e02ac2d68fa69c6b173c71a4f0b8c4208c41904f09837616b42fa889a9e0f136c3134ef982de0a4c6ff4ee389b60cdc77181789dcb11a424b4ee39c3237da76fc07303c53af623e8ad09d2f17ec15f4e8d8246049c0134e7d8bf60b0273ccde9031539de18b82728f9f16b43e749bb868e0d244dd4e7586be3c22730c31706160af214ac2950be529362d88a4c9c6b0d8c71a4e5d8526009a723c5f505852f1630a8bc49c630a441614e1f8976102a5fac18517ea061a6eec0491f452fd602380c897e706ec1124be5870e) (ReplayFast.packedGroup 6 0x20411f87d10e2e103421e83150636463c2a447d18922123c507841b142915a674391448a9315a431085b50c3a2fc46a88d44894310ac01d8549072238ac38c8ebe800b02045aa800507ea2872002cb5501022bf415c84bd095e128422387d101021f64215823f15fe221c5878571000a2dfa57fcb3117e127ee0408bfb110e2c623ecc42b01020ae43ec8aff13f62b74443855317f52bfe7e3855f01020c5418d83d905ca3d741704add847e02044fd888715ee016c01890851e011f6604087d187e62872250cb5501022bf415c8621165a0fcc1fa84a10abe1f642da87cd8abe08fc04086210c3e069c5fd87cd0a8616142c08b8d1f0a2fe23e6c7cd0fa20f642168be68fb302042af823f0c42187c0d389fb110e2bdc0188b1117f216043ec854293f7157c31085b5162512861fa83f313f62bfc5c58b0f15ba016c2508ebe95ff02048c08b8515fd27ee1f983f513f601341ef8b231652032c5c58aff95fe01945bf4b8b81022e12594c3f507e602040268b29011e014c5bf8b85910e2d7a5bfcb8b161d2ca604082b9009a12bc594852d16ae0732591c04d010212bc7fa813102662d5c85549fb81020ae411f8afb056215947fa8bfb162627ec1ef8b23018204c2594c30f095e021489a80b7030d2bf65948afd165b020450e4afd81020fcc1fa8b2d110e2bf2598c571000a2e2a246c159091928367668a0c93f728442fb89fa9647010c15890ab02652b862b48ae0941b28343218a0895f701347e24ae18102187c15c907f0bf508fe1d4823f1c862d3c356cae107622d2211fc23f0d5301a4221c4b70982103211fc0430752020404a420f8bbe2f5a106ce2316dd02065a7820f15c20834040821116b5083604086210c3e08341c2856b1d0e462a106c081041a2e6402d81e5171608fc5d886a902c2056c0aa8ba516462cc422186ac8d530ef42b8805b03ca0e9435486e2847f07941de857100b608fa239c04d1fa102065a08473041e0204574c5e715d911ce0408ae915f60ef402c847295f702042f38bb88e2f187c38b4ae9810207947f4471785664402040c08104362d6a040cf3116b60c5418d8afb034e157c5748b451dde083c310861f062a0c6c76d8543170a2e7c01880810e2e0b7c30f861d232502060f2861f0c3a020430d84691ec22ef2040cb7f00b22f245ea8080970b2e1418d831505bd2e165d983b103ca187c30e861b08a611a47738b851ec305843c14ee79e1e3a225d9c1e50c3e18745bd857f23222ecc30d845308d21c5c77b8ee70add2ba67988eef041e2bcc7b08edb15d13d8618a831b15f7160c16f4ae995d22b8c30f861d23222bec7b08717232711a430d4f618afe019c0f2861f0c3a3d8430d5191862a0c6c8c7c60305bd3cc6107858d044d08fe11f8f30a31b00ac03d4fe38c4218742e8825b09713bbe18d831505b92bbe18783150c3a0dc432c47178e2e2bbc5de83b117491c5e38b8ae707762e7a38bc3ad078e2ba2107c20f0e2e3bbc7f183b507822e7a7f1cbb9075e2e8a777c3a9008615ac1cd4bcf8ad217ea38bc21d16b5083e10e8bcf17822f3c10e8717041e3d945c44bcf841e3bbc0f287170d5e2f3c0ec820f16812f3e1078b4f00ce2d0238bc717041e08740f28bcf16b53b6e310861f034e0e142b58542979f462c5e78eda9ddf15c42b98b7e9db73b6c7f185491de22e7a76dcb7f1d7e2dea5e7c6210c3e069c1c2856b0a8615b42c38bcf0bce2e0a5e7cbcf0bce2f847778bb89733179c5cc4bcf9e623b6c2f38bce9db73b6c2f38bdca317175c2f38bd8a31308ec73245678ace37b218cc41b0b5e0c6275fc549075e3afa8c3c33d030117e621685530bf103de02080f68aeb17042ba5185866a16c418c518389ee0d5c0cb50ff847607ec87f50a9856642a28c0c06b1e5145fe3578ef6a2fb01a404847af805e1eba744c57f1d1145ee10e8886a2f30a8c6d0517789ba111a72ac4e90c8e143472a862c9f830cf47e05175883a22ba8b9c06d03c537b626e848f1bd939ee82b8e7b031d45c65ba8e7b160145be04c83590cad45b627f840a8e772dc42fb873aa2d701c45bc41af805e06ba8b4c55b1121051e1978146a2cf0c7402a85ad061a095a8b2c02f199d2bd61a88af49d5700f4755502f865640ba835c4ef20d53cf609c8f3c9e8b01bc7a2468786fa1a1a18cc4cd0631456619491589adb07f40f38d6c92a723142408952a2c7039c07e5161870a0f7244dc55b1135395e2738e570a15457e066801d025d457600a800b01993d260d48f48a2b726b41998948a2b31a3c0bd515789ce13a427289e2a2ab159c1cf488189ce13a4440515386922c028a8c4f908d9453e2228e60a27f0d4c1b8513ba27e30d661a913b18a90c461888307057945361fc8c5ea297042c097514983ce07ec614513d834e44f28a3c34b0ae9451625b84c10815450e27c8be4978f0d045e35133a26622c25dbc16d176d4506194817aa27f364c6d283b11b6d44f60d58252a2770ebc61f4d93877a0f246c951398b5a015289bc3330d361d0431d48ad8ab6157c15e48999132227c13e88aca26b0d047aa82bf057a069c746512f869a1c825cacb95199d19d60d3912e831b13a433a818ca267122c43550e585220d7c16e4a858a5e2a12836c4e920da0632665c07121c9082e1058c0f03f6332a898c3070c793d4e7a98d84a25f)))) (q (q (ReplayFast.packedGroup 6 0xcf41b84b0f8f9a14d42968385161e20a25e4c38507bd2eb607287288ebb106c3ae4b7f899e2eb25bdd1531bd22f0a3fbcb7b070a340c5bf8d108ce3193426684e90ce2193429d852d0b6a13341958627175e0a143f487f7174b0d0c5d24bbd89fe006c1c380211ce2102a5dcc41b22e90596840811b02c92ece3288fb4880b10141b64bb1a25a1c2238ac1fd0e292eb62848e29028d2ea61a69170974b03047074b9f843a16625ccc2f51f050afe19c82be87ff2ebc2d7873d0dca0ffa5c8c3b118312e366ab81ef18490afe14882f5057d2e2e714849e97131da43cf813b0f0d2e1661081eb19d92d5610e81ce969b193c40c4ae182d6137c57047ef907a18ec3f74b478c82216a3f4c5af0b621fa2598c33b20212ca61aa8e728a33137c28c4b198aa24622188c3111bc509a61af82689073194c41c48558c9a190442a48398c8e2072417c64d08651d4e29d852d0b6a20e400285af10a62bf469147398b5e20e21c4c3611bdd0016219853b0a5a0e144178b290712001428a84df0b6a1e5c1ee85af1a12348c1fa8c630ea60c6e0798f3e800b10cc4178b29071214b401280130a7e0e1457080cf1632125418d830f000a17ec32c87a5030a04cc17a82bc87131ce43c984df07122d3c58c80ce87131ce4570853b0a6a0e1c1c2838909e613140028b3d228a10342e8826f1682079c7f14b2996d220bc1c383890f4a137c5944b2d89e62f92594c4f3098920be0b587a48e730e1439c4433870a10cc5988739905e2ca45968739169a0eac4214b29969e0ebc5948b5a965b2cb41c383890f9a144c28a84c48f9b2ca43e64b2d905e347459683ad108634da417c82f070a2d246878d01168e0ecc58c8d0496630e145aa8d0308662d545948b3116ff0ebc6904b3188662d545948d15078a214c24f8709166220e25aac43316aa2dee1c28b7b1a020ed46834b7b87560f0468a4b55965210ca596c3851a1e0eac68e4b29875214d4296859495ef2bdc82b4ae385220cfc81d475f89b61b0c3b64433965a214c3af843310872d4c5aa8b191a5510ce5718b290ebe347c219884295c720a45bd849515c52dee4298b2d90722ca4596870916631a546f5889307f21db2596c75f105214d42968385093e11dc587c76507ba2c3c1ed4b298ebe20be1c28d028ebf20a4417875e963314542898e048ebf1d7c57e8b1916512c4e1c3850116252ca6429849510852c663af8afd163211dc19b84db1096107c3c1908102362c8e34b86eb08692c6624988529627039c2064af986720dda417caf9107120061a5836c8ebf2bf41c283db07ba14d42968597043e023410e875f02e614ec2968025002614fc0108ae3025e17ec16085b5018e2c4c4178f8f10012c4e57c838516262c5e1fb8d0896270e1462e4b0f811a165a583c84b09021e0a57fc3370d2a37ac7de889295fb106c41c4af987ea0fcc50c4af79c321db2571c38507121374571844915d317d4573c1131dc52b8e1c2838922ed2b8630e84f51c092b760558a199e6a1db2219c42d085e3b8a1c9c433072528562a890fe859b0b3479d4951823a04644a849fd93fa253408d88e8942301b47944a0f80ae283a3e2c05b005e1f12507c02f02aa07fc03e49fb867a402a40fc3350b62133431347d9867a2c821cec3f507391f363e68d2d1a3e0ed468947d18fa232ac22c8d1a8fa3115c22a8cb28943154425047cd8f9a34841dc8d108f9b0f2c1d98d148e2f137428b471583f2360a2eec1fd16b515a62bf83b70e2915262d090cd0b69128611d81f91cc902060408b54847f0cdc706876c8103179c04080050a920f5c5ad4081969e188400283850c3e15ac2b480051db6020457485db15e6160457c4081894208fc04085e70bb61f345fc8b910e2e221c40f85dc8f9b001476d823f010216045f88b89110e207c587472587a6390a367d17f0ced17767c28b1689431b3c25087250bba2bca392c081000a2cec2d6831f061e095c002808100a2130425b840d00d2023e079808e894300142508eda8e2f07bc5c846cf8d9e01d40028edb09420f8c2a446cf8bba001476d91450b1215241e9823f17822e240f78ef08a93390c00244c380d6023a002c005169d12f62d785b1149d00165aa84bd000a0204310861f034e45142a4855f0b02130c2a180131f461b3c18f830f04ae1c5c1f988388e2f110c21e8b8d03de2bdc07990128d9f18842da45498e2e15242c6c5e317e1152638b9145097a08fc0408443087a152472f86cf1cd23a2c2ee8b8c8a930014040843d0b1a1c94104854915c51c960f880048a9301a42a4458d83e22c1a25ec621097a2ea42af858d0b6a2eb22c6d145088616b425e8ba90abe0204310831f0c3e0c3c0d385810a86004c0e68257010212f45d4855f0c3e18842c0843d16f6130c00281ef15ce152607990fc897b179c5d14005800a2d22250c581228900160028081041b16bc50e40058c4200148778bd6800b083457080050226083483f823f010212842c683db142210bc2198be889430014089820d20fe08fc040854913f610cc50883dd07b61c5c3e6420d800a128425e820d0a9227ec2a984330e2e2fc43e68adc8e2f1884877454981020fd450c843317f645147ba8bf6841b001425084bd047e1c9475f820d13f512f630f8bce89430014089823f095e12f422784a1096e130420584b70982) (q (ReplayFast.packedGroup 6 0x12e65e98bf115e62f042a881fb08870edc3e241b7836e1884221431f836e188418f84438ac616da18fc31f0bc6172a18fc7e117ad06de040831f061e094473f8670834312dc5ad84b90102179c66781fd0342175c5ec41a19746110c57681a1046e16ea0d0c3c90102333c01e86210c3a1b343528e410a9216d4357871904b615840d08bdd036e198a221c44301020c7c1878bcc88871aa4221803f1f6517560408b3c89732d2425b85d50bbe12e2331cbe105a62e0a25cc081063e0c3c12984b716ee12e45e94611807e02522eacbd70b97179c5f844b7896e08542cd44c183f62c4225cc23b07e6293a25bc59b043e07945a78621098212dc30e840b1f3216042ae85d10d5a096c25c8b408b730bb45bd4177823605da2bbc00504ae094c04f8e388adf08b44f7835b06422c2c02a806f0b5a000c129453f800a0d6c11682911c023be40b891670b96009c89290be8a6b0d64850452d862e0c2c15d45238c3a196207bc005017a3a1205bc00501ee009c05b812c893723cc50182ed14150e264a889fc840700142b283a6800700141018002870f003c76b4385800a18442e2426784ce0e1463783f318d90e161fb83f91b31099e6dd8c7307ea369a100c201183207bc6724201841207c460641f58d8a2f0a002c0050ec9018e7b68708804b0c94176836c804341bc1338e56802713f41c44005802620a400987ab0f9a126c002914280370ca440040138f560084009865f000a0e1c8b6401390a61934009808d000a14d429685971a9634fc2ea8d2a80271eac429864d00c6009430e87f719fe198c29a852d0036004c0f2859703ea08047c8888f15bd009601280210f56214c3268063075214d429f861b0a46114c32f8021000a0e146a58d0f1a3a30842bb803100b615bc371867d00f201ec1788818804b018c3d583a9004a0ea41c287af07bd148e01088530c9a197c67f402590a60014012801b070a18a4281835f0c7a13ec583814d1f2a16e43c18cef19e2303c6538cf50e061c1424b86db0a4610ac891478380421e0c40c82ed101516e6012801b029a16e465947af8042214c32680050a6a14b41c2865f0b2e352c6878d1d184207944174467895e12dc28d406380c614d429687fe80c72c4c8b081e50a5a009400d838508ce198c429849307be05340314663875200141c2864d1a96343c68e882f1841119e8b08021000a009400d883905aa0534167849308ce198a031c89100c61eba41cc839042a2f2241cc06317921ebe0f283a9000a0e1410d87af19ba303466f8ce9105f00c458847af800a20bc3d78c131f0a30723d7c005005e1ebc33b86af1dfe15e468c482f800a335c7c28ccc8fef008433045758c8e15d23dfc3530f7d1fbe17a8e4c8fd3139c5224575869e15d23e1c0c104a100863b28021000a1f0c0608ea31c491f0e3d587c28f7f0bd47ca475d89f211d2341c351160116e63c187bf0276212a29dcb8519b509d634181f903fa079c6b2426d81d209d2010c7ab00420e1c002840b09f220a424d87cc804314ec29685b9004209b21bac1f9186100860028387081614043df8005081e03441c3840b09fe138c01084770f56214c26683751702142c1a887091bd61fba010c38507ba0f6c59b87ab10a61d740028387081e3fcc1c283dd07521eac42980250036004c01080e9011a3d245838d308fc3020411d8cce8ce30c7c33847ab800a2cb23d2d149199d1e7e269841f023a1cea3cdc35321911e5e040825087df107c08d83ef0df11e4e32591468f0f0ce45cc47699ac207c46ac47539716051a39cc0d1213d0e2607283888867440c82c43758c86216a0e7c3f507e6318a002c00510a62bf40e74005839e0014587802500360e1c1c28ae109ea0dd421987970f0e10640b48793081a125424980d10ed21e6c5c4814d0f3e2e1c2688ca909da107c7bb869e8867073c2f4843286eb00141b28af10ec9073e0e7853b0a5a16dc136c7e91a45073e0028b0f039e2b8427f816b0c3a3814270852d06ea0d6429d85b50e722ef40cb826d0c7e1d4a39cc3430182060407f8255179e086457d4375800a073c57088530c9a198429d852d0b6a1ce46a3426d9dca27aa0e7c37516261fdc0e788530c9a198469541cf8f4a00141b183750c3a14d429683850f56073c1ef859705f23d320e7c33b045a14b4009808d04da03cc3f082511e9a0abc0e7426d86762d4c13647ab8a6a14b42ca87aa8f4b00143fb8b0f0f4a214a3ffc59717911e9623b87ff0f4a1efc26784e90a111ffe27f8387081a03443838de70ffe1efc1a691188fef001458787b30fed20762f08d2286eb001458787c30fee0cec32a84ff06b218e41ba82d523062ef23fbcb4d10851f0e3d2882f10a51ece19d900e8c57340c8a68d22800b18ac5a380048f571fdc41446718102094a315c853099a215429a853b0ba22f9458784770b7e0e1c41c875d01d2103427184f90cae18ac1aa8e2d17ee1eac1a88e568c57214c26688550a161ecc38386030e8618ac40e87ab0ce21f0a41cc8550a7614b42da86570e7237323d9c8390a161c1c6f387430f6620f4426841b1b691ece72b90590f65213641c881d107a1f0c426850f0836117c6e8426d965209b47a64bf788661e1a3d9c34b0f652fa632b900a8f5710cc3d54be781020c7c187825297cb0e1c28080ef08192f562d78d22979f) (ReplayFast.packedGroup 6 0xaba0cec2990be504be210849122a104b6202850a816b1fb40ce812d0fda06ac0d380b5227a09546ef83230686205440480ab0f4204bc3fd83470f1a059c05581a9034e224c349869b0e8237dc14e82a3060a097466440b5825a1fb440a85ad016a0a143ab40b5816a0cfc4048285034e06ac3e1812f0f421fe43b6873f0ce61dd2096c12d102a1fb40cec33b016904b63f681ad02e6067400881ab034e007c0968307205904b60d6819d0356069c26d812d0b5a1db439f8673112602ac128833f10122dd43a7412d835606a4139817306ce04bc0088023034e09546ef80ab025a2024449869b0e8237dc2fa90631d8d06b629e852f12a21e820cec1ab034e1f0c3d081a70652067414689fd06c21eb40d5885a833b0d840ce87d70e720bc43b5419d85d2069c0d587c306c214bc0d480110032008c0d690d10cea02340d08831025a224475c819d1d7605342348b35089920c617481ad067e15ba406c36306411e3600880190046007c8ac878d099e20c23d3d1290d8d1ce60d381ab0f8640fc39c81a7101a1e9c4fecbc31e0e1b1a3e1c3430f8520360d481a703da07e41758b6d16d63804406473986b606a40d5827304e216fc39c485b86b64412423cb150f1120fe1ac8e9c900f193c40a40b58a7a14bc4794035806a02d473247b19a4a342c1f98d408f1b13648ac476999da079c66d476783521da43a6c1e703fa35ca338c9fd148917f624980ce8b3f04bc40a45258b8237920cec19d0ce21e820cec77b025f0044011819d0bfa123c09785250ece123c570852f0a8217ec64445258a5e06742fe8541091e17ec0118011025e167c29246058a5e00440118541034e04bc73e45fd833a1e8429780110046150481e85fd033a13c438b852f0022008c2a081ad034e04bc2fd874d058517f62fe812d1bda18123b8c64510ad19c641f8f8f101114963d087ed0022007c41a8a85019a02cc5d3419d8f42067429282850ce21d823a6c33f05161fb2338d0050ff5181e13e87fa8a4b193c0118019029a149430382e90ce1181e26d83290f761dfc1a48b7b21a6201a292c64f0356069c303889301561d3470385248e9b008c00c814d03521d32303c64f004600640a681a90c0e1d3617490e48c0f1a6c3a0876d0b5a06ac0d38ddf0a4b0ca4292884716f60a2c3d8460595c21d9c771459f835a069c793452585161dc215ec2bd15d20aea0cec7a1065214dc0ce85410c36215c1a586450e9a211c275885b0efe1a3c2ee801b047e1e34362854d0e8618bc823859f0c0e1814292485b83520ba442d82e2911f039c38e48038b5a43e229fc4930a3908f629f8c63047a08ec62d42ab911e0c0c15547f1899a2eca3c6d08b06d91e2e0b6878c8d1f0ca4347908286c306a40d5836115d91dd63ba81470f15132624384c88f3314dc29781a9002200640d380910b2a08923c6c61d06ca38423bdc651109d1d9e3c687670ef51e363c6879910051f6e57787db05161fc2577c27f050a1f7a522c353150a29143f688350b662d7a522c7ed148a16cc41a4ae195c220223bbc77717192bb60728270948b01545228e108ed306a40d38768948b291429b81e50a5e069c0d485971ccd2b862fb883e948b0cf419c801100461f5c74887a10efe202429e852f023216dc64349fd835606b419d913d22720c823bbc1fb03ce30b23b3c777023e1d9a3ccc1190f31216e0d48019004606b4847814c81930d0c06442a199b633fc150885a93d714f42978951868623ce2da913c912306a40d68ec88f830d241a587c0911f2dc46fd802490b70a8c771478d823604743c64855865e434a338c537035215040d682dd05c60d7c30d453f847a08e466a420386b608b413b816b06860c8414b8299040602ec0618026874f09dc1d38270818f0a4429f861f010219c437d82bc802b005400580c690a7134c336484d82761204390470d81ce1c32425c5bf081d1f4e1b087d290873edc20781390b7e379241ec4810a1520be19e84df180a20bc0c245018a02184e6f790210ec9183e309860f0a8520e62408b04905f460c3448b3e840708b41014829845a38cc101c2711c1e080c128481989ea19541ac86389017379c287480188423b4a31bc4fb0c6d17761a5832509b61914869458d810219c459e858d0bb91f4e27b8d53000a065a2e1c5c90b86150a107c3c3041d076601781eb00b21f4c0ec4245848a092c19047ff9f7e17ac35287230c151a760f78578806f00dc1c84689813e011c002428f9bde0c1c0c34105820a0a3c344813c89931324285450989d21a7428447f7876e01fa002c0051be11f6600287d88fc3001489a47dd800a3d523e6c0051cb91f160028e8c8f5f001484b47ab800a43a22e3c0050b8d171600285c48f0700145e24765800a2c821d3c005074d1bee00286fa828300140a0473b800a38da38cc005206d1c160028f448e07001474a4543800a150a013c005004d1b361e19088809b013472c46ad80862d52354c7dd1f3919f6269873a8bab01141cc458b8b160b8225bc4b70ba901f6017805700f9198e70a862c896f12dc5a245cb8b6216bc519458d8c4212e62ac85b483432da40d08aee896f0a8c5b0431f80da085c794420f8d7a1b448c641b7a2361b1a0d0c1a1036e011478284b7041e16345e941b7834212dc040831f036e12e46af8cce897312e4107c5e7041d))) (q (ReplayFast.packedGroup 6 0x3f1c15c8cfd1a9a05542a980790cf238ac1c783f307ea351433d8c6480a707ec694804d1966015c01c8d0d078600c40298c7700c310f42ee8d4880a700e468683c3006201ec3e386790cee08dc7158e690d9a35147918d491e1a346a026cd1b16c601cc0268cd905a233f410281070072343469483c30062016c1078c65008e01ec0fb8678809f34a401c8d0d009e3f1c66c82d1196616140298c1f04260ea468d806507461b6c71590891ee23512029c04f1f8e336401c8d0d1a520f0c03a81fb00a6346a027c0391a1a33f40278c1f00c201fc69483c3040a03f4442407f80c2013c60f8cfd22d6081469480391a1a0f0c5dd40619a3633f40278c1f040a0ea4029cc1f00b600e468680311e3e01ea027c1a900da01045bc825b009e460408384c30752009c06d8d1b013631dc0308052809f01b45bc825b06b62d8c33a8cd9008233f40d480391a1a32cc7d482e1052e009c04d804f075234a468d806500a631dc04f8c6503f20e72029c6dd0745013e02081a900da0a5c0138b7916c619d466c831f1a6a00e46868d5b01b60a6468d83ad08e2284c54381b1148d00e60278c1f00a634f401c8f1119d500e601c80531a7a013c60f83d700fe4604659866b19b23f1c0e98cfc80ff014c69e804f183e01f610e8114809f346c01c80531a7a01f466c8fc719fa2d8c02781af19661d3c67581f30d7e34d40b083bb0d9e01fa0d7c03900a634f435f8d3500fa33647e38cfd02c204e468d84710fa21b546758211040a23ba03ec0930072014c69e86bf1a6a013c68d84451a9a06bc67e855d07360ea41688cb30fa207ec0ab805b1e3e01f20d7c555005e06bc15181ff1fb504861798cfc822b19ac66c40938cd633aa038c56b15f500e601c8d3d00a7179c69440399a3634a401c8c7700c2157464580710b02024c08a805319d619ac5cf8cd880a715740294115991600e463b8061012601c42c08c1f01fa00b41db86ab19d604540908cfd0f5a21a2090c2151f75045601c80fd183e322c0d98d3481272d8c1d483d707a6307c69a802d0d56057467580790cf219dc7208e69074a0e8c29087d100e60b443ab8cfd19b207e47d640718072103a029c2171f7100e6645803900de01a40388cb3183e346c675866b19b200b4081814f00a6002c0f784311a6a0f4c7e7842b012633f410d8fbb2176160414d8d4902421a142bc40938ad234a201cc03919b2024c3928d348127346c01c8cd9166a307c5b1875719d607bc645815d005a01641dd8ef2807334a43358ceb0aba00e469a83d31e22307c08a821519fa1eb4049843f072d024e6458c1f1a9a2e5c02d8d1a8073322c3358ceb088600e42a88c1f042e01140494551879a06ce0ae88688073322c221803907520f5c60f8d1b03f605743fb8b110cf23524720843d04de085467e886504fe06ca221c0390aba110c69a855107520f5c60f8d1b03f6057402d8b11142a35243898d448aa3110c69a8551183e085c074916a8aa300e403a81fb079a057407f807f1cfe19e46a28e411631110e1e98f11183e03fc0fd8e7f1a8a346c2a8823b08851eb60b0815b1a6a1afc645466b8cd6346a3c6c3c31a5119ae335878d183e0edc694478d8cd61e3468687ab875634a23c6cb350f1919ae3d58c1f0cd634a23d5c02f0d551e3669e878d1a7a0ed4694478d8a96079c758466b8cd61bee2f38d3c8cd7079c7358c7700d219ac632803f1eca03cc3528eab1a1a0f5c73f8f871a8a087c2a88b19047633f401c81b519160a8c6fa8d4c8cd7079c7c28d49073a34341eb8f9b0b023e4c7e18d4c8bbb2c4468d458d9d061a72179c2d119650b1e1e983d91a1a307c1f9854f0062016c843420d85663eaa09ec10302a204f20cdc2d1058e04420a4c16f0e32459a063c35b20fa08b413881df0336080c71980c7053216fc4f7820d22ce0c8419d82f3200a05242c68a0d0e2a1bec2ee88eb11d219ac47846fb929e25541a584cd12a6395a2eec4db0bba27e450089ff0696120472b45dd89b617745ba8a090df6281a38aca0512b228a451288f5028e1bee71488388cd70d2c27390de8b1b2eb4179c35b20fa08b413881df0532066c106916706420cec4f78a0b0b1a40fc1ad907d045a09c40ef819b040627bc4ab864f06b641f411682711c66031c0ef82990b7e27bc51583491bca41647ab8749177e1a4c36286a10f921f2c449905700361e2404e810300660544179805d0cd5163611689ef133d08361ad907d045a09c40ef829903361c640b78321067602ac10189ef041a282c3278a1912ad12de38a8cce83370c3c2c6835b20fa0c3c30f8829017202fc719822d04e22f9c0cd86fb018e27bc3c684b71329066e3d7819a8f1b0c3c1ad861f105202ac5f38e33045a09c437d85ad01021f0c30e907d018e27bc3c684b7140a25343228a188f1b08b404087c30c3a12dc502894d13f219045ce429986b60c2414b82990e3220a2063c33f018d1dd619486c50d8e379c34a850f02a605e2122c081048916e619285b882ef13540bb404d810201323b5c16d1bfd0e4e01d83928eaf02047e5474f81022e3a39cc6470fd11a7602c869c8987010426146ad86a61fba18fc3d9063d084e1098a108ceb02047d245f38abe1ab2234c64d103d074e0e98f3c880b06a485a432386be1eaa157c08120710a9e0ff82a684bb156444d41ad8102) (q (ReplayFast.packedGroup 6 0x1b1434f9057178605440c7444389da212414290c70ff910c632a8816880b13d416387a3072f137c28b438d87060e0426986f90e6a0e321c7cff30c663b4a1c6cbaf106d0e1616380cf09be1e8a1b1c4db09ae1e521b0c5af0ed90c8e3c786550f510c7e163851c861f16bc3af42c7858e1e02179c4ed05730ae437a86a30d050b1e2498495058e2124276884102d20e0c1c08852858f124c16384ed10910b1e379847710920ae61c1837f0276118215bc4fd20390ace4198651050e20ca153c24303590a665e3812b06823f8412182ba850f190c55b42598e02126a11ccde70e86211a109c381070619b2107c48716e219f439f84a30dce132203ec0f71ed602a202cc05900f9080e87d8a9883ff07a477d41f981ae065a0fbc353161641840ed83170c06436413941f3a0ca1e220f5c343030d074e0fe81b8802300442804149802205220e7c0110d11073600885c28367004430741af80221f4a0d5c011040506a60088612834f00444174161802215da07bc01101ed02de00880b6828300441c2400580220012090c0110fb1045600887c481af00443d740c980220c8a05ac0110b8d027600885c4813700443c1409380221d92047c011028101fe008873a80c3004438c40538022150a013c011004d008e12281cc803f00442d08587081217c200cc0510419004600c863f002214f4297801f102a23cc522401f860e0c3c33888148023004414380b4803300643cd8a448033201c00881e50a6e14bc2cb8766802301fc008801f0ec2141404781ab034e1f0c1b080190c0e205200fc84f00fe004404784f709be146c32c90c30fae01fc008808f09be13dc28d86590f160d043cc806100a500663ef87eb0ca202d2008c7d700fe006400881ab034e1d843e1808f0a7a14bc2db8807003d00460d581a70ec21f0c04785370a5e06a426f84f50fb60d8c1398271002208942ca851b0bfa024a008c4f509be004401180f30e1e146c76880938c66101200fc661034e351c66d823b016900663eb807f003e2d0c17b8018803f01fc047801f01261eec40a87c10efe215c316874b0d960094404409380fe023c00f88150f8202d419a860304fa024c1b682e911221fea049c6c71bd618ec41a408f93d6291203fc7d700fe291411b80b5148a0cec31f837280ff1e84047859f034e198403f408f902a167c3bd407f99b602d411c823b143101f60e78c5c80f3039c147407784b20602030c011004617fc09940598c56073c58b40578e9a336a00fc7711029006629780110032150400f85fb0fc21812029c4df0022007c0c280c90e89013e09c9090809b06fc5cd4039838a1f7201bc2d905ae0c8201ac05d013a035a018cd290df600c46758115009a013c01a8c1f007234342af80431a3600dc69a83d900a6322c02b8379012a16646a680690b022dbc63b8ee91a91015e01a8c1f006e34d4172803105c5014e01a8c1f006e34d417280311f8e0b8a01bc035183e013c68d8b37034e01340188ceb0072343423b805719163f1c15c80531a9a114c2388553085a3a24035810709861b6c38c8e2b006d015e6948035183e346c026803119d600e46868e8b0db638ac7b983f307ea35148bd8c64806f00dc632405399fa00c46758035183e013c68d857f166e17cc19f804d007234345b282b91a9a10b42468cb316b23d2c5db404f806a307c018807d19d5013601c8d0d0f56346a01ac0391a1a1e340188ceb03de00d467e80391a1a00c4675804f00ae322c0308cd90436013402c86a90a9e014a030c0590aae07ac3544057806a33f40188ceb1f8e0452029cf751a8901360188ceb03de3524027803519fa00c46758059009a33647e38c8b0b1a3caa027c03519fa34d40188ceb1a36013c0268cd90abe086c0f7869d1a9216047ba85991a8a0b1c694404f9a3600c478a8cea806b00c4675803500a61acc370804e80a7346c0188ceb03e63bda027ce8b1a3501360188092806b00e43c68d0c806300e46868035042e307c3c680391a1a00d410b8c1f0062085467e821119b2079402686791c56390441084a10dee3efc2158d45046e3b846a6404d809a322c01c8d0d006a085c60f8031042a33f41088cd903ca06a47e98a0f18ee32cc3448d29073a3192026c0391a1a00d410b8c1f042a33f41088cd91a520f0c1534035806a307c01c8d0d009a322c01d8d290786014c67e820500c234a401a805319fa307c102804f01fa2182029c035183e0b446598057007234341e1804f009a322c01d80790cf238ac5b78d4d00a631948548cd90d9a35147ba8d490982346a029c0391a1a0fd435e838d19b210ac15985bc809f00d460f804d1916056c0a78120806b00e4686804d191600ec5b1867519b2013c0298c7718ca34a401c8d0d07ea02742ab823900ee03ec01a868103f21b4c67e86bd058a0efc69a4053887a35242ed8d28809f01b401f808f18ee00fc694804f1a3632cc02e80391a1a2d8c33a8cd90aae01b40268c8b0756014c69a83d90129014e3e88686809f00e46868b630cea3364036804d19160b4467e8d1b075600fc01c8d0d012a0f6469a81f90cdd01360d4803916c62d940278453009a307c18f806d008234d45bc835b0fa2041c2618b5905ae009c3828def046612cc25484b5064202a40bf80b7056e032a026cd290072343401883c3009a32cc02b805319b2) (ReplayFast.packedGroup 6 0x17dc55545798b7a353c2bbc8b70bee228a2b4c569116d15ae14882e68ad3121c435420f823a083a269c22d0686316205dc0bb09a5154649d848715a5153628587110d96143e49d80251539030e1a184ab084e07ac0c280c30265001e3a1862d1bce143c3f890f90bd61534003454f95422dc453e454391c600944e345419c163dc229ec5f7138d14de32188c08a5f106c459452184a209542ac8ffa8a0324cc0a38a9489fb005c005813288f311e456a446188c224ca269c0c3004d00263458008898705b417b81bb05223dbc2968fdd1fda08bc091802689830d6c82642a586560a945e144b58a563d3a253c64f155d0e561a58394894338545b8448d952a17dc566448589d2278223dc4cd0a1a389c31d446f8b5e16c4525446185da2a52222c61f1c9d06be1a5834913c501e626f81ae806b01e401a400980f20022003c079000d10d603c866680b301643154403823639ea1ffc4db16e90ff61a1801087f712144954395868e29da1c1c5bd1a650e06198831886ff0cf45f4437d94a644dc563426983b609a40688e76862b0d4c17c8bce857b0cfc0dd82910579034e02e80d30d2a37ac18a43638caa38ba18ac079066e136c82b817b175e040c019867e85730ba4784419597622caa03cc19506c601e2109c35f0c2e0ada03cc7bd00f20cdc03c82b9099e13a41c0838302ce0c5435c873f0eda01e415c84cf09d20e041c18167094e1a6c0bd831504261c2428683f7106d06560ca8858864711dc2374195832a0ae218fc60309490c5632682b8811f0c3c6f7407980f2023c42842b789fe0c8a147c34301820622053c7a70049023e3d1837d032a0a3c18a878109c211dc245848110b2209c40b8849056e108427d87bd1dda1ca404780a707290c5614784e102d611dc7128f250f02120442c88490c3a108427d84c5014601fc0a5901c851f0a3c3c042b78ca213341c1838102d213a41a486f9063e1b140ac911c832b0df40ca884909021e020cac37d0f02122c0ca828f890e21020cac8270982190c76a408f89fa10840948195014e023c15b419589fa1084270816b032a37bc147808f062a394a1bec37d0572133432184e707060dfc1c08b4b1f010afe2fa82be871b05ac756906707d601fa1c2c61708e90df642c82b906fa13a4266816907060e043268f8086fb1ef41b1d0c30ec50c8e3308638861f037c06c802680fb037c1ae84e1032637bc09f84b501ee01f417940df81be41c2180c2e9179d0bce03f8f1c83530cf41ab81a8858f192c1b642b990a201e615c807908560c0416384990a390ae615c87a305e60c8c29742b98a5e19540b984df034e3c940898859057214bc187807909a60b1c1be83830702209c3de847b02d2128a15cc301109101e603c88170572210442c865509ba3bd2191c65510b10ae618088490a5e0c8c179830f058e209c26187bd05721e02191c2f3088a14ba187c30109d613bc3ce81a70f710bce297816706020b1c41388490f02140427582f30f7a460c09c84db08c10c06297830115ca1d8a180c30106461234191852f06020c3c247877d02323784402432386020c8c26c8167061e123c1c1838106c61edc1c2884509de1be43499056870b14bc32a8e5a86c70c0419184d9061e11dc1be8383086a1bbc34d8781161a0c02191c301061e123c41684d506fa11dc1c184a10ef10c0641b83010a5e0c3c2478477058e1e8c26f8c071e4a02ac08983230832208a191c37d07060e0426884350dda1b942d78402860320dc3d1852f180e02ac0d39051209e18fc180430f8a5e41541c2903d106e01e4163837d06c60e341fd830f0a420c8a1fdcd371a1e400472883991a7e01141e88c20871b0e1481e8837058e0c3c3c84385a07a20dc16383850a3a3b4432a841915ca1e440b3882310561ed419b84ef07190e1641b82c707f50c061c0837d09ae0ff4372838307fe0c041c287bc8a5f01e440b452180f21484163837d07060e043c887950ea21e3c20c8ae50f0a13bc2d78fc88a43059c0b487510f1e2b943c2446187060dfc230407980f220da280c8490987120c3c041af86861a6405d8185018606ba260d0750f79128e37e843480f301e41be8381094501e603c82c708320fec812828b0fc501e616380790f4613642d784c087f710643ac40798f7a13dc26182c706fa0e042d7864f09ae0cac5d7873d0dca0fec201841901561e443ac84df00f1130e16384c30832209a261c4c3061e192442c44c389860dfc68844c3858e10643da90c30eb10c3e1be8381061d130614581690c9e0e0c1c0902f09de0a1426084c30eb620ec3fa903f0fcd130e1be838108321d7a260c7f30eb220ac81f87e28967124c32c851c858f0b1c3de910b0ec5128e19584d70b5e193c2514395811e0e5483c44a38d862eba230c2130de61182250c11b16462c32246c11b0f0111160d387a2863f05a41c18381094e1a8c0c742c7858e0c7a221c69f0d2a420a218c843080b03440c88b7d0d42180c3a490991e323fca163c405058e0e162778858858f1e0420283850c7e0b1c0b483830702136c19b86f90cda1a4c36287350d3e415c8408b750c4a044c2fa8431088604ec0a88bc3102237b44094443a14e063c1a4881a8863044c21890a7057e203a218c37f02a6344a202c63f0f0205a41c18381080a136c19b84310692110c37c866d0d26))))) (q (q (q (ReplayFast.packedGroup 6 0x13847508ead1e4a061c2038417016d098618a80068473001c57284050472108428286570b36127c3848deb0996152c26182c519c216dc1308263170114261ac85088b13162476f45b786c224f22a8c6870cad10160038ae5000e08e4210849f0e1237ac282865709f6132c2db854b0d0e18cc202855105f217b619d904a8b930cc44a045c59a4a099467045b7800e14142bcc6d90cad154e0dd80611f421a04336455184fe269449f875311ad152e1b089688a131a2c17a8f950b923b7a209c94b0ea62722202c34d0a11097e75a8f9884731414324410588ee154488f884306a21012027c7431bce13e483590a70c5a12ec02740219576104a003c1050ca2097c83a8105000e16dc11c89270a862b2c4ee84cd004229c2031c15100c5150e2458ab884bf41d42db8105000e097a287c6412211130e35e8e5a88a30cfc26140238aca008a218c4cf0ee90aae17682aa8207193c081441d8bc619d220bc4bb0b89074e2a581d284b30d9c12c4299862e0a621c9c47d0f3d0e163269094864708b44f742c78aa60e4a15ccf4d045a0d548b3833b0d310ace20e8ab884bf2774266825f15950a761a3834b113d001e20d800684bf0d2c0578ed5086108e61a3834b14e504f627487470d3e1c243169059214e1e2428586030b7e04e40688322820b2a9c0038105082e2a7a082c4cd0a0a41d42db82b3020a274c76a8ab6820b41a428282b32126142c38389d3156e03561a884f91bce1d0c0c8818f01a204e42078ed90b7e3fac23a40af9702395c068884a80bb18fc3908b81001304e40688384800f192c2db80d50472114c83a84cd000e002402e80af222e03444258792820716bc87c40af86921334274850d0e221b2c01287091bd629cc52f829108f63ed488e8a310bea0ba41788b2513ed017626689b5137e0d2c273832b0a1a11ec3848711134637ac3658579018243e401282c70b5a26c41788fa11325001e48688d90696139c3c991170a1a1c1c3848de71bd6063c02e80068013133400489bd09d20d240574009921a002446c40af8a1a1c1c38487111bce1a54365818f020a25a2004c34909d2241c3b988c90996143488b87070e121c446f386950d96063c28891410036040c02e813d006602bc004423981aa29a2082c3290a2205445e140d5899a04141a3907501aa139c286870704fa0a0411c84e70a1a26b415c899e81ab04141a380d50b6e41d4282865b13d213a428687070e22379c365818f04fa0a0412f911d05d205640a881550a1e295c5158dc11942314c1488b25011a114212fc12f1131041626686d320ea16dc834850d0e0e08e455b40d5899a41d448d88e308a60d24274850d0e0e379c0c787110d961c246f5911701aa05a41958625223a097c36085ed053a041201ac1030069104e209892085730cac38487111bd61b2c87c86250a860ae41b646d3a0ea274a367c94316ea2702363c0fb01fe038c04a41278682049c0c0412f8af204bc363901e8d3b13ec7d386170d391b3602a87cf22cd1b1e282812f218e195a361c2f521451afe4608ed510fd1a166b881e71ab91a0e1c088a28a5f0cdc18c418d81a204e40c6412f8c9a04bc2978d2a840b35b4667412f840a141409786570c7e15e428284fb1f4e185c2c48edf20f611c43df84910be10b1669081f119c104be2828657040a0b14342812f0922166c04b8200825f1a142bc835906760dc4162842109f208143419133025e0b547694685840a2222162c57906b213e4102833b0ad222241b886850d060b1473390fd00d201ac1c2468399c61a0c0f38e0b1fce3342342c205111214bc34246bd89f23e9c2c48edf0d451ae619d90408d6708240f78d728c87190c49d46ab953a1d4c4c742c38ac20b0a354c48715891426282907b08d604e423b85088d4713ec319847483572ca40ef81aa8d3b09bc1714699835a0942345c6170d591a262ac90b08d0f13ec7d34685982a07bc67043859efa0e1231ccfd5229d186621e8cca8b4b175c69242058af20cec102913e8893108422485a501211126022804108911696035901c870b13e479f840f1db211d41c286190b49095e12b86690b6917ee1ee83e30096164c1cf458789f2103c2068f1907d2161a113c2270c7208822c3c5871d25081617c857883db17ec10281ec8d0734b40f88ce28d031584337467f9d962ffc607815f182d19f62938f7a8cf719d46e185d71b9119d62e985df1b8919c60b78e3e8cdf3ff412a466d8376398470446678cce26da0f6c1ed185119ae64c8c47029e32f22d2c5a50ba119a612b856504a1030e21080c28ccf26c410788d88af315e4325c63f0a0a396c15943c587a20f1461942878ca20a1a2bcc8ab0af2192c7368b6917a1192e142889c8c6f160c1f141b3836618da324c49d1a3d18e62af8594886311dc88f855109d20d2421846139382273410788da8af315e473686128c57011478246138842184c2488d1d07523b4c8a882d505b633fc7ad8cec8af339b42bc4613977234aa1e4c61307920ebc5c843c99a2a0f2460946139a02341c1de8c108c1f0c1c7c6460787c60f742ae839e8c0b1874116880c8bf730c40f78d628be322dc451820f10d5177627491148b8f19a47ec81808b8b052c1c2c4fb070914f629e89de8b87052c0a180268b6f1414109459f951e249c1078ac48b3310f42b5458d9506) (q (ReplayFast.packedGroup 6 0x132c54b898b16ea1a6c3a090d48567132c1a382b309ca12042a642b3952e21544c542878022139c13dc32b0631062627080c1068606220a5c35d07f900860b58b431c02125c5f64011804222ac01088c1004200440a541958f7e1ab41c380731d6e1ada008c0071176132c11a835310fe378419e80110be1052e01081950296120427384cb0a161c2457f8874832b052c6f0848109ce21d45bf88a28297001c45d4021a216001c0a58195004241cc55884cb13aa213417f831880432b94003833d0a0a2fa401041a989024312010c4cb004106560ca80072216132c15c41958326052a0c1c0e50305064e28283530351052e88584cb000e455c0a581930902142c0ca8709084e25ea0cac481083637843554193a2ae132c558898b16561c2434a8b751bc22a5a0a5c00722ae132c0c98481046a052c13d850b032a106c2ba8709134e0a1c4d9414b8836052a0c9d1570996064c13d89cf032a106c5958575147e1c1c8878a648327455c0c9852f1289064e26581930b4e106c5958af50e121a5415982608327132c6f0841b165615d4384896721da29620a5c481099608d426585070e1237ac6f0814a83070d746f781930952037c03e813f01ee1c3c07a80410305124602080fe83132c6c0c48125092201fc38190348923038c04280f8874301ac07e42b9955e08d44e9412f81c604ba159c33314a509ee4bd8975128608d61a8884c838325a44c480131291013e5728aae804327a453d8ad700270d344264007809e249c010804f0036070411a8013009e001c1458a4e800f001c0b5804f0922020470084710b3d08d6010804f154d004e0278983009e008400d804f002608d40038063033221ea11ac0210026013c45340638652133c2748349046a142c09680630e4101765ba8a7c8027008402780130037194c55340138036004c003401b800e006c86384c28037013c4ee835100421414314865f09ce001c02784cd00ba1c1c3888de70e861b2c0c8818f0c5a18bc06881390c0616fc13d83a11f520ba4553801b13050176274850b130608d455340218042013c4934021800e06640e0804f000e008415c8aca8043001c1aa85050c5206a4027802113ba013c15989830c8e133c02e402193ba0d444c18647099e008472a87210ea6180c09c87bf151d008635480210a8501761a8805c8987013c56541f793062dd454740098012257a0e0c04f1165050e0e08228809f001c0cc804e827b0be40fb40d5811a03fa027c04f01aa238a04ec13d013904be04280fc81ab013c06a841b09d204bc8c2890081ab050c06a449f918e0a2c46541438572001a06ac0d5009e190a06ac41b009e035409785bb17a9035649d84e901aa050a24ec9010666234213bc5a7118906a632b8e2c828713a426580070a1611dc0748842809f013c31f80071c5e013c0d48536809f013c8638006809f06a40a1804f0e1237ac0d4812f2225013e0d4812f009e1c246f58276809f013c38341439102132c0a1850a892308b43e1412982520494243c0db01c2009a238c343045a030458d87c31c1e19a481185b50b424382218c80317490e9e1ad816b068608b40608ba5088a19a41d344178c7628ea11ac329046a10c45e1869302b2202a143c69512863cb436742358a220ca4218815f178506a611a8007035218fc71782868573173c15c41a9800e431c20b82350a0a197c0d444279bd60d8220bc007046a141475482130cbe2d9c70083a1082708b442d43eb8e121a548ad43a185fa33fc1c6c49b05de3b0a1a7cde1062a0afe11680b6857303a420742778c76295a135c0c1057109864b0828912ad08d63268007046a0d54074868d0b9e09e413b830b05a63a3a11ac0070a0a195c80f81a98b762f6a0c6c0fb01fa00fc066413d80c219a2003c64d000d041631f8e5a816f0cf406087c3220e461a052c26b0149008676a89dc800f008400388b280132dd45194007804229c4266800715ca00844ee8021124e008408284f9001211dc5658487158a108405b4009a25e002411a4105800e00844938ae513ba13341a78105027a37842cf413d9daa13840d085431e4a395c2df838c820b133409e80af9bd61a544c1814720ae37dc5478113057d008620d802080bb02bc27386291daa0412010c007004204bc0c6863b08f61cfc27184e90dce127c2b4887f035201720c6c12f112d050e89986bf0ad1017644b913710e90086010805d04c2001a010c05d00420ea4003845320ea050c3148617031a37840188d111a3e15ec24883a10b7a1b7c69386ff0c19063623b8801223d052e11c8bae8287132c2ba89e880bb01740a184770996052c30b8e5b0b0e0634238414b899613a428687071bce29ec3c48009214d050e02e84cb09d214343848deb0042001c20984fb082e04e40a5814320da034420683eb004e022407e44179cb6185c34387bf08e21a8c2a584910956109c19e81871e4a13f407b441386a6141432b8e2d0f0e104a02ec05d099613a428687071bce0d342ee80d1031e04e420b405d89960d3402e8d2a81ab0354383441788ee3eda209c4cb09d214343848deb06c20e044b1440588262392131d0d51391098657289bc84730cdc2e44021804234aa05bc61708d5008605b85050cae13ec23b80210aa218cc7a340b7800e141432b81a1047209843438633067a05ac2848d1f093a) (ReplayFast.packedGroup 6 0x4e26680070022002402e8ac7002600943848deb08d203644e189cb13520e4c142802113b211c44da40d9804a1c1c6f380090022141458480e480272b1c26680250e1237ac3838de70c3a27740098b8701a229c423481ab149d02be057896d023a2602057c11902362a2a02ec01113061334003801100122b1c01280af00ba1c2406c87091bd6380c52740d9852205ec19f8182815f13340038011015e2b1c01287071bce0362072d1530026298206ccaa722a62772057c4cd0022001c5638025015e1c2202ec4cd000e00440a38ac6801300240d440218b7221ea004c4cd01b200440038505035e002402e865d0022191c01287070e8612043848deb0e72001c282846901ca28f453080210022052a02ec1930013001c00880d9035e191c01287070e861c2424080091bd61a540b686470e7211a4072897300ba298451e82911c020cfc04081828013004400380d9035e191c01287091bd61a5438387430a0a195c865873908d228b48298008835f22ec5728aa3050a066453640d9899a191c06c40e5869643e42e98e5681b3004407280d883530044565414b8296153a03ec07d0d25017602e8972828f0094384869503ed039611a89dc81b3001c0088ac6817b011c8af409387ea0fc4251407d8de2118a027c693009e1a5a008c64d0021018e06f807d01b2024c179807f061202f407b80d70849013e375816707dd0096272883c8023013c1b38011028e430c28280250cc238bc4464025809e00440a384cb000e018c86188bb0902139428587110d9638d444e8347050200940724147809e00440a384cb0902139428587071bce454c1b385050cc238bc14289bc828f013c00389e1065613a418c412d85ee410a072c88908a2228a031c0e5009e132c0038063025a262427284810a161c246f581a90332051a0d4c27d12c104b61be84e50a5d018e265806313121394240850b0e0e1c246f38deb22a604b2031c06303520fac41c41a980c644dc4d541478c76256a072c04f01ca139413d40e58022001c02781471176039c4398365207e039419f83670a0a0adc146828513e6051409f82d50aa5051e45d903f050a06a2072c28501ca296439f8673028e259a0d4c9b900c6259a0c4c35904d242ba027c04f0311058e0748162831316ec20d8bd482c7076c13c412d8c7624fa027c0110c3a1414027812d1c022d9c3618660825b013c2658007025a058c55784e50902142c38488ab0996098c0608bc70312120420f84e5000e141424b866117d631d442983f11b81058e096804f000e2abc0b18010831327340098a6282c7132c24084e50a161c246f58291067e058c0bd8979030737ac34a8e4682c7132c1b0816282f706ec30e833f176e08bc1af829102da3c2c0e381c50136035c281859910e5058e4b28013128504b66f0804e81cb0d844b3404f8022132c003804f025a058c0bd84e50902142c3838de711560e9c23880d101ca2e1c309417b800e22ec53f8471041e2aa20b1c61d069e06ac45d80d109ca120428587071bce2e1c71a887e825b013c008800702c6060c0964163809e004419d903f0d9a18147a682cb0d1904b681f88ba809f001c0b1804f025a06a4008835f060104b60c48aae809f058c027818305d217b4008404f800e013c0964163800e05ec0b18aaf035322ac2408505221a163424b838282c7001c008818902c61394341416389961204272850b0e161a4406083151f82461c08981a902c604e477686670506267a0c4c505117603047e08479092e16f42468d3282f7001c0bd804f0312132c27284810a161c246f58695035e0d8443841af828e21d20c4c17b15ca060e26584e50902142c38486951506051c4bc404f809e22ea0bdc12d02f6132c27284810a161c2434a894916ea271a0bdc4cb09ca1204285870b0d22004c0d48a5d02320702096c12d090a2caa096c7090d2a14044c44011800e0044143817b025a132c56b84e50902142c3838de722a623040c4818313d1062688589af04fa26fa096c4cb068604b427284810a161c1c3848de70dd237ac8a98189035e2d0c45c829d051a222a14ec29105ee06ec15d8437164906be0ee8263086206ba131c0c1068640640f5818101be12bc0918703176d06be4df82811341062609684cb09ca120428587071bce454c3848deb031206bc86a88a4835f0e9c0728262831304b426584e50902142c3838de722a61c443658189114a0a740124189831200941a3910d055629d20c4d10b139104b645d8189035e04b454b81dd051a28920eec0c105ee06ec704852d045e045404181dd206506be1ca81af01ca0e9a0c4d10b22ad04b601286c90dce0c9417684cb025a13242458acf03122af20bdc287131e0a1c008800702f62b5c26584e50902142c3848695050e0ccc52b417b85662b5c26584e50902142c3838de722a60ae43848deb052205ec4a5896b0ed60cac31385ad17cd05ee19484cb09ca120428587090d2a05ec05587071bce454c15c8291067e0bfc1fe833f045a1e5c3b543fd8996139424082b914f50bfe70b89be85730d1c140898f0a161c2434a8291067e0ca4288812d02260ba415d81bb14550ace26582b909ca120428587090d2a0ff420d82b309961394240850b0e121a5417f87071bce454c282840501ca0c8c146871487fb22940a3887685ff297c0a3896a8573))) (q (ReplayFast.packedGroup 6 0x1760d581a91b2601741e18da48607001c55f41f3800e07ca180c007114222a445f887d116a1914250862c85ff0b2c6a342f38cb2413a16ed0d50a9d0b2e3278641156d0b0e0038a26857f001c52a42b9800e279215bc00715310ace0038a788553001c568429f800e22f214cc0071bf90a3e0038ad88503001c5594129821604ca004c28f02520e9a003c64d001221ac326800684ef1614171426b80d60532003c009124e001c004891104d613a41c0426ba2160024471419d833a0322134c5e71a7d03be32080ee84c70d6c82f41378c9a04da0c1d1110305096613582be83ef07dc52d4241a26e2ae20d4c47703510656747830b032908d607e81cf01fd08ae2e58d46832b03a4804418986be0b9a081c199113902ce6618dbf08ae36ca009c23b1b09004611581670165001e13180070022004c8738102822f00c4656845f1a21004e00382630a0a004c7548e011cda2d9a009c6c304c5004600880130011040e328891a802718fc8298262800f09dc009864d099a08d427282690e1237ac00382590516040c47d4007853e098c282837f0026193413b823504d21c246f587071bce090417a829f068205ac14886f109ca001c13185051ede06241198299022e065424b8e970c0618e408a904902722d642a383e10502247a14fc0130c9a09dc11a82690e1237ac34a849d053d090646e863b11ad08d600980070482248c47e84e9046909a62728268832b0a4419c8194853f23ec70188cc853b0edc6db42878d6630ba0a1c08702850a0689d847f07f509ee646815b184109e665e845f1b5107f60fe8d2084ef0664131cde104c509a6595892684c707dc00982851235096647c918508362452120c00911bd08d620d847a81df16c419a80ee841f44847e141f981ba10320fbc0131215031620b8a8e807f00fc06240b389b60cb405981f70c761cd439f83050ce60a7a0fbc5b30166090431d41f38cae37f20e0c303055106be1ae81f8835730d40d4c1a9078a01720d4c3bf07960f3461b41a59a5e306c0ae8c868347321463d815717fd064e624912b077230f20c5c089010a009a0c3c58b05b9051e0a38a67050628220c1cebd08f105ee3a3869f108d05e606d9076822f0bd414888ad0b2e045c2c186ac82db3c5c1734163846216aa0a5c35f1c9a3e542c4863c828f0a3414289f4824f068c0d2830481cf039c79f406180c23e5c07f41238bfa124c25584ad071e1472077c5c10865039626e844a81bf390c1fc8d0281b30d045d0812301ee061a063c09b0c7902c626c914080c7176c69d405d9b3636e41e38c48804b096448d4021926e249c010805d0b76037c02e85bb004a018c26f8c07067a069c5fa80a1018e02c443140c78c7e195449d835510c618ec39a90db11c5018e2d78062816309fc48540258c7e1954012893b034e16bc480863b0e6a1d0c47190590bb6348a012c0e5004a231c31d87350e8602c4464905b01b102c680288c3051209da012c5af06c244dc50c80b10e6a1cfc6f3867320ae00940638ae511ad00963b7825b200a009446b40e5920644dc46940df97b616bc06f4063801a018c63140df8bd2348a031c85d0166218a02ec86b0f66409402e8929119a1904031890701be2b9446e40df8c82416c3a387490d2a1a840f9889280c7409446687b3125240145ce88dc80bb017403140d995ca230a031cae511c501763cd863f00ba409403188d1018f13bc2d7833706c2286428787350e7e02c43b98de70ce6429c3c4803520ad018e3cd863f00ba16bc81287b311a624341b08a19069a1cd439f80ab1bce19cc82b80fb01a2064427689351da224c408f8de11225017681287b3200a238c49d8b9d11a10086010864f12350156337831705850086010891b00aa0a14584890880ab249c010891b10d6015402e8063200a238a02ed03f050a442c46c405590d6015402e806385160a1447b405d85160a340b188e680ab0154142890a80ab0d24195861d0b5e2ebc02a87350e820a347008de70d960db417480c701a2062c0c8813909da1a742304021804201740318939123a0a2c43690251205018e48d80d90042018a03fcb1b00fe40a401340d98042017406c8919122a40942d785bb01bd0366010805d01b2249481288fb0b7616c406fc6591a8d0366195834b175e0a2c39a8741050a1b2c1b682e901b2442c85b88e1204a235a06cc909204a23da02ec05d123a24a44699137120621b4142890d045a0a3442d88f480bb008402e886700c70a2c4318285051a219443090e3064603bc42f405d80ba246448a88cb06c244dc39a88f90e86018c46d900520ea24147eb891680c71d0c887905b1209017602e8925051623ec03188dd200a0a144834063850a241c871828d11d90176195834b0b5e2ebc14587350e7e1d04142828d0ce61b2c1b682e922160174461849f1192438c462405d89ae28640bc80b11bce017485b88d70826235202ec8d90ee6009685380350f110086320864f1239006e26b810280230024008801a80271934004c05d002600840048025002222ca012ceed01be1ca409f80f7024e0c3a010c0111166004c02e80630022167a009c0d9002601740b580090c3a0044003802113b6272c26680250e1237ac2348285135238044da402181b200440038ac7099a008442640d980120174009835f05ea2f3a010c349154d) (q (ReplayFast.packedGroup 6 0xaa46f082030b7a05cc098811b191105960108de10b7a05e40b9813102ca06c408c8c88836316f4644811b15250596130901f004205e40b983091bc204c419b82f905d2111428e81c908ee06c4549811b02ca07ec63f41b18bee04640d88c7e888b287c2fb8a0284c3077c0bc403386a200ca0efc63f02e637840988261152624bc08c81de84c305cc09880210236077e64185e315ed05e60ef82610c7e2064802830905f237841ad817904b20e041fc80e9081e16fc82c87471bd60314206d0d5143a0a2452743f994560a2452b4381933e0a244d6437f86620cd451d4365a1aa2dc45624179a00a263c4b889490662260c2d784d7086616fc0bc80e91d4e0632130c30905f227ec80f826083930724762804301fd077e0ef89fb0355077e3468656813b08b411181490c0a11141668297013a09ca0b6c1df01c205b2184c30903290c8e14483f886130d6c747830905be09bc19d836506450db62d885af13d90d961ad8bcf09e603ec0c680a308190c8e3468f6284470d6c813416984460c8c0b490ad04f50bee1c081bf226e0dfa0b6c35b02d906c652881b115250aee17d82ba864f2a7c3228ac0800315f4000425182360d92053c4d7014d06de1938645036e0db202ac33f04aa0154128446185ee2b8a175c37d05d60c8a16dc2db087a18f2019c641066e10c401940d38b82416c6f2909f01a61d1a019c4ef00650f361e583b518a90f2e0c9829d07960ecc620429d879e0f3414e43d181360b7a0c9c19322560f441dd8daa88bf12ac36b4451867e38c2063c35f018d035e09880d6886f32c421b8c1a888710fc8aa4437829e321a218c4ef0a1d109e330838519fd10966bd8d8507ea31aa03cc0791c85068e0d18425029e05746574425982e054c60143ed92f2100c5574123824612ca12bc4ad1ebd02e62568f58815308bc05c80a907da095a20fc44322a510760898af687e30e5414283f08837136c42a43fd80720a3414483288727195c57c4383850609fc111409386062b94049416789ee17fa019c1670b5e00ca1abc4051a8d069e320839282a30afc0d882b6828b149c84d4121997e360c0a88c9a822b16bc4ee40eb963a2b7c0a78b2e817741d41ab8f89027e051438e813f028a00840d3812101d6461c05d87270229064667c8c1b02b6321a08ac4970cfe0bd40c840eb828a048401081a701d604540c8c4970306080c1c14127824e0cca0c7c2bf050209f4159412785020bb415b83fd05d20a7c1c2812705160afa093c291164a0cfc0dd81dd0bea3dfc57381aa817f0c8c09d8218807307ac1458222806b0cfc19087cd007202fc0ff4033866e0d8457b8a190e6a00cc6f38127031e00d40c84417883a19ec2ed85e71ba905062d7814083ff0c247f840018bd61ffc30580010e5a1ad40ff440389da04ec2014007800e26ea209c0071309051e00381468043001c0104203800e080a204c00713cd10160038a4c87fb001c7d743fb800e23821fcc00711fd0fc6003890887df001c56443eb800e24b21f0c00715590f160038ad48773001c4a343a7800e27121cec00713a10e560038918871f001c5524381800e28e21bfc00715190df6003890e86cb001c548434f800e2a021a3c00715350d0600388ce8667001c49b4329800e2902192c0070fa90c8e00388f08603001c510427b800e280212dc00713e9088e00389f08433001c4ce41eb800e28220eac00712ed06fe003896e82ef001c5144169800e25520a0c00714dd04b60038a6681cf001c55a40d785fa126c03bc3891901005e005801700ee07aa048c64f1505022e3278a0a802b02441d4801521c2076c0f2825b0116035c10f821904aa1c4c2b180e70bce317c6678ce10b2215cc6f981d481cf334c6908c61073a341a06bc08b03b6438400a80e70676035c10d812c81db0f8c03c83de811702440ed80ed037a022c11040ed83b6005487080e706123ae41a1833b045a38240768689082a050412a86590596087400380210c0209ec67f40ed83b60cec8708223049606fc0a08659059602d669f85df1a8d024600a90e101ce05a419181db045a03b442d8091016a08941258e4300b20f244574169a1c20054073833b037a09543898559025b173c32c82cb00fd035e0b48254816b43842c086890b2901fe69f85e71a5501e624a8fd4809b30840a78c8c802b43d41ad8015068608b40b5844509a60c8c04f90e103b6079403f8177062a196403c80d700de053414b80b5064201342b18be317962ed45c983ab1de101e60ed835b025a001c00a831502ee030403f88bb00420a7c03c88ab060222948718878860316e443f41778c7e43dc16540c38cb2401c32b407f86b6076c00a84d30646027c2e1812d0686030487080c31f6241d40bb8325044a2c7c7f7807f081211d4259860306010c9600a835b068608b40b5844521c206fc05a4177802a0d0c1ad822d02d611148708415009a02d200ac32301d2005419d81770c7e38bc1654177815621d4449869b0e820d844594161813e03cc8674015a1c20c8c0ed822d01d2027c00a90dd1d32433c0b081bd02d31c4c2ac822481cf08b48788e0e812713dc0738092809f046c0278c828127146c8618658809f046c26a847d083e13b40b4804f012605da18cc4070c790c1630f862100a5098e2af8894844f089c2cd41ab800e26320d4c58104c5) (ReplayFast.packedGroup 6 0x322213dcd111a0609ec690427982de43ca03bc13100ed02ce059827908b2115465d4367982609cc60843659b4636cc13e8c5086c331141378c4e86af3c3c0eb434b869601ea00fcf2f080e14ac00f434b8cca19da1a0cc0f19ea055c65343359ede0bdc730432f824e33fa194c337066a2582193cf0f060d0c8e2bf830686270c4c860860e85e30bc444440c5808a0312185c4f108be11b20fcc4f303f101ee1d4807a86130ea41c841d78752075a183c3a907490c0e1d483a281270f1c04942f18b1e024a177c3c301250bb61e0809285d7120c04942bd877a024a15dc3bb01250aa61db8092854b0ed4049429d8766024a13ec3b1012509ee1d7809284e70eb4049426f8756024a0f4c3cf012500060f4800084db0d7c1e840178686005a0cec09b0339098e19c82ba80131384004403f81e600fa130c58504c509661788a1c84a30efc0494241874e0fec20d83b884731224049423392b210cc49e412b914604ac45b422b810e020c013406b80d637e40a641f38cfe00820f5c06f0e05057633581eb02a6057460441eb993231f40ab8c0080bb01741f2809283bf1064049406383be018a0f0c3d902e5077e2f385a483ab08742cd41cb87ee3d4a0e4c1bf0383348c2f38d38837f177c2f18d20836f33dc0d8c5e719e5018e0318d208017002c007888f0299068e2b18e6e826f0e1431f82990c7e04dc1ac8af8832b046408d8a348327047c175839482a30f8c0a8809282fb109463383f318d105ee1ef83c90125037e1c5809280fb01f484040d38bc2177c69f40b185ee0af2049c0b11492068c4eb81931582024c54f8ab9069605f40db40b183262b040d189d701262a7c06980df14d602c40bd40df83262b040498a9f01a622c40d189d7060640944bf80df045a385c183833f21b6065206fc7470d3e38ea058cab911620c0c812897f09b6064c5608093153e034c34a8deb15fe3c1c05880df21f1068e88588b0832b1b141528a88812722c4049805714d5024e18181950c7e22c404989d703262b04412905b01221d1c4bf8deb204a292431d8ab8832b22c402b8a6b1162024c4eb819315822094181904f012225fa0c9c1a3032a064c52441a3832a2924181865505162a7a0cac1a3032a25fa0d1c303204a22c20cac3030f662a7c3278194832709fc0c94195832a0904524419586061ecc54f8ab9226e29241468a17050a005453541939c5e29aa0bec64505d218ec13e8735216e29aa0a4c1a30041047e08f82f105de0d3a08fc1eb05da09ea077c0ef06820df408f83ea81df104c12881be81a70d9c3148326818b0e6c2b383988123136c077864101a5013e4518091029214f4101804f20a2409454e837f151e10c40628a5c809f080c04881490a7a25c44888131151e0cdc54990810d361d0408d8c83009e10641b0848d151218fc29f40918b1a080c048828b147640944514091922202444b8414995ca228a048ca930b1a420c34d874101220d845474035829200d20bcc1d5071e44dc194416982d200820b9c21f0b3505b62ed85d31a4505460c983cb053a0f3461f4115810e3f9204ec059047a293a02bc355013a015c31f809906ee0b4c0be40e1826210ec801405780ae0d8c02b80c502f20cbc80284db022a05cc0a88355013a05b40ca837105a64114070822d046603a40c6419582a202741aa805706160cec111904503c2186c29584b50b2e105c13784f31dfa03ec2ff861082fb0c2c822416d813a0314301817d1e9a05b41b2417d82f202741aa82d3208a0c2c0ef837682f3015c07080c5013a180c8028949131e18b43a38deb06622ebc4c1417381c2031402b809d0c0605cc0bc898f0c5a1d1c6f58b711da2261a0bcc173018a027430181790e8e18b40be873f0ce60ffc49d417d86c22b2a0bcc0571bd63b441b280c482e703840628057200a37844a4823909b6045608a81730232238a08ac057200a04543b641738e7e19cc0be80ab1e8105a6098867e81c30c5412c8057018a401404e860307020fe4331840c818b015c802809d0c063784070816912e2271c18a825920a203140b6c66307f105a607083551bc218fc716897081c3015c8028de1138e0274301816d1bc203840b98169153905ce0b680e1046e015c6f086550b7608aa0b6c0e1046e02740b682d505a60be41aa86031bc218fc1bb830b04e609c42df80d102f205cc30b85bb0b9600846588289027627fa0bcc4ef06a2405c31841739bc22a72070cde101c208b451d40e1813a05b416980e082db015c802809d1bc23d3404c863f0caa271c51d8a9d0c0605a671e862c80af015c0b2cde103e5015e0b2809902ca027480f83551c5a185c30a81511bc2015c19981b10355015e16981ab02d207047c580570b360f6419186850392060a0b2c09d0c660594169826c82cb0274319819482a30be41aa83710616216a070c3552089027604e81651ed20c2417c80e901f603f430880e1074205b204ec09d026e0c240bc809d1bc20be432b90d702e605440b441c985f232dc8598f0307b21134202841c83830a1c613853a82a307040a88cda8383072c1ab409d82f20c246f0835b0c3a0704130836f013a0722130c1c102f2378480f81c980420adc85682be838305e4184863f203e0ccc0d8c63f1cb62eb426d82f905d2378415b82c305720f140a881c122e105960bc802102ca)))) (q (q (ReplayFast.packedGroup 6 0x4bc01c4081810203540c9842681df04dc67f40d58102001c2c2859704ba0ff2040c14705fa001c2c282611ee22eac1fe40398b3600342ca4007800e00e42f98de1010200e42af80d50e6e38740a340398102035407a80ef02f2197409b8769007103be06a80f50102001c14f83530676378470983770b3642cc0f0865707ae13fc2a0825501e63cfc76c844701dd03d614f834306f90206003829f011a087c00685950b02020432b81770566089c04c81268103003414f8007011a16542c085310206087c1c5814101ea02041364141836614d433040d5800e035407a83fd02820a7a07ac29f001a087c04681ba81ab001c1c5829f01ea195c330835f0302003410f808d1f32040c29a80d483030a7c07a86610283015c1c182b281eb03d40a083fd02ef001c14f800d043e02342ca8103035105060c780f58f0e0a6206ac2df01030a5c135403982f206ac09b838b007205dc0408c570431024609b838b074e0d1c29281f681030e2c10c832504b602440bb400785760b0c04082f901aa063c04080d505d203d42d6814103560a0409b838b000e08fa0a0c559053e0d0c06082311f8e060207ac66101ea04dc6a38285028103d609b8bdb071d035677e829e81030a7c0e883270442020406a8265049a092c0de80f5090e0a5c2b742659c4217342d184c081ab0a7c193822103a2035412680fe844f04dc6c782651acd03560c7829f064e08840e88311028a09f4113886f01a90c9e0e8829f064e221c07f432783a2156419385bb0b5a04dc14f823103562864055897d028d08c614f85b504621f0a193c311213a07460e8822105760b0a14ac661026e0cba13ec5790131024e0498c171a2609f468241d18abe0a7c19382950132195c1ac83710672309c08a81d0852b0c9c09b8661024e0a52193c137062219845ed83ee862345bc70942f38cfa3dc215dc1e5057630340f38c0b0abe1cdc60e85db18290aee0f281fb03de33242af873719d2176c67042b780da1cc2151c38b05450aae61181ef1aa900461f78011057d046608c82b685470e9c15589de852b16ec2028d8c830f01140c34291810e061a13bc13b194d097e1c58408838b00340ddc10304ee1652081c59b001a386a019c337116613642d78641175e1cd43a18033086606ec32088bb1fae040a019c0330b82040a0ddd07510fd040e081887e806700cc4594187809603fa045c067064d00fe14b8186802700bc0fd807a801b00340dd808b0ab2156c0098d8b1b0a188c6c44013801a022c695855b0ab2157c04581bb001a0264667836b059638bc2f08dcb05462a0c534825d04fe290a006c1bb0116157c2ae85590ab6164c2a2800d007e348c10b8ccf03ca004c35286af1a22079477b8ce0807f07940e2829106c21a943918d110c52174c0da863306ca15ec30440138476004a006c5590116348c32c83110ab2156c045855f03760cf419d800d05761d5400685590abe06ec2c9808b0ab60c4419c8295199e3d0412f400d8ab2157c0dd85930116195c2ad831106720a5419d833d199e003401f8efd04bf097c2e982f2862315642af81bb0cb2404425e42f39b9e0a8c6c342bb8cb2333c6388c6905460c4414ac6591662172a106c14b1a0506d61068c4c8027004c0da91791aed004e01e86f700263efc11d8dca8523333c1ca83611f7e35dc6be827d1861024e1b3809305763402138c3871cc508be3278aaa837707942c9855d0116087c10a855f199e0e542ac81c516321a9435781bb1ad23bdc6c841c5838a3672106c3a31b3d071e2e98d24838b36b413e8c4a8377164c10f808b0297305413e8d10824730441548d008117178c2c981df07de022c2f48123149e40943448add1305048e0ef812304fe015c538412383be0a2c553408b8b2601a60ef88b2807f13cc2948527010e087c10b803f019a026405080a30caa10442e8883f04e101562f1805504de0aa461c40559b2a0bbc621401f852240fc19f835f09ea459c07f80fb1ede3c2c034801f038e07140dd80c701361c0c0a581cd041a10a414a401f84aa0cfc8b38f6f045e03fc07d8069207e1ecc1af84f50c3a148433780550ac615840208335012a001430c856b07b603fc07d8069012a09548b3801f0a2a399c045807e803f048c28d801f00c50a262f48c82814f029c56b82f3065a015c57284df16ae0a245258a37135628bc1988430865b41545a183a507410a26179805715ca0a2418a832c87532ccc82e817a865b266c50d89ff13e60cb421842f385e6029e1d590c30752137c5ab846f0c9e008414589ab14960d2405343aba0a22aba1d4ca9516860e8427a8397074b04bc24c43a384fa0bbc6d743a189be03621b0c3611b62313c13e8da08733306c684827d1a2d0e566679165007a30ca1b0c3611b2e0aa461d436185de0d820e5c2bd182905f621281cb02f906560ca89608723343c695826f1a390e1668f8d0504de344a1c0cfd90baa03fa1bfc4a909560dfa176c1790cb509ee13d82ed1a0e09bc68a42ed85da0a9468040b18f0e06ac058818e86ff3a7c2354179826e0dfc14f8213207e00840cc81ab02f2049c19b82b916f60f121bfc333071606ac1bf8381000e136c15b838510a90e0626d839d04260e021c5d10b053d0e061ca812d069e2ea41f0437f835604dc0c780b1028d0df6060852081df03bc10181310b7a) (q (ReplayFast.packedGroup 6 0xf642de80250bbe178c6e34025809e16bc08440138026009c07685e3004903b601385e3002603f407f8027038e03b42ef8d2081db10f485e81030f4a06ac1b64013804e004c2f18c148027008401381410026045401780ed0436178c04840ed81da004a017c131031e0ea2009c1e5004e178c6678e49005e2c643538012804b0bf40128cf28123320c0ad8cf2804f0504013813101aa0044013814109fa04c409280ff01ee042c0bf80fd031e03545ae81650122196430e84c506be19c42d480e91ef1009e010812501fe05ac0b9812516ba03f40c88437013e0b540378027059e043c0c280db0cb2059429183190989061625282fe82e7049404881a101fa027c3cd80cc82d7049409b9163070e10da092c3d9038104262fb8ac4812305042de8021026e306c5728d430a7a02440c8836f021234e482082090889024607e80ff16ba036c0b2804702623abc0538d2302762ce404885db080e331a084c14101fa16f408c82f90212040c6e585db1bb1042607e80ff02820be485e844500ae45ac069410381d23aca05bcd1700b600b408980cf0042040c03d8437032207bc05b4103819e008402d81130cee39a421b819105a20c8c67340cf9a2e306c1548d22819305940de40c38ad60bf2058c12d019e06a41c040ad8842452a054c5810071018632789d280ab05ac186831d015a094c8ae4001881e08840008005830e3cca000c0390b0a03a4030814b000200140798054800b03fc02c8b37047a178c2e28a2c8003001408180c3007216142cd80dd00c2059420584bb0042376c0a583991a8a03cc59b81730456049408680c90932083c22982c1016202a46498c8f00023292064c0390a66166c00680db089e167406482630cb1038e69c8d23054a345a061c16501b6030c8988184800b059470f806101ba038c0a5810900823ca400281c9024b05cc0e241099f9a037407180ff039e011c01380cd024a12640bd81030eb9018606e80e30296018401381b503aa07640a58fcd02f6040c01c8585021206ec7e38b0305cd06ee0bd80390a4e06ea0ecc14b01c601840da80dd004e059420584bb0e650756079825503aa0722030c00f00c106d60a581d904423ccc02ac39900aa174c0da42218296105a0ecc0f304aa0b9403c827a83271314232810f044d052e0a582210445052e0c98069029618ac111414b9a2230540a582bd1a06348403c8e45087e2b6c01c8585199e349c11b856d19c215540ec42279ea20c3c135413f96b20104047c35d027e023a111c67d007209ea0f9cf37097205ea0c9c0cf1c86158c73f81f303260dbc33785ba83273914094819283e73fe431581f28443061c782421f82ee04a42244175825200d2067c0cf0709034e15581fb03ce30aa04ec2550139024e1ee8092803f007c0ba829d01a505d66bb82731af9006e2d7832b003608cc39f867302e9007e6bf8d8104de35e2003c01f000d029e053800684330e8400340c5818a001a10bc30b000d08567b3800683f307e400340e581ca001a109cea5000d0386070800684233a04003407980f2001a101c397000d07de29f800683eb095c00341e188be001a05cc0b9000d059e0b3800681db03b400341dd8a32001a0edc363000d07462fe8006837b1cbc00341b388ce001a0d5c7b3000d06a638b80068343401c0034193a062001a0c7d025000d062638d800683073a6c00341818a3e001a0bec5ff000d05e61bd800682ef13c400341658a26001a0a3c48f000d050624a8006826f124c003412d89e6001a094c4dd000d049e27a8006823f13dc00341198caa001a07ac51d000d03be28d800681cf145c00340db8a2a001a06ac4df000d034e1288d74819f033c68882731a05033e14e82511a0103065b986d1002502fe2228d8880d7001c02381cf020e01ac76885fd09be032a05bc2d119cd02c602c80ae815332540be80ae8123131421d81288103001c0d0863f08cd00961c68024806b033c0034017a056001a008cecf000d002601e86b0800f005c0b28017006a001c09b838b053e02041ce80e7069e0044048910f00121cd416e4091802e0204073838b073a00d41a7833109de04b4287838e8103020414282b28103005c12f8035000e0ccc09b838b053e020415180090481020600b832b06660a3c01a8007026e438c887811f03e9005e00b8333035600d408c8017026e06ac0408af6802f0d7c01a8007053e03040488057062a2f3c8c382b3016e005c886901b062e02a430b86870e6206242488eae815300d4101833307163adc24b8183198a0a0c05f8300812300d419981370cc2084c04885bd0406125c0c18dd281230a7c8868006810316bc1f74035806a378414a403585ee37840a38007067e0a7c01a80db015100d60408007053e08b409b835b04463aa401a4081800e0a7c81f8090800f101400381370102195c2dd8dd70bce3732048c355072502060408e2f01221982040c081057d024614f82bf00ae020613f82b2802306ac26d8337000e04dc1768d3f01a6175c2194007802237840088081000e076c09b829f0cc202c40ee818e8023020400381db0022063c0408007042203d40088081000e076c1088217042a04dc0d582ed02f203bc61083f102aa0a84048401181021ae4040800703b60c541c582b905660d340d5813700220bea040c0070b0a020414f805703c6) (ReplayFast.packedGroup 6 0x6840028de1004202340a0802b00ed005e0028017005a04dc0278165027e0084042808d00460504009402d804208d404a4023802e000c0028023199e12dc1ec83748047005c0018029004634841038cf280470794002813707b207b4039874f16f206641c34017800a000c0148d11002e0f64168802d059e008c02287a48047001401682cf07b200a4011804581fe00be03090bc804700141ec82d11852019c2bf83d31866333c1ca80ff00460082016c00507b203fc002821b03ca0f641688c29004200141ec83d3072a333c033857f1866008e07e81cf1802006436d83068033155c7158e4101e20c2200bc005028200640028d11002e00846678141026e008c04483d5044e041c168820500560bf46818ce11a420a6c01e810b1ded00ae17a81a1071211142de8c9c8047000c60a4017800a050400b8019811a05ec07f812501d9005e002800300520b3c00b80ff01120b2401181c8802f0014167814108e6092400b8018805300140b8816f03162baa00cc005110e009402482a7035a02840664013808a320a001cd1100ea011c00c80ff0052000c009817a800701d407e806f01fe0b44015821b00923e8c85e800302d500ae03a8ce10afe016c00291650f4a0d2a014c029195900660148cad008e01d40a88093004234441688075059e0b5400c802f22ca00ac016821b1f8e2ff459380610d75006616782d10aba07943d286bb00a23f1c00c8b3b00da12fc0878061035a07ac07c406d81ca0e7a017c02f1ad625746b7402f80b600bc0024061854e3772009c0050282449c00980790241011e0108029195a01d407e80ff039e0242014c02900420554679402f9fbe3bda014c075005207ec6678fe5000a011c0a0802903f6333c03a8021029e00ba023c02903f6333c09c807500d900a609c8075008e00a48b2802d00c201b60a88fc702ba0082030c075000a0504017cc83056200ba023c02102ae347c03a80ff029e344464180ab000a050409b805b00f619e47208e2b008e01840128131026616b4893886f019204045a88d03199e117422d85570182067c18484d1086a0f9c2004061800a0a6c15a82b1199e074c0dc85570aaa371c1e98da0808b287c08e811b140608644ab40438bd617e201cc2ad05620442002c043007219f40548061000a103c022821d01e60272030c59b0085011600280ee808709ec002c0b100da390c0028043045201841c081bd05f21962021c0b11f9a00140138045018a18fc081804280db00041c0406181620e040a38005218601b2013c07d009e009c030818500f90186041808700c23e7c05485e90bb2361a013c04f00fa166c01380f50002068c08a804f809e179403e404f809e03d41ec83d500fa029c6908d0707ea318203ec0f51a5601f41ec826880fb06f42ea8390809b013465a40618c7e06f417480e3004218fc04c82cb045e049c05a8105094e430c030841f027613b41f68337068a0c7c03e41058c9e25e2071c63f020a0ba404c82ca80db12640ba8043808609ec03682911e0a06fc071404384f622ec0218271008a45f4034839b1a56045c2958f2f081d047e5e183491cf1040e08f808e812f01b40588096815f19641658286813f1ddc2bb820b03ca04c43d28201196e0bcc00985e30349012e098844507123222007c01101aa0584094809f21d60ce419d813522ba0334007804b015e06440a640af815e0a2464640af802204a406a8021032a02bc2d9843702063a8a0c8c1f701dd05e609681f2820710540bd40a7830a029c0818179082a17a440e41858bd2179469041758c7e06f2081c6411595029e3278aa6808314ac852401f803e04b410b88bb08fa00d406a817506823b046538041211a04ec00e81af13bd007e10b8175003e11f4386827713bd007e38680a702ea03d4760813106824234149801f0c7e2b340538de105c20d7c0c2401f817203d41a0801f036e33cc04685db19f618cc0818210830b2b5c4f08989155e0d44347401f86820bac05881850682175400f418582e622ea0bfc5d502e7051c10f416b859e0a9a056c0ad1da5056e49e8999226e2642090c121024b449c0a08e7e824703348ae8e4a8243012c07e809f00de073c10c80cd0886405203cc07902f503b6076802517be0bdc0e140ed9fb205ea02ec86f004a3f5402e4043808603b2077c0ef041903de21185ef01c9010e02182a903d23452076cd1103963482064c0a71175013e0fa80ec804f013c2f08026811f0d740478196814700cc460409581223052040c12d081501b60008498806700cc43a40558abe0272000c141000201a42cd82f11a41010e60c82a5182500060a0859b04f605040de814b030e1b1c21f84411c86020409480c908720e6c02a84c50146025479980430042000407e840f1e72049417e838d03620482000c1bd02820002021c141037a052c04080c90252010c09184391c86061c1cd8055098a01b4000c407000102565a19015019901b60108141037a048c07e8f39030e0254036839b0a56051c2078f2f1e66049407b86590c6a030c0db41258a52149c08c80570ba1048e0a081158b3609ea077c0ef0245010e0a086c7030e03fc02181bd02960272085cdf303a50426503813b132d03de0ef8259154d03be177826f182503b60798210816b0354077404f8bd202d2013c5e51b8500960a080270026))) (q (ReplayFast.packedGroup 6 0x4b400283d302f2007c17b8f950c66376c04d400f800e03f406e80ff0012002c00c861d000a04b40be800f0026004407e80dd01fe006400d82f71106050c066401b800a04b40be801901fe03f406e801301d218740108131003e017407585bb049e091c1668228802303f407480ff000a04b40be812f22160e1c75b814d021e048c16b82d908c2066c0b78017004a05a2007c00701fa03a407f80090016006430e8005025e442c0078387029a048c1af816f021a005c0e4400f8012002c00380fd01d2186408c801906be003c061863300c5003e07e80e90c320084002812d02fa3ffc87280d6800f0024005835f003600240058011000a0234074861901ba062c079800f0232007417e80c3000e18cc2dd8416803b0014097803e803700240058011000a023407983d907ae0bcc020821300aa0732008c00f000a0234004800b0232103c2e786350c660adc06182e2801f001404680090016046400c861d025e442c75b814d06be0a5c00e816f001e03ec207818d0b9e18cc15b801705be0bf41538f271e420722007c009000a04bc885814d02de002c1af8eb70112023408c80190c3a0084096817d05b6003c06d83d903260fa420380c71cea07242b282d50b761f9413a845101ad003e002808d0012002c885835f025a0b6c07980e9025e05340b782970232084c31982df05d20bf400385bb014a06b400783d70139003e004800b02320064194910b06be04b416d80d1027218fc733815b023e282a004c005026e085c05c800903f202242e1400b80420014096817d2216008c01380b501fa03fc06e800f0596006c0168011017a0334005804c80230014096817d004e02d407f80fd01ba004c0748011096206cc0fa80f5004200bc0708025009a093c1238036805f0bdc4414013800a0894024801300b900b68858023004e03f407f800f059603d400283d3000605e4015c5e31a8d006e002812f0046009c00881f501fa03a488580ff001e00ac16580ab098e04b405a8a1d1a5601fc6108a0b0bc60bcc05b85db003500ae0f2802b005a02ba015c7311d45008e32c8005025e442c0118eb7029a04341a9805702de00bc2dd867d1c26091435c81e31ee2399c002812d02fa37842de8019004211141c4802b0bce328a017c005025a05f488580231bc216f4097814d02de0d4c08683870032008401280e7095e00bc07f816902460b441b782f90642090c04f804a805f015c6f08005004a02e40e48005011a00b6759808080470064002812d02fa008c0168de1026200940f080b90e6607e40c5402d800a008c04685bb0cfa14e402b91730c36152420780f31bc20cec002808d062642e40ff82e680470064002812d02fa03fc0118029a24e05e2011cde1003f0014096817d026200940a44019800a04bc09680d5031e080c06c85bb0049005e1238f4280272fcc066400980460544049855d0012061c0c0400981fa00240e88004801301bc0a880930aba001431b830500260e1c0a68eb70302181c08780f70896014c6a8812707d20022009c093000a059c0c3860680130e1c0a6818104f1000e01080131a22001400b813900ca000c1ed8151011a00240ac8457003e054c6418d21060601c436d8ccf1c82164462f831b006900260098d1e8007004c68f8d11002e019409c80210026000c002815908ae007c0a98c1519060c0c1eb8fc70db6340c6678e2b0012155c01e830919c210b48b48d26802f00b465680131a220b440188d6b002e36e40f88044802f00c400980050006311c044808d0086089c0838c991a220b446b580670afe0c1c37186b50db638ac010802907ae0b3c6cc803b005e03cc00b8ccf03ce006200bcd9906f2005c2f982af1b7a099c163402f81f631e40178bef00bd00c600981891a2200e400980050006305404682d50062115402182d119c2044c0f0802901e6011416281e707ae333c16782151a06005c2f982af085e016456140458afe022c0024043800a0dfc0e84039800600e407e80ff039e300201cc0050072041c0358edd031500e6002808d05a23444648857f00ce0c1c36d871f0072079c0f88ccf1936157c1bc83d70be63c6c64e8c970536010c64f4039800a34441688c910afe022a016ccad19e6004c68f801301ea0084001815f182a320c0028089005a059c0c180ca805b001404480851d6e05dc1018601015a378430b8658802f2cdc59d8092801300246888067000a079c00b4009800a0f5c04680210026344423e8457005a02cc65c8f1b03ce1564004823b198100b623e8453000a0224042808d02063adc13581e7021e085450f402383c23b4a00bc57f06ad004e0018c15000a013c0b2802107b20224042808d002e050409b808f00260ba40118de106a6015c7898e13004a05148b94023871a08646568d21040e04241b48a1f133e288c2018956802700140a08017011a008401680851a22008c009402d802e001467983d91a22001465681fd1a420b140328ccf0ae20b4c1bc81170062349c0eb872b1dd5008e011800507b202340168039004a0bf485c84b6807333cc00283d9056207f4667402d804600141ea83d9011202140a0802d05360864846914b19e6340c6908039172900b6002808d02820bf47fb80be8047001404681411bc2015c01290b9005a008c098818f0b7500b600283d9011a081433e91728047) (q (ReplayFast.packedGroup 4 0x18a400080a301aa07440be800a8003000c00280070c5222cc3208009117613ac006842b014602ec0d0833d1d4216bc43f812b00024354198814b0e6a10c40678743113a09ac09e8096801b000c004800b9176000c0028021000e22dc6f081a7114500260018007000a01a431488b30012051c05188b7067a37842e380df0b7a15dc6d04009825a000c003800903ba00ca004c0030296002400580cf02e622da005c0030b5e22ca004c003029622cc2d780031166037c0108239019e05fc6d340078006001c4604001825a0cf40ee83730001001e001800503b6227413f81ab112d001600188ab00060a341428889113a0a2c00a889680070014096817d000e009c07f8029000617a401540078012002c00c8007001e00341798011003e03f40748619025a0d7c2b5900d0c6615740098a1d02da1ec2009c00f025a0024005800d06be40342af800701fa03a430c82f30f4a178c06940118012002c00380fd01d2003430c800f01fe046400c8021000a04b40be812f22160e1c75b814d02460d7c086900d0ab6157c793804b05fa082a006c00f000e03f407480ff0012002c00c861d000a04b40be812f2216003400883871d6e0534087812306be05bc0868461002e16f40b1819c80230014007800701fe0024005812d02fa17ec1af800d0032) (ReplayFast.packedGroup 0 0x968003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22784 : (runProg 6 (evenMask 217) (s22784,get4 s22784 0) p22784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h24 h56 h60 h62 h76 h80 h88 h91 h99 h102 h103 h104 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s22784 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4436 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1004,Z5347,Z1004,Z1004⟩,⟨Z1948,(R Z6756 u104 104),Z1948,Z1948⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R Z167 u8 8),(R Z4783 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u24 Z1206 24),Z5603,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2249,(R (R Z7191 u16 16) u80 80),Z2249,Z2249⟩,Z3375⟩,⟨⟨Z406,(R (R (R Z4963 u60 60) u76 76) u124 124),Z406,Z406⟩,⟨(R u29 Z1471 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z7444 u16 16) u80 80) u99 99),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3739⟩,⟨⟨(R Z718 u80 80),(R Z5158 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6418 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),(R Z7705 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R (R (R Z4111 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4556 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1036 u88 88),Z5403,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z6792 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z226 65),(R Z4833 u8 8),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,(R Z5718 u102 102),Z1321,Z1321⟩,⟨(R u45 Z2299 45),(R Z7271 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3465⟩,⟨⟨Z483,(R (R (R Z5018 u60 60) u76 76) u124 124),Z483,Z483⟩,⟨(R u93 Z1499 93),Z6194,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3847⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5207,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1786 u39 39),(R Z6538 u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2708 113),(R Z7745 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4178 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4663 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1120,Z5459,Z1120,Z1120⟩,⟨Z2177,(R Z6850 u99 99),Z2177,Z2177⟩,(R u62 (R u56 Z3266 56) 62)⟩,⟨⟨Z287,(R (R (R Z4902 u8 8) u60 60) u124 124),Z287,Z287⟩,⟨Z1357,(R (R Z5787 u60 60) u124 124),Z1357,Z1357⟩,⟨(R u109 Z2325 109),(R Z7372 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3596⟩,⟨⟨Z551,Z5060,Z551,Z551⟩,⟨(R u93 Z1532 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2519 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3879⟩,⟨⟨Z923,Z5236,Z923,Z923⟩,⟨Z1830,(R Z6580 u99 99),Z1830,Z1830⟩,⟨(R u56 Z2796 56),(R Z7802 u104 104),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z4250⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4735 u8 8) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1153 24),(R Z5533 u102 102),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2211,(R (R Z6940 u16 16) u80 80),Z2211,Z2211⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z332,(R Z4932 u76 76),Z332,Z332⟩,⟨(R u91 Z1409 91),(R (R Z5972 u16 16) u80 80),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2362 109),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3649⟩,⟨⟨Z585,(R (R Z5099 u60 60) u124 124),Z585,Z585⟩,⟨(R u93 Z1593 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2553 113),Z7556,(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R (R (R Z4038 u8 8) u60 60) u124 124)⟩,⟨⟨(R u91 Z980 91),(R (R Z5300 u60 60) u124 124),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1868 u99 99),(R Z6624 u104 104),(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R u56 (R u24 Z2855 24) 56),Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4458 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1008 24),Z5368,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u103 Z2023 103),(R Z6771 u104 104),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R (R Z3021 u27 27) u60 60)⟩,⟨⟨Z180,(R (R (R Z4796 u8 8) u60 60) u124 124),Z180,Z180⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z5614 u60 60) u124 124),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2257,(R (R Z7199 u16 16) u80 80),Z2257,Z2257⟩,Z3424⟩,⟨⟨(R u65 Z440 65),(R Z4974 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1485 93),Z6062,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2457 u16 16),(R (R Z7448 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3759⟩,⟨⟨Z722,(R (R Z5180 u60 60) u124 124),Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6428,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2614 113),(R Z7709 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4128⟩⟩,⟨⟨⟨Z35,(R (R Z4580 u60 60) u124 124),Z35,Z35⟩,⟨(R Z1041 u88 88),Z5411,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z2128 109),(R Z6810 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3211⟩,⟨⟨Z244,(R Z4854 u8 8),Z244,Z244⟩,⟨Z1328,Z5732,Z1328,Z1328⟩,⟨(R u109 Z2313 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3491⟩,⟨⟨Z503,(R (R Z5028 u76 76) u102 102),Z503,Z503⟩,⟨(R u29 Z1503 29),(R Z6204 u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3855⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5213 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1818,Z6548,Z1818,Z1818⟩,⟨(R u113 Z2726 113),(R (R Z7769 u99 99) u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4187⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4683 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,(R (R Z5470 u60 60) u124 124),Z1138,Z1138⟩,⟨Z2184,(R Z6857 u104 104),Z2184,Z2184⟩,(R u56 Z3273 56)⟩,⟨⟨(R Z296 u102 102),(R Z4907 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u91 Z1389 91),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u45 Z2330 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3618⟩,⟨⟨(R u91 Z557 91),(R (R Z5070 u60 60) u124 124),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 Z1556 29),(R (R Z6312 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2525 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3885⟩,⟨⟨Z930,Z5246,Z930,Z930⟩,⟨Z1834,(R Z6596 u99 99),Z1834,Z1834⟩,⟨(R u103 Z2830 103),(R Z7808 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z4261⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4741 u8 8) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1187,(R (R Z5539 u60 60) u124 124),Z1187,Z1187⟩,⟨Z2225,(R Z6984 u104 104),Z2225,Z2225⟩,Z3320⟩,⟨⟨(R u103 Z336 103),(R Z4939 u76 76),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1413,(R Z5996 u99 99),Z1413,Z1413⟩,⟨(R u45 Z2386 45),(R (R Z7419 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3708⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5112 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u24 Z1611 24),(R (R Z6348 u16 16) u80 80),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2557 113),(R Z7589 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z4052 u76 76)⟩,⟨⟨Z991,(R (R Z5311 u60 60) u124 124),Z991,Z991⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6644,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u56 (R u24 Z2860 24) 56),(R Z4336 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4527,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,Z5375,Z1019,Z1019⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6783 u16 16) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u91 Z3038 91)⟩,⟨⟨(R Z189 u76 76),(R Z4802 u8 8),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5633,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2270,(R Z7219 u104 104),Z2270,Z2270⟩,Z3434⟩,⟨⟨Z455,(R (R (R Z4988 u60 60) u76 76) u124 124),Z455,Z455⟩,⟨(R u93 Z1489 93),Z6082,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2461 u16 16),(R (R (R (R Z7453 u16 16) u80 80) u99 99) u104 104),(R Z2461 u16 16),(R Z2461 u16 16)⟩,Z3764⟩,⟨⟨(R Z748 u16 16),Z5193,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1736,Z6436,Z1736,Z1736⟩,⟨(R Z2652 u60 60),(R (R Z7733 u99 99) u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z4151⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4602 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),Z5430,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2152,(R Z6831 u104 104),Z2152,Z2152⟩,(R Z3237 u61 61)⟩,⟨⟨Z265,(R (R (R Z4865 u8 8) u60 60) u124 124),Z265,Z265⟩,⟨Z1347,Z5742,Z1347,Z1347⟩,⟨(R u109 Z2317 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3503⟩,⟨⟨(R Z508 u76 76),(R Z5041 u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6256,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2511 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3866⟩,⟨⟨Z894,Z5222,Z894,Z894⟩,⟨Z1822,Z6560,Z1822,Z1822⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z7773 u99 99) u104 104),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4699 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1142 u88 88),(R (R Z5491 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2188,(R Z6861 u104 104),Z2188,Z2188⟩,(R u62 Z3280 62)⟩,⟨⟨Z300,(R (R (R Z4918 u60 60) u76 76) u124 124),Z300,Z300⟩,⟨(R u91 Z1394 91),(R (R Z5844 u60 60) u124 124),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u45 Z2334 45),(R (R Z7404 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3633⟩,⟨⟨Z568,Z5081,Z568,Z568⟩,⟨(R u29 Z1569 29),(R (R (R Z6317 u16 16) u80 80) u104 104),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2529 49),Z7490,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3979 u8 8)⟩,⟨⟨Z934,Z5263,Z934,Z934⟩,⟨Z1838,(R Z6606 u104 104),Z1838,Z1838⟩,⟨(R Z2835 u120 120),(R Z7817 u104 104),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4755 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1195 u88 88),(R (R (R Z5556 u60 60) u102 102) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2239 u99 99),(R Z7013 u104 104),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3331⟩,⟨⟨Z347,(R Z4947 u76 76),Z347,Z347⟩,⟨Z1430,Z6006,Z1430,Z1430⟩,⟨(R u109 Z2409 109),(R (R (R Z7435 u16 16) u80 80) u99 99),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3716⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5124 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6366 u99 99),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),Z7617,(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R Z4062 u76 76)⟩,⟨⟨(R u24 Z996 24),Z5322,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1928,Z6656,Z1928,Z1928⟩,(R u113 Z2933 113),Z4378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4544 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1029,(R Z5383 u102 102),Z1029,Z1029⟩,⟨(R u56 Z2042 56),(R (R Z6787 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u91 Z3045 91)⟩,⟨⟨(R Z193 u76 76),(R Z4812 u8 8),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R Z5644 u60 60) u124 124),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z7265 u104 104),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3456⟩,⟨⟨Z471,(R Z5007 u76 76),Z471,Z471⟩,⟨(R u93 Z1494 93),Z6092,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2484 u80 80),(R (R (R Z7457 u16 16) u80 80) u99 99),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3794⟩,⟨⟨(R Z774 u80 80),(R Z5199 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1760 u102 102),(R Z6504 u104 104),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2678 u124 124),(R Z7741 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z4162⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4612 u60 60) u102 102) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1107 24),Z5438,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2164,Z6843,Z2164,Z2164⟩,Z3260⟩,⟨⟨Z276,(R Z4888 u8 8),Z276,Z276⟩,⟨Z1353,(R (R (R Z5758 u60 60) u102 102) u124 124),Z1353,Z1353⟩,⟨(R u109 Z2321 109),(R Z7354 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3555⟩,⟨⟨Z512,(R Z5050 u76 76),Z512,Z512⟩,⟨(R u93 Z1527 93),Z6276,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3875⟩,⟨⟨Z907,Z5229,Z907,Z907⟩,⟨Z1826,(R (R Z6572 u99 99) u104 104),Z1826,Z1826⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z7797 u104 104),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,Z4231⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4727 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1147 u88 88),Z5515,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2199,(R Z6909 u104 104),Z2199,Z2199⟩,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨Z328,(R Z4923 u76 76),Z328,Z328⟩,⟨(R u91 Z1403 91),(R (R Z5867 u60 60) u124 124),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u45 Z2338 45),(R (R Z7409 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3642⟩,⟨⟨Z575,Z5087,Z575,Z575⟩,⟨(R u93 Z1583 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2549 113),Z7500,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z4011 u8 8)⟩,⟨⟨(R Z960 u27 27),(R Z5278 u102 102),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1864,(R Z6616 u104 104),Z1864,Z1864⟩,⟨(R u56 (R u24 Z2849 24) 56),Z7843,(R u56 (R u24 Z2849 24) 56),(R u56 (R u24 Z2849 24) 56)⟩,(R (R Z4304 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4771 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1199 u88 88),(R (R Z5578 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2243,(R Z7145 u104 104),Z2243,Z2243⟩,Z3352⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4955 u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u91 Z1444 91),Z6016,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7439 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3733⟩,⟨⟨(R Z694 u16 16),(R (R Z5145 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6382,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),Z7690,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R Z4087 u76 76) u102 102)⟩,⟨⟨(R u24 Z1000 24),Z5341,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1943,Z6676,Z1943,Z1943⟩,(R Z2970 u60 60),Z4402⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4442,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1005,(R (R Z5349 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1949,(R (R Z6764 u16 16) u80 80),Z1949,Z1949⟩,Z2999⟩,⟨⟨Z173,(R Z4784 u8 8),Z173,Z173⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z5605 u60 60) u124 124),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2251,(R (R (R Z7194 u16 16) u80 80) u104 104),Z2251,Z2251⟩,Z3385⟩,⟨⟨(R u1 Z408 1),(R Z4965 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1473 29),Z6046,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2424 109),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3741⟩,⟨⟨(R Z719 u80 80),(R (R (R Z5162 u60 60) u102 102) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6420 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),(R Z7706 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R (R Z4112 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1037 u88 88),(R (R Z5405 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z2115 109),Z6801,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u62 Z3169 62)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4835 u8 8) u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1322,(R Z5719 u102 102),Z1322,Z1322⟩,⟨(R u45 Z2302 45),Z7280,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3467⟩,⟨⟨Z491,(R (R Z5023 u76 76) u102 102),Z491,Z491⟩,⟨Z1500,Z6196,Z1500,Z1500⟩,⟨(R u49 Z2492 49),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3850⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5208,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1787 u39 39),(R Z6540 u104 104),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2714 113),(R Z7746 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4179 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4664 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1127,(R (R Z5461 u60 60) u124 124),Z1127,Z1127⟩,⟨Z2178,(R Z6851 u99 99),Z2178,Z2178⟩,(R u62 Z3267 62)⟩,⟨⟨Z290,(R Z4904 u76 76),Z290,Z290⟩,⟨Z1358,(R Z5796 u102 102),Z1358,Z1358⟩,⟨(R u109 Z2326 109),(R Z7375 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3613⟩,⟨⟨(R u91 Z554 91),Z5062,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1534 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2521 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3880⟩,⟨⟨Z924,(R Z5238 u102 102),Z924,Z924⟩,⟨Z1831,(R Z6582 u99 99),Z1831,Z1831⟩,⟨(R u103 Z2827 103),(R Z7803 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z4252⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4736 u8 8) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1154 24),Z5535,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2212,(R (R Z6941 u16 16) u80 80),Z2212,Z2212⟩,Z3317⟩,⟨⟨(R u103 Z333 103),(R (R (R Z4934 u60 60) u76 76) u124 124),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u91 Z1410 91),Z5980,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2382,(R (R Z7416 u16 16) u80 80),Z2382,Z2382⟩,Z3651⟩,⟨⟨(R Z588 u16 16),Z5102,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1594 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2554 113),(R Z7580 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R (R (R Z4039 u8 8) u60 60) u124 124)⟩,⟨⟨Z985,Z5302,Z985,Z985⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z6628 u104 104),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,(R u56 (R u24 Z2856 24) 56),Z4331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4460 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1009,(R (R Z5370 u60 60) u124 124),Z1009,Z1009⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R Z6779 u16 16) u80 80),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,(R (R Z3023 u27 27) u60 60)⟩,⟨⟨Z183,(R Z4798 u8 8),Z183,Z183⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5618 u102 102),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2260,(R (R Z7200 u16 16) u80 80),Z2260,Z2260⟩,Z3427⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4976 u60 60) u76 76) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1486 93),(R Z6070 u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2458 u16 16),(R (R Z7449 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3760⟩,⟨⟨(R Z745 u16 16),Z5182,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1723,Z6430,Z1723,Z1723⟩,⟨(R u113 Z2616 113),(R Z7711 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4134⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4587,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),(R (R Z5416 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2136,Z6813,Z2136,Z2136⟩,(R Z3232 u61 61)⟩,⟨⟨Z247,(R (R (R Z4856 u8 8) u60 60) u124 124),Z247,Z247⟩,⟨Z1330,(R (R Z5735 u60 60) u124 124),Z1330,Z1330⟩,⟨(R u109 Z2314 109),(R (R (R Z7298 u16 16) u80 80) u99 99),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3495⟩,⟨⟨Z504,(R Z5036 u76 76),Z504,Z504⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6210,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2508 113),(R (R (R Z7467 u16 16) u80 80) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3856⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5216,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1819,Z6550,Z1819,Z1819⟩,⟨Z2731,(R (R Z7770 u99 99) u104 104),Z2731,Z2731⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4684 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1139,(R Z5475 u102 102),Z1139,Z1139⟩,⟨Z2185,(R Z6858 u104 104),Z2185,Z2185⟩,Z3274⟩,⟨⟨(R Z297 u102 102),(R Z4910 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u91 Z1390 91),(R (R (R Z5815 u60 60) u102 102) u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u45 Z2331 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3619⟩,⟨⟨(R u91 Z558 91),Z5072,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u29 Z1557 29),(R (R (R Z6313 u16 16) u80 80) u99 99),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2526 49),(R (R Z7485 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3886⟩,⟨⟨Z931,(R Z5259 u102 102),Z931,Z931⟩,⟨Z1835,(R Z6600 u99 99),Z1835,Z1835⟩,⟨Z2831,(R Z7809 u104 104),Z2831,Z2831⟩,Z4263⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z4748 u8 8) u60 60) u76 76) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1190,(R (R Z5548 u60 60) u124 124),Z1190,Z1190⟩,⟨(R Z2236 u99 99),Z6987,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3321⟩,⟨⟨(R u103 Z341 103),(R Z4941 u76 76),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1424,(R Z5998 u104 104),Z1424,Z1424⟩,⟨(R u45 Z2394 45),(R (R Z7421 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3710⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5114,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u24 Z1624 24),Z6350,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2558 113),(R Z7605 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z4054 u76 76)⟩,⟨⟨Z992,Z5317,Z992,Z992⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6649,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u49 Z2895 49),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4531,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z5376,Z1023,Z1023⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R (R Z6784 u16 16) u80 80) u99 99),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,Z3042⟩,⟨⟨Z190,(R Z4803 u8 8),Z190,Z190⟩,⟨(R u93 Z1286 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2273,Z7222,Z2273,Z2273⟩,Z3451⟩,⟨⟨Z459,(R Z4990 u76 76),Z459,Z459⟩,⟨(R u93 Z1490 93),Z6084,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2467,(R (R (R Z7454 u16 16) u80 80) u99 99),Z2467,Z2467⟩,Z3767⟩,⟨⟨(R Z771 u80 80),Z5194,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1737,Z6448,Z1737,Z1737⟩,⟨Z2670,(R Z7734 u99 99),Z2670,Z2670⟩,Z4152⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4604 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),(R Z5434 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2156,(R Z6840 u104 104),Z2156,Z2156⟩,Z3242⟩,⟨⟨Z267,(R (R (R (R Z4873 u8 8) u60 60) u102 102) u124 124),Z267,Z267⟩,⟨Z1348,(R (R Z5744 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u109 Z2318 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3505⟩,⟨⟨(R Z509 u76 76),(R (R (R Z5044 u60 60) u76 76) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1508 29),(R Z6258 u99 99),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2512 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3868⟩,⟨⟨Z904,Z5224,Z904,Z904⟩,⟨Z1823,Z6564,Z1823,Z1823⟩,⟨(R u62 Z2754 62),(R (R Z7774 u99 99) u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z4212⟩⟩,⟨⟨⟨Z88,(R (R Z4700 u60 60) u124 124),Z88,Z88⟩,⟨(R Z1143 u88 88),(R (R Z5496 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2189,(R Z6862 u104 104),Z2189,Z2189⟩,(R u56 Z3284 56)⟩,⟨⟨Z314,(R Z4920 u76 76),Z314,Z314⟩,⟨(R u91 Z1395 91),(R (R Z5851 u60 60) u124 124),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7405 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3635⟩,⟨⟨Z569,Z5082,Z569,Z569⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u49 Z2530 49),Z7495,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3980 u8 8)⟩,⟨⟨Z936,(R (R Z5265 u60 60) u124 124),Z936,Z936⟩,⟨Z1858,(R Z6608 u104 104),Z1858,Z1858⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7831,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4758 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1196 u88 88),(R Z5558 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2240 u99 99),Z7017,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3337⟩,⟨⟨Z380,(R (R (R Z4949 u60 60) u76 76) u124 124),Z380,Z380⟩,⟨(R (R Z1437 u27 27) u60 60),Z6008,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3718⟩,⟨⟨Z671,(R Z5139 u102 102),Z671,Z671⟩,⟨(R Z1654 u88 88),(R Z6368 u99 99),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2579 49),Z7622,(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4065 u76 76)⟩,⟨⟨Z997,Z5334,Z997,Z997⟩,⟨Z1936,Z6658,Z1936,Z1936⟩,Z2942,Z4383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4551,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1030,(R Z5384 u102 102),Z1030,Z1030⟩,⟨(R u56 Z2044 56),(R (R Z6788 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R Z3046 u124 124)⟩,⟨⟨Z194,(R Z4815 u8 8),Z194,Z194⟩,⟨Z1307,Z5646,Z1307,Z1307⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z7266 u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3458⟩,⟨⟨Z472,(R (R (R Z5009 u60 60) u76 76) u124 124),Z472,Z472⟩,⟨(R u93 Z1495 93),(R Z6134 u99 99),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R Z7459 u16 16) u80 80) u99 99),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3823⟩,⟨⟨Z776,Z5202,Z776,Z776⟩,⟨(R Z1761 u102 102),Z6510,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7742 u104 104),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,Z4164⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4619 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1108 24),(R (R Z5440 u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2166,Z6845,Z2166,Z2166⟩,Z3261⟩,⟨⟨Z281,(R (R (R Z4891 u8 8) u60 60) u124 124),Z281,Z281⟩,⟨Z1354,(R (R Z5771 u60 60) u124 124),Z1354,Z1354⟩,⟨(R u109 Z2322 109),(R (R Z7362 u99 99) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3566⟩,⟨⟨Z519,(R (R (R Z5055 u60 60) u76 76) u124 124),Z519,Z519⟩,⟨(R u93 Z1528 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2516 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3876⟩,⟨⟨Z920,Z5230,Z920,Z920⟩,⟨Z1827,(R Z6574 u99 99),Z1827,Z1827⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z7798 u104 104),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩,(R (R Z4242 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4728 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,Z5516,Z1148,Z1148⟩,⟨Z2204,(R (R Z6932 u16 16) u80 80),Z2204,Z2204⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z329,(R Z4926 u76 76),Z329,Z329⟩,⟨(R u91 Z1406 91),Z5954,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7410 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3644⟩,⟨⟨Z579,Z5088,Z579,Z579⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z6328 u16 16) u80 80),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2550 113),Z7516,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R (R Z4015 u8 8) u102 102)⟩,⟨⟨(R u91 Z967 91),(R Z5279 u102 102),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z6618 u104 104),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,(R u56 (R u24 Z2850 24) 56),Z4314⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4775 u8 8) u102 102),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1200,(R (R Z5585 u60 60) u124 124),Z1200,Z1200⟩,⟨Z2244,(R (R Z7173 u16 16) u80 80),Z2244,Z2244⟩,Z3357⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4957 u76 76) u102 102),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1450,Z6024,Z1450,Z1450⟩,⟨(R u109 Z2420 109),(R (R Z7440 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3735⟩,⟨⟨(R Z695 u16 16),Z5147,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6412,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),Z7692,(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z4094 u76 76)⟩,⟨⟨(R u24 Z1001 24),Z5342,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1945,Z6680,Z1945,Z1945⟩,(R (R Z2993 u124 124) u126 126),(R (R Z4410 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4443,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z1006 24),Z5351,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1950,Z6766,Z1950,Z1950⟩,Z3011⟩,⟨⟨Z174,(R Z4789 u8 8),Z174,Z174⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5608 u102 102),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2253,(R (R Z7195 u16 16) u80 80),Z2253,Z2253⟩,Z3417⟩,⟨⟨(R u1 Z420 1),(R Z4968 u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6050,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2435,(R (R Z7446 u16 16) u80 80),Z2435,Z2435⟩,Z3756⟩,⟨⟨(R Z720 u80 80),Z5173,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6424,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2605 113),(R Z7707 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4123⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4577 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1038 u88 88),Z5407,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z2116 109),Z6803,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨(R u65 Z232 65),(R Z4837 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1323,(R Z5720 u102 102),Z1323,Z1323⟩,⟨(R u45 Z2306 45),Z7284,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3488⟩,⟨⟨Z492,(R (R Z5024 u76 76) u102 102),Z492,Z492⟩,⟨(R u29 Z1501 29),(R Z6198 u99 99),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2505 49),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3852⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5209,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1788 u39 39),Z6544,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2719 113),Z7748,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z4180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4671,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,(R Z5464 u102 102),Z1128,Z1128⟩,⟨Z2182,(R Z6853 u99 99),Z2182,Z2182⟩,(R u62 Z3268 62)⟩,⟨⟨Z294,(R Z4905 u76 76),Z294,Z294⟩,⟨Z1359,(R (R (R Z5799 u60 60) u102 102) u124 124),Z1359,Z1359⟩,⟨(R u109 Z2328 109),Z7380,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3614⟩,⟨⟨(R u91 Z555 91),Z5067,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1553,(R (R Z6308 u16 16) u80 80),Z1553,Z1553⟩,⟨Z2522,(R (R Z7481 u16 16) u80 80),Z2522,Z2522⟩,Z3881⟩,⟨⟨Z926,Z5242,Z926,Z926⟩,⟨Z1832,(R Z6586 u99 99),Z1832,Z1832⟩,⟨Z2828,(R Z7804 u104 104),Z2828,Z2828⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4737 u8 8) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1155 24),Z5536,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2219,(R (R Z6944 u16 16) u80 80),Z2219,Z2219⟩,Z3318⟩,⟨⟨Z334,(R Z4936 u76 76),Z334,Z334⟩,⟨(R u91 Z1411 91),Z5990,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u45 Z2383 45),(R (R Z7417 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3675⟩,⟨⟨(R Z591 u16 16),Z5104,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1595 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2555 113),Z7582,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R (R (R Z4040 u8 8) u60 60) u124 124)⟩,⟨⟨Z989,(R (R Z5304 u60 60) u124 124),Z989,Z989⟩,⟨(R Z1870 u104 104),Z6630,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u56 (R u24 Z2858 24) 56),(R Z4334 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4466,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1017,Z5372,Z1017,Z1017⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R Z6780 u16 16) u80 80),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,(R Z3025 u27 27)⟩,⟨⟨Z186,(R Z4799 u8 8),Z186,Z186⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5620 u102 102),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R Z2266 u60 60),(R (R Z7201 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3430⟩,⟨⟨(R u65 Z446 65),(R Z4978 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1487 93),Z6078,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2459 u16 16),(R (R Z7451 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3762⟩,⟨⟨(R Z746 u16 16),(R (R Z5184 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1734,Z6432,Z1734,Z1734⟩,⟨Z2628,Z7726,Z2628,Z2628⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4595 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),(R Z5422 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2150,Z6815,Z2150,Z2150⟩,(R Z3234 u61 61)⟩,⟨⟨Z255,(R Z4858 u8 8),Z255,Z255⟩,⟨Z1335,Z5738,Z1335,Z1335⟩,⟨(R u109 Z2315 109),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3496⟩,⟨⟨(R Z506 u76 76),(R Z5037 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1505 29),Z6216,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3857⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5219 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1820,Z6552,Z1820,Z1820⟩,⟨Z2734,(R (R Z7771 u99 99) u104 104),Z2734,Z2734⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4692,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,(R Z5476 u102 102),Z1140,Z1140⟩,⟨Z2186,(R Z6859 u104 104),Z2186,Z2186⟩,(R u62 (R u56 Z3278 56) 62)⟩,⟨⟨(R Z298 u102 102),(R (R Z4912 u76 76) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1391 91),(R (R Z5840 u60 60) u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z7402 u16 16) u80 80) u99 99),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3620⟩,⟨⟨(R Z560 u76 76),Z5075,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1567 29),(R (R (R Z6314 u16 16) u80 80) u99 99),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2527 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R (R Z3963 u60 60) u124 124)⟩,⟨⟨Z932,Z5261,Z932,Z932⟩,⟨Z1836,(R Z6602 u104 104),Z1836,Z1836⟩,⟨(R u103 Z2832 103),(R Z7811 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z4276⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4750 u8 8) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1192,(R Z5553 u102 102),Z1192,Z1192⟩,⟨(R Z2237 u99 99),Z6994,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3323⟩,⟨⟨(R u103 Z345 103),(R (R Z4943 u76 76) u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1425,(R Z6000 u104 104),Z1425,Z1425⟩,⟨(R u45 Z2395 45),(R (R Z7422 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3712⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5118 u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1629 u16 16),Z6352,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2575,(R Z7606 u104 104),Z2575,Z2575⟩,(R Z4060 u76 76)⟩,⟨⟨(R u24 Z994 24),(R Z5318 u102 102),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u109 Z1917 109),Z6652,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u49 Z2902 49),(R (R Z4358 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4542 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1024,Z5377,Z1024,Z1024⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,(R u91 Z3043 91)⟩,⟨⟨(R Z191 u76 76),(R (R Z4804 u8 8) u102 102),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1287 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2279,Z7243,Z2279,Z2279⟩,Z3452⟩,⟨⟨Z460,(R (R Z5003 u76 76) u102 102),Z460,Z460⟩,⟨(R u93 Z1492 93),Z6086,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2473,(R (R (R Z7455 u16 16) u80 80) u99 99),Z2473,Z2473⟩,Z3771⟩,⟨⟨(R Z772 u80 80),Z5195,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1753,(R Z6498 u99 99),Z1753,Z1753⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7736 u99 99),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,(R Z4155 u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4610 u60 60) u102 102) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1091,Z5436,Z1091,Z1091⟩,⟨Z2158,Z6841,Z2158,Z2158⟩,Z3246⟩,⟨⟨(R Z270 u8 8),(R Z4884 u8 8),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1349,Z5746,Z1349,Z1349⟩,⟨(R u109 Z2319 109),(R (R Z7306 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3506⟩,⟨⟨Z510,(R Z5046 u76 76),Z510,Z510⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6262 u104 104),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2513 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3873⟩,⟨⟨Z905,(R Z5226 u102 102),Z905,Z905⟩,⟨Z1824,Z6568,Z1824,Z1824⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z7775 u99 99) u104 104),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩,Z4215⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4708,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1144 u88 88),(R (R Z5500 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2197,Z6863,Z2197,Z2197⟩,Z3300⟩,⟨⟨Z317,(R Z4921 u76 76),Z317,Z317⟩,⟨(R u91 Z1396 91),(R (R Z5854 u60 60) u124 124),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u45 Z2336 45),(R (R Z7406 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3639⟩,⟨⟨Z573,Z5083,Z573,Z573⟩,⟨(R u93 Z1581 93),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2531 49),Z7496,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3990 u8 8)⟩,⟨⟨(R Z958 u27 27),Z5267,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1859,(R Z6610 u104 104),Z1859,Z1859⟩,⟨(R u56 Z2846 56),Z7833,(R u56 Z2846 56),(R u56 Z2846 56)⟩,Z4293⟩⟩,⟨⟨⟨Z141,(R (R (R Z4765 u8 8) u60 60) u124 124),Z141,Z141⟩,⟨(R Z1197 u88 88),Z5571,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2241 u99 99),Z7021,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3339⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4951 u76 76),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1440 91),Z6010,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2411 109),(R (R Z7437 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3724⟩,⟨⟨(R Z692 u16 16),Z5142,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1655 u80 80),Z6378,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2586 49),(R Z7688 u99 99),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R Z4066 u76 76)⟩,⟨⟨Z998,Z5335,Z998,Z998⟩,⟨Z1937,Z6662,Z1937,Z1937⟩,Z2946,(R Z4387 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4552,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,(R (R (R Z5387 u60 60) u102 102) u124 124),Z1031,Z1031⟩,⟨(R u56 Z2047 56),(R (R Z6789 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4823 u8 8) u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1311,(R (R Z5651 u60 60) u124 124),Z1311,Z1311⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z7269 u104 104),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3460⟩,⟨⟨Z475,(R Z5011 u76 76),Z475,Z475⟩,⟨(R u93 Z1496 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (R Z7460 u16 16) u80 80) u99 99),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3830⟩,⟨⟨Z830,Z5203,Z830,Z830⟩,⟨Z1762,(R Z6534 u99 99),Z1762,Z1762⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7743 u104 104),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,Z4167⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4620 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1111 24),(R Z5455 u102 102),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2175,(R (R Z6848 u99 99) u104 104),Z2175,Z2175⟩,Z3263⟩,⟨⟨Z284,(R (R (R Z4895 u8 8) u60 60) u124 124),Z284,Z284⟩,⟨Z1355,Z5778,Z1355,Z1355⟩,⟨(R u109 Z2323 109),(R Z7370 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3585⟩,⟨⟨(R Z536 u27 27),Z5057,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1529 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2517 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3877⟩,⟨⟨Z921,(R (R Z5232 u60 60) u124 124),Z921,Z921⟩,⟨Z1828,(R Z6576 u99 99),Z1828,Z1828⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z7800 u104 104),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩,(R (R Z4243 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4733 u8 8) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1149 24),(R (R Z5518 u60 60) u124 124),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2207,(R (R Z6936 u16 16) u80 80),Z2207,Z2207⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R u103 Z330 103),(R (R Z4928 u76 76) u102 102),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u91 Z1407 91),Z5956,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2356 109),(R (R Z7413 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3645⟩,⟨⟨Z580,Z5089,Z580,Z580⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z6330 u16 16) u80 80),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u113 Z2551 113),Z7551,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R (R Z4016 u8 8) u102 102)⟩,⟨⟨(R u91 Z970 91),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z6620 u104 104),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,(R u56 Z2852 56),Z4318⟩⟩,⟨⟨⟨Z165,(R Z4779 u8 8),Z165,Z165⟩,⟨(R u24 Z1203 24),(R Z5599 u102 102),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2246,(R Z7180 u104 104),Z2246,Z2246⟩,Z3359⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4960 u76 76),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1465 u76 76) u124 124),Z6036,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2421 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3737⟩,⟨⟨Z696,(R Z5148 u102 102),Z696,Z696⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6414 u99 99),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2590 49),(R (R Z7697 u99 99) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z4095 u76 76)⟩,⟨⟨(R u24 Z1002 24),Z5345,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1946,(R Z6723 u104 104),Z1946,Z1946⟩,(R (R Z2994 u124 124) u126 126),(R (R Z4411 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4446,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1007 24),Z5367,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u103 Z2019 103),(R Z6770 u99 99),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z3016⟩,⟨⟨Z179,(R (R Z4790 u8 8) u102 102),Z179,Z179⟩,⟨(R u24 Z1212 24),Z5611,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2255,(R (R Z7197 u16 16) u80 80),Z2255,Z2255⟩,Z3422⟩,⟨⟨(R u65 Z434 65),(R (R Z4970 u76 76) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1484 93),Z6052,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2456,(R (R Z7447 u16 16) u80 80),Z2456,Z2456⟩,Z3758⟩,⟨⟨(R Z721 u80 80),(R (R Z5175 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6426,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2612 113),(R Z7708 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4579 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1040 u88 88),(R (R Z5409 u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6809 u99 99),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨(R u65 Z233 65),(R (R Z4850 u8 8) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1327,(R (R (R Z5722 u60 60) u102 102) u124 124),Z1327,Z1327⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7296 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3489⟩,⟨⟨Z502,(R (R (R (R Z5026 u60 60) u76 76) u102 102) u124 124),Z502,Z502⟩,⟨(R u29 Z1502 29),(R Z6202 u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5211,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1789,Z6546,Z1789,Z1789⟩,⟨(R u113 Z2720 113),Z7749,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4682 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1131,Z5467,Z1131,Z1131⟩,⟨Z2183,(R Z6856 u104 104),Z2183,Z2183⟩,(R u56 Z3272 56)⟩,⟨⟨(R Z295 u102 102),(R Z4906 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u91 Z1388 91),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2329,Z7388,Z2329,Z2329⟩,Z3615⟩,⟨⟨Z556,Z5068,Z556,Z556⟩,⟨(R u29 Z1555 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),(R (R Z7482 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3882⟩,⟨⟨Z927,(R (R Z5244 u60 60) u124 124),Z927,Z927⟩,⟨Z1833,(R Z6590 u99 99),Z1833,Z1833⟩,⟨(R u103 Z2829 103),(R Z7805 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z4256⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4740 u8 8) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1158 24),Z5537,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2222,Z6982,Z2222,Z2222⟩,Z3319⟩,⟨⟨(R u103 Z335 103),(R Z4937 u76 76),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u91 Z1412 91),Z5992,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u45 Z2385 45),(R (R Z7418 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3677⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5109,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1606,(R (R Z6346 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u113 Z2556 113),Z7587,(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z4050 u76 76)⟩,⟨⟨(R u24 Z990 24),Z5306,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u45 Z1880 45),Z6636,(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u56 (R u24 Z2859 24) 56),(R Z4335 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4467,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,(R Z5373 u102 102),Z1018,Z1018⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R Z6782 u16 16) u80 80),(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,Z3037⟩,⟨⟨(R Z188 u76 76),(R Z4800 u8 8),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1278 u27 27),(R (R (R Z5622 u60 60) u102 102) u124 124),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2269,Z7210,Z2269,Z2269⟩,Z3433⟩,⟨⟨(R u65 Z447 65),(R Z4986 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1488 93),Z6080,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2460 u16 16),(R (R Z7452 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩,Z3763⟩,⟨⟨(R Z747 u16 16),(R (R Z5191 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1735,Z6434,Z1735,Z1735⟩,⟨(R u56 Z2647 56),Z7729,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z4147⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4596 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),Z5425,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2151,Z6817,Z2151,Z2151⟩,(R Z3235 u61 61)⟩,⟨⟨Z256,(R (R Z4859 u8 8) u102 102),Z256,Z256⟩,⟨Z1344,(R (R Z5740 u60 60) u124 124),Z1344,Z1344⟩,⟨(R u109 Z2316 109),(R (R Z7300 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3498⟩,⟨⟨(R Z507 u76 76),(R (R (R Z5039 u60 60) u76 76) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1506 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2510 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3861⟩,⟨⟨Z883,Z5221,Z883,Z883⟩,⟨Z1821,Z6558,Z1821,Z1821⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z7772 u99 99) u104 104),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4698 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1141,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1141,Z1141⟩,⟨Z2187,(R Z6860 u104 104),Z2187,Z2187⟩,(R u62 (R u56 Z3279 56) 62)⟩,⟨⟨(R Z299 u102 102),(R Z4916 u76 76),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u91 Z1392 91),Z5842,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u45 Z2333 45),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3632⟩,⟨⟨Z567,Z5077,Z567,Z567⟩,⟨(R u29 Z1568 29),(R (R (R Z6316 u16 16) u80 80) u99 99),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2528 49),(R (R Z7487 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R Z3974 u8 8) u76 76)⟩,⟨⟨Z933,Z5262,Z933,Z933⟩,⟨Z1837,(R Z6604 u104 104),Z1837,Z1837⟩,⟨(R u103 Z2833 103),(R Z7812 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R Z4280 u102 102)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4752 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1193,(R Z5554 u102 102),Z1193,Z1193⟩,⟨Z2238,(R Z7009 u104 104),Z2238,Z2238⟩,Z3328⟩,⟨⟨(R u103 Z346 103),(R Z4946 u76 76),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1427,Z6004,Z1427,Z1427⟩,⟨(R u45 Z2398 45),(R (R Z7434 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3715⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5122,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1645,Z6362,Z1645,Z1645⟩,⟨(R u49 Z2577 49),(R Z7610 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R Z4061 u76 76)⟩,⟨⟨(R u24 Z995 24),Z5320,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1925,Z6654,Z1925,Z1925⟩,(R u113 Z2921 113),Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4543 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,(R (R Z5379 u60 60) u124 124),Z1025,Z1025⟩,⟨Z2041,(R (R Z6786 u16 16) u80 80),Z2041,Z2041⟩,(R u91 Z3044 91)⟩,⟨⟨(R Z192 u76 76),(R (R (R Z4810 u8 8) u60 60) u124 124),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5642,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7249 u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3454⟩,⟨⟨Z466,(R Z5006 u76 76),Z466,Z466⟩,⟨(R u93 Z1493 93),Z6088,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R Z7456 u16 16) u80 80) u99 99),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3793⟩,⟨⟨(R Z773 u80 80),Z5197,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1759 u102 102),(R Z6502 u104 104),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7738 u99 99),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4611 u60 60) u102 102) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,Z5437,Z1095,Z1095⟩,⟨Z2159,Z6842,Z2159,Z2159⟩,Z3258⟩,⟨⟨Z275,(R (R (R Z4886 u8 8) u60 60) u124 124),Z275,Z275⟩,⟨Z1352,(R (R Z5751 u60 60) u124 124),Z1352,Z1352⟩,⟨(R u109 Z2320 109),(R Z7323 u99 99),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3531⟩,⟨⟨(R Z511 u76 76),(R (R (R Z5048 u60 60) u76 76) u124 124),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6270,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2514 113),(R (R Z7473 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3874⟩,⟨⟨Z906,Z5228,Z906,Z906⟩,⟨Z1825,(R (R Z6570 u99 99) u104 104),Z1825,Z1825⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7776 u99 99),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,Z4227⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4726 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1145 u88 88),(R (R Z5507 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2198,Z6873,Z2198,Z2198⟩,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4922 u76 76),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u91 Z1400 91),(R (R Z5861 u60 60) u124 124),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7407 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3641⟩,⟨⟨Z574,(R (R Z5085 u60 60) u124 124),Z574,Z574⟩,⟨(R u93 Z1582 93),(R (R Z6322 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2532 49),Z7498,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3994 u8 8)⟩,⟨⟨Z959,(R (R Z5274 u60 60) u124 124),Z959,Z959⟩,⟨Z1860,(R Z6612 u104 104),Z1860,Z1860⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7836,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,(R (R Z4302 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4767 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1198 u88 88),Z5576,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2242,(R (R Z7080 u16 16) u80 80),Z2242,Z2242⟩,Z3351⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4952 u76 76),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u91 Z1441 91),Z6012,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2412 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3725⟩,⟨⟨(R Z693 u16 16),Z5143,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6380,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),(R Z7689 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z4070 u76 76)⟩,⟨⟨Z999,Z5339,Z999,Z999⟩,⟨Z1940,Z6664,Z1940,Z1940⟩,(R u62 Z2965 62),(R Z4388 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4553 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1035,(R (R Z5400 u60 60) u124 124),Z1035,Z1035⟩,⟨(R u45 Z2084 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z221 65),(R Z4825 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1315,(R (R Z5714 u60 60) u124 124),Z1315,Z1315⟩,⟨(R u45 Z2297 45),(R Z7270 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3462⟩,⟨⟨Z478,(R Z5014 u76 76),Z478,Z478⟩,⟨(R u93 Z1497 93),Z6178,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R (R Z7461 u16 16) u80 80) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3843⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5205 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1763 u102 102),(R Z6536 u99 99),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2682 49),(R Z7744 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4662 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,Z5458,Z1114,Z1114⟩,⟨Z2176,(R Z6849 u99 99),Z2176,Z2176⟩,Z3264⟩,⟨⟨Z285,(R Z4897 u8 8),Z285,Z285⟩,⟨Z1356,(R (R Z5780 u60 60) u124 124),Z1356,Z1356⟩,⟨(R u109 Z2324 109),(R Z7371 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3589⟩,⟨⟨(R u91 Z550 91),Z5058,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1531 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2518 113),(R (R Z7478 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3878⟩,⟨⟨Z922,Z5234,Z922,Z922⟩,⟨Z1829,(R Z6578 u99 99),Z1829,Z1829⟩,⟨Z2787,(R Z7801 u104 104),Z2787,Z2787⟩,(R (R Z4244 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4734 u8 8) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1151 24),Z5520,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2209,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2209,Z2209⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨Z331,(R Z4931 u76 76),Z331,Z331⟩,⟨(R u91 Z1408 91),(R (R Z5970 u16 16) u80 80),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2359 109),(R (R (R Z7414 u16 16) u80 80) u99 99),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3647⟩,⟨⟨Z581,(R Z5093 u102 102),Z581,Z581⟩,⟨(R u93 (R u91 Z1592 91) 93),(R (R Z6332 u16 16) u80 80),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u113 Z2552 113),Z7552,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z4032 u8 8)⟩,⟨⟨(R u91 Z979 91),(R (R Z5295 u60 60) u124 124),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z6622 u104 104),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,(R u56 (R u24 Z2853 24) 56),Z4326⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (R Z4781 u8 8) u60 60) u124 124),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5602,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2247,(R (R Z7188 u16 16) u80 80),Z2247,Z2247⟩,Z3372⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4961 u76 76),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1468 29),Z6040,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7443 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3738⟩,⟨⟨Z714,(R (R Z5154 u60 60) u124 124),Z714,Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6416 u99 99),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2591 49),(R Z7698 u99 99),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R (R Z4110 u60 60) u76 76) u124 124)⟩,⟨⟨Z1003,Z5346,Z1003,Z1003⟩,⟨Z1947,(R (R Z6749 u16 16) u80 80),Z1947,Z1947⟩,(R (R Z2995 u124 124) u126 126),(R (R Z4412 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22784 ok22784)
