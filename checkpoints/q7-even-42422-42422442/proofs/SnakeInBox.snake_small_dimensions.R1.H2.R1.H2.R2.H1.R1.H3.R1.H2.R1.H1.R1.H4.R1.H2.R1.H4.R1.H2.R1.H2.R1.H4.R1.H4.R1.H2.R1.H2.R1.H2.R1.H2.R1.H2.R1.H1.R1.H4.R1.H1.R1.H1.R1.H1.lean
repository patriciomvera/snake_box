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
private def s31851 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 57349) (lf 57349)) (node (lf 999903581552459918) (lf 918839888039215168) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516151) (lf 783713204097630238) (lf 516151) (lf 516151)) (node (lf 6510338079) (lf 130852286480472) (lf 6510338079) (lf 6510338079))) (node (node (lf 13356032135) (lf 3260743) (lf 13356032135) (lf 13356032135)) (node (lf 11068316684945203691532) (lf 783705507516235792) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933703852103) (lf 900814490990870572) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274567) (lf 129751768203276) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956875) (lf 3187075) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864357) (lf 6715425574329711493144) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027415751) (lf 1008918474234003532) (lf 14027415751) (lf 14027415751)) (node (lf 1067481769849749676) (lf 12348751928) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47830836371463) (lf 13690830915) (lf 47830836371463) (lf 47830836371463)) (node (lf 3825655833) (lf 100067235512366) (lf 3825655833) (lf 3825655833)) (node (lf 48934106488855) (lf 15838961772) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852597337) (lf 8560118003799113007142) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1204363) (lf 3309861) (lf 1204363) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 6641512492847125954576) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223028280) (lf 963857189192777758) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401323098192) (lf 140753998405750) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 84122371432583) (lf 3359063) (lf 84122371432583) (lf 84122371432583)) (node (lf 8707709974640019669132) (lf 9298077826646756917264) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99135164195684672269221896) (lf 8265060175009817395246) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781959) (lf 135249460641806) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898509) (lf 10939924496) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702859460773) (lf 7527172385566955733016) (lf 134702859460773) (lf 134702859460773)) (node (lf 1712209) (lf 1130517864806744072) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 134153707094086) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985488019) (lf 107212987236382) (lf 100615985488019) (lf 100615985488019)) (node (lf 864792845495992472) (lf 109963377180726) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1108003719927611542) (lf 1130534359360454692) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1711436585126035516) (lf 9076897063737167347768) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 78582687194285503361908741) (lf 3359023) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 819750800901554310) (lf 112159850332176) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728707) (lf 100063074762792) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 135249057988616) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3490145) (lf 11476770955) (lf 11476770955)) (node (lf 16040452263) (lf 10201464856) (lf 16040452263) (lf 16040452263)) (node (lf 1044949476249747592) (lf 8265105214304626065460) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 128108541542600) (lf 108861718052886) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 936828446616682632) (lf 878301993096364056) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407855654) (lf 95668115193886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027432081) (lf 137998105247756) (lf 14027432081) (lf 14027432081)) (node (lf 68727329415221) (lf 130857453863016) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 31337759301641) (lf 109962102112296) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548459) (lf 138551887888456) (lf 1548459) (lf 1548459)) (node (lf 761883) (lf 1130512370469748792) (lf 761883) (lf 761883)) (node (lf 141304157438144) (lf 8707908152260916215888) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 4764803079) (lf 4764803079)) (node (lf 10920940896786378440712) (lf 918813493921382416) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12027736542807803314182) (lf 7895990184446622285868) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693605) (lf 8560172030501967134728) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552868493) (lf 3309933) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 918817891967893528) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947140) (lf 7896107289032050409536) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722662957) (lf 129753378816036) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 99516071190675) (lf 11677491246) (lf 99516071190675) (lf 99516071190675)) (node (lf 7010591510958326464662) (lf 13690830888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14161584277) (lf 738675561106538518) (lf 14161584277) (lf 14161584277)) (node (lf 7986667575) (lf 828752497295687716) (lf 7986667575) (lf 7986667575))) (node (node (lf 828746454143238280) (lf 1135014320024813612) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389140541) (lf 963857187447570462) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 138001863344196) (lf 2056395) (lf 2056395)) (lf 3383707)))) (node (node (node (node (lf 548871) (lf 3277079) (lf 548871) (lf 548871)) (node (lf 352291) (lf 1135017070347386952) (lf 352291) (lf 352291)) (node (lf 12953575607) (lf 7084369466302363254814) (lf 12953575607) (lf 12953575607)) (node (lf 15101321431) (lf 17181925464) (lf 15101321431) (lf 15101321431))) (node (node (lf 22541129293831) (lf 3244363) (lf 22541129293831) (lf 22541129293831)) (node (lf 11068532865973856010252) (lf 7084369458605781860368) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 48933166964745) (lf 963864885774172204) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927719) (lf 8707800028486463782924) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671497359) (lf 3416479) (lf 10671497359) (lf 10671497359)) (node (lf 93091568025198314593337380) (lf 8264952076524132401176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027382927) (lf 1135030259722092640) (lf 14027382927) (lf 14027382927)) (node (lf 7584211051) (lf 134152767569976) (lf 7584211051) (lf 7584211051))) (node (node (lf 84023517546408279848181778) (lf 14362001475) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 31339638497305) (lf 117659421818926) (lf 31339638497305) (lf 31339638497305)) (node (lf 103366625961301253300994070) (lf 16509747227) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1693418338862825560) (lf 8707908129171172032550) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 7526956208386795044880) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953559225) (lf 1134993975838375966) (lf 12953559225) (lf 12953559225)) (node (lf 123709958095056) (lf 78074452492296) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 110510650499205) (lf 3211609) (lf 110510650499205) (lf 110510650499205)) (node (lf 61027123585063) (lf 1134986279256981520) (lf 61027123585063) (lf 61027123585063)) (node (lf 110514274869385) (lf 1008901981559586862) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161895) (lf 101165002326036) (lf 7584161895) (lf 7584161895))) (node (node (lf 1225023080250851336) (lf 107212047712272) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9002857885867424759972) (lf 7896125281440327368728) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192781) (lf 1130531058946473992) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662171728) (lf 127557308317776) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 118208171532423) (lf 900806791725080606) (lf 118208171532423) (lf 118208171532423)) (node (lf 105565532897432) (lf 12214730806) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510288983) (lf 1130504672680280102) (lf 6510288983) (lf 6510288983)) (node (lf 9445872513900345000124) (lf 936856480538820676) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13221568645) (lf 3391797) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 138548129792016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 963880277192015912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 8560027915313891016712) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 6641539518842936737816) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679563) (lf 7379562420672666271798) (lf 1679563) (lf 1679563)) (node (lf 16040960235) (lf 135249997512726) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 963877532842246168) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 109961766567966) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085556937) (lf 16845488142) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664576181) (lf 130857722298476) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 48932092846101) (lf 123158389325864) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564843) (lf 138552156323916) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 1044936279022436408) (lf 1827037) (lf 1827037)) (node (lf 3187075) (lf 1099005860212703320) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617434119) (lf 3506497) (lf 2617434119) (lf 2617434119)) (node (lf 3020251147) (lf 1134986279256391696) (lf 3020251147) (lf 3020251147)) (node (lf 15503794375) (lf 7527082324569524437036) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 8707908112678497615880) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046280383705464964) (lf 3285391) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282405043) (lf 7084324427007554584600) (lf 12282405043) (lf 12282405043)) (node (lf 114912724082885) (lf 918839884616663104) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792429645) (lf 17181212708) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10268876933) (lf 13087703092) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651826838) (lf 16912449576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443285653) (lf 11007123492) (lf 16443285653) (lf 16443285653)) (node (lf 135805928259798) (lf 9076626836764408348708) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1302683) (lf 107214061568046) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 6420241643651337650206) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 108862053744710) (lf 6510321741) (lf 6510321741)) (lf 3326217)))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 1135019269370642508) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 864777997390446622) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 1108013062084804712) (lf 14967038111) (lf 14967038111))) (node (node (lf 40133852274697) (lf 3457357) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739125901) (lf 8265006115321614434320) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120437257) (lf 7084369475098456277038) (lf 44535120437257) (lf 44535120437257)) (node (lf 108203214782563847118569510) (lf 90169483231246) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 11745222795) (lf 3539325) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573477) (lf 7896026202248525037592) (lf 134702322573477) (lf 134702322573477)) (node (lf 14966907023) (lf 16845438984) (lf 14966907023) (lf 14966907023)) (node (lf 7584210991) (lf 114362363281476) (lf 7584210991) (lf 7584210991))) (node (node (lf 100615582834835) (lf 15033983072) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543145) (lf 105565196386356) (lf 4362543145) (lf 4362543145)) (node (lf 135804116164807) (lf 2097403) (lf 135804116164807) (lf 135804116164807)) (node (lf 1693417238545760312) (lf 1044936275599753272) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 2483101701) (lf 3375401) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 86871082516496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 94565516541992) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589652176) (lf 91268592222216) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 7379382255801213173892) (lf 3440987) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11142328842320922066958) (lf 95667712540696) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035269) (lf 8264961099116549947444) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584161865) (lf 129752305074196) (lf 7584161865) (lf 7584161865))) (node (node (lf 114908697059469) (lf 107212048302096) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002857885867424645268) (lf 8265105198911463276568) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750363153) (lf 1098963530357309448) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679219) (lf 17181573200) (lf 7852679219) (lf 7852679219))) (node (node (lf 7895918115861830975622) (lf 1008913529518686238) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499755) (lf 117660629778496) (lf 499755) (lf 499755)) (node (lf 6510288969) (lf 1130531060959739942) (lf 6510288969) (lf 6510288969)) (node (lf 210014640652350) (lf 1062957271447437380) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 11074183301) (lf 3424567) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174537) (lf 7084261372214724771856) (lf 31338833174537) (lf 31338833174537)) (node (lf 15369576645) (lf 1008918473160097832) (lf 15369576645) (lf 15369576645)) (node (lf 1990819) (lf 8560036922513145774088) (lf 1990819) (lf 1990819))) (node (node (lf 81000834017446539126980612) (lf 3342691) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745468561) (lf 7895918115857467949080) (lf 11745468561) (lf 11745468561)) (node (lf 1663115) (lf 7896107283534492270646) (lf 1663115) (lf 1663115)) (node (lf 15772246187) (lf 1153051257046138902) (lf 15772246187) (lf 15772246187))) (node (node (lf 7748434236364146507923) (lf 10603749406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 10604118046) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008921229187940496) (lf 10403086356) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16980549813) (lf 17181818990) (lf 16980549813) (lf 16980549813))) (node (node (lf 10330573028832560971784) (lf 819749701120606252) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1466523) (lf 15033303136) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 1130534360702631992) (lf 1810587) (lf 1810587)) (node (lf 3293443) (lf 1108019656671527000) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (node (lf 15772000427) (lf 7379472327789397770256) (lf 15772000427) (lf 15772000427)) (node (lf 14430036103) (lf 7527091331768779194412) (lf 14430036103) (lf 14430036103)) (node (lf 16443613413) (lf 78074720927756) (lf 16443613413) (lf 16443613413))) (node (node (lf 17043571204107) (lf 3482023) (lf 17043571204107) (lf 17043571204107)) (node (lf 16308953267) (lf 9297933715856727310360) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323533) (lf 9298167925027583557696) (lf 130306155323533) (lf 130306155323533)) (node (lf 110016382146554406048989228) (lf 11140792358) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1237015) (lf 12886237248) (lf 1237015) (lf 1237015)) (node (lf 31339772813353) (lf 105564659515436) (lf 31339772813353) (lf 31339772813353)) (node (lf 134154513055892) (lf 16845832248) (lf 134154513055892) (lf 134154513055892)) (node (lf 135805122822326) (lf 891802892078989348) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10551960965571011592206) (lf 918833290969448500) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980091061) (lf 7895981169550786134046) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 114359611883600) (lf 15101305037) (lf 15101305037)) (lf 3326221)))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 1138823) (lf 1138823)) (node (lf 29140078338053) (lf 5829855753602429288464) (lf 29140078338053) (lf 29140078338053)) (node (lf 1441187619047702584) (lf 900806794409476126) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 140754334613612) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 79791760605864921497911300) (lf 3211601) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12684992653) (lf 900799097828081680) (lf 12684992653) (lf 12684992653)) (node (lf 57730333810761) (lf 8265006131814288850990) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 108861181181966) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745353871) (lf 3441023) (lf 11745353871) (lf 11745353871)) (node (lf 134702859493557) (lf 7896071238244798824472) (lf 134702859493557) (lf 134702859493557)) (node (lf 1071971074081079438) (lf 828747552714588168) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16040911023) (lf 17181474884) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171548823) (lf 16912769148) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719541) (lf 123157382692916) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116066455) (lf 1130504672546062372) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 9003056044246666379320) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630618117) (lf 3375405) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 98965710602256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 680003) (lf 864790088797028392) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 114358336749576) (lf 1925349) (lf 1925349))) (node (node (lf 900803498022609028) (lf 3375457) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11745452175) (lf 109961363914776) (lf 11745452175) (lf 11745452175)) (node (lf 1044949476249747652) (lf 8265042163909842763828) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 108807456308923179341512744) (lf 1153051256911921172) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731940489) (lf 878288798956634136) (lf 9731940489) (lf 9731940489)) (node (lf 65424767508503) (lf 9298167903037351002136) (lf 65424767508503) (lf 65424767508503)) (node (lf 12396716465226405969936) (lf 140754333794312) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16577880243) (lf 16375513176) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026205551422750854) (lf 95668450738216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417835) (lf 112163608428616) (lf 417835) (lf 417835)) (node (lf 12691792317210438467608) (lf 1130538757541249062) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141304224555201) (lf 8707908146763358076998) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1105927) (lf 3440955) (lf 1105927) (lf 1105927)) (node (lf 57728185999397) (lf 783705503087001616) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412634141899923931268) (lf 123152819290152) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 8707691939896383438856) (lf 7047258181) (lf 7047258181))) (node (node (lf 112709673787531) (lf 3309929) (lf 112709673787531) (lf 112709673787531)) (node (lf 11678351504) (lf 783709901133512728) (lf 11678351504) (lf 11678351504)) (node (lf 59928820162629) (lf 8265105215404137693238) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722712141) (lf 108862657576996) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1243022086067363858) (lf 1597480) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 135801968418967) (lf 12080021544) (lf 135801968418967) (lf 135801968418967)) (node (lf 1990867) (lf 1130531059751780372) (lf 1990867) (lf 1990867)) (node (lf 974963) (lf 6789149506826970382372) (lf 974963) (lf 974963))) (node (node (lf 101715094446217) (lf 918841537910636588) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150015983770) (lf 783713199668396062) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826971) (lf 140754334187576) (lf 1826971) (lf 1826971)) (node (lf 3416479) (lf 1153056760107286632) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 9297933711458680799248) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 8265006130714777223212) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 107761535320076) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961376916589078724614) (lf 3408249) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 29140480991253) (lf 7895990173451506008088) (lf 29140480991253) (lf 29140480991253)) (node (lf 8117504253868195217548) (lf 963880278936961096) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 17181229094) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 30238650343447) (lf 13423108168) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558553) (lf 123156845821996) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106587207) (lf 1269848) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986913337) (lf 1044925280483475492) (lf 7986913337) (lf 7986913337))) (node (node (lf 122606218043535) (lf 1008913531129298998) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592287) (lf 6715398556030482104350) (lf 4362592287) (lf 4362592287)) (node (lf 16980353229) (lf 1130537660848177232) (lf 16980353229) (lf 16980353229)) (lf 3326223))))) (node (node (node (node (node (lf 90117) (lf 3277077) (lf 90117) (lf 90117)) (node (lf 8191210140077751713934) (lf 918844288233209928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 9297942726354516951070) (lf 4228243487) (lf 4228243487)) (node (lf 778327) (lf 138004682096728) (lf 778327) (lf 778327))) (node (node (lf 7305658333200028598407) (lf 3293511) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11068532865973856059428) (lf 9297942718657935556624) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729796874311) (lf 7896125292435443646508) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 130851279847436) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365063) (lf 3219847) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864341) (lf 7084360455804573614104) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027415695) (lf 9298167931624653324364) (lf 14027415695) (lf 14027415695)) (node (lf 1135037413930401964) (lf 127555697705016) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 47832447049751) (lf 13691805772) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953542185) (lf 105564793733166) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426915254295) (lf 16846258284) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852597305) (lf 8707691956389057855526) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1335435) (lf 3326245) (lf 1335435) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 6715299469142098378768) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223011896) (lf 9298122870339612098590) (lf 175926223011896) (lf 175926223011896)) (node (lf 141302345490641) (lf 140754334695542) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 110510650499207) (lf 3424599) (lf 110510650499207) (lf 110510650499207)) (node (lf 1433647) (lf 8265105194513416765456) (lf 1433647) (lf 1433647)) (node (lf 99135754527527676485861384) (lf 918829989012013102) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 17181032462) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898505) (lf 9664225296) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859460757) (lf 7896107267041817853976) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750395977) (lf 85221278679048) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695761) (lf 135253218738246) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171532435) (lf 774708756708950046) (lf 118208171532435) (lf 118208171532435)) (node (lf 105565532897460) (lf 112162400469046) (lf 105565532897460) (lf 105565532897460)) (node (lf 1108007568553853078) (lf 140748495478820) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224719085) (lf 1153056756886061112) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9463472261) (lf 3408175) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652258) (lf 117657408552976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1613893) (lf 1135007169977434152) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 17180983304) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3514795) (lf 11476787339) (lf 11476787339)) (node (lf 12819226767) (lf 138548666662936) (lf 12819226767) (lf 12819226767)) (node (lf 1044949476249731208) (lf 1008905280094470196) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638249672) (lf 114359276273686) (lf 15638249672) (lf 15638249672))) (node (node (lf 1204243) (lf 864780748853870616) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 98966650126366) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206729) (lf 1044920335097200652) (lf 15101206729) (lf 15101206729)) (node (lf 8389566517) (lf 134155988795496) (lf 8389566517) (lf 8389566517))) (node (node (lf 48929945346057) (lf 109964249595944) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548443) (lf 117661435084876) (lf 1548443) (lf 1548443)) (node (lf 778315) (lf 1130517868027969592) (lf 778315) (lf 778315)) (node (lf 17248813248) (lf 9076843033735778336848) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1543626759) (lf 3408193) (lf 1543626759) (lf 1543626759)) (node (lf 10920940896786378424328) (lf 963849490866176016) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 98531217821732469624815622) (lf 8264925065921484406828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 936823495189987336) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835717) (lf 3162479) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 1008889885857480728) (lf 3691421747) (lf 3691421747)) (node (lf 100344827885064449117683724) (lf 8265042170506912530496) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930637) (lf 130852890460196) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10268876947) (lf 13087653934) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 14362001448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443482309) (lf 1130512368188047382) (lf 16443482309) (lf 16443482309)) (node (lf 7986667575) (lf 8560118002699601379364) (lf 7986667575) (lf 7986667575))) (node (node (lf 101165338640520) (lf 819750800632234030) (lf 101165338640520) (lf 101165338640520)) (node (lf 4094074925) (lf 1008893184392364062) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 1044942876092203076) (lf 1663131) (lf 1663131)) (lf 3178761)))) (node (node (node (node (lf 155659) (lf 3293463) (lf 155659) (lf 155659)) (node (lf 417827) (lf 112161125695564) (lf 417827) (lf 417827)) (node (lf 12953575599) (lf 8264961087021922041886) (lf 12953575599) (lf 12953575599)) (node (lf 1843423) (lf 1071984265065775208) (lf 1843423) (lf 1843423))) (node (node (lf 40133315338247) (lf 3342667) (lf 40133315338247) (lf 40133315338247)) (node (lf 11611234469) (lf 8264961079325340647440) (lf 11611234469) (lf 11611234469)) (node (lf 57729259986953) (lf 1008900882047959084) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 82472901722126) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745239183) (lf 3441021) (lf 11745239183) (lf 11745239183)) (node (lf 93091568025198314593337364) (lf 810731503327019032) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040730767) (lf 698139315229851656) (lf 16040730767) (lf 16040730767)) (node (lf 62129856929839) (lf 135252279214136) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 84023517546404981246148614) (lf 14362894422) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825639465) (lf 123156980039726) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215151126) (lf 16510050422) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693418338862825528) (lf 1153049059096592422) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1089541) (lf 3260711) (lf 1089541) (lf 1089541)) (node (lf 1026919682631049378) (lf 7895891089861657165840) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 141300197728441) (lf 900814488306286632) (lf 141300197728441) (lf 141300197728441)) (node (lf 140752589668572) (lf 81372987424776) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 110511187370117) (lf 3277145) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026049777679) (lf 86871619387416) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035271) (lf 9298167915131978907694) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274537) (lf 114359142055956) (lf 7047274537) (lf 7047274537))) (node (node (lf 1225023080250834952) (lf 878297594512916496) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9002857885867424759956) (lf 8265060162915189489688) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395921) (lf 1130533257969762312) (lf 53331750395921) (lf 53331750395921)) (node (lf 1657386792662138960) (lf 129756331606096) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 118209782210711) (lf 900827138461597726) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565532881048) (lf 138550679928886) (lf 105565532881048) (lf 105565532881048)) (node (lf 53332287348761) (lf 1130512369261789222) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445872513899808129212) (lf 8560226106682844512324) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10000375941) (lf 3424565) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174565) (lf 711647908646338576) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953940559313576148996) (lf 1008916274136809512) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925315) (lf 8707601867903835865096) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3228003) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 7084261376612771282968) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772262603) (lf 7896071254737473241142) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 17181098006) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161191059) (lf 1008913529116033048) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 112160789856286) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912724066449) (lf 738675560569667598) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662517) (lf 135255768875116) (lf 16443662517) (lf 16443662517))) (node (node (lf 48932092846089) (lf 10939662376) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564827) (lf 123159664394326) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 1130531062167699512) (lf 1810643) (lf 1810643)) (node (lf 3195139) (lf 1108013059601662040) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764917767) (lf 3522881) (lf 4764917767) (lf 4764917767)) (node (lf 90068884478223274941366282) (lf 6420241635954756255760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490512007) (lf 8264952087519248678956) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 1153049057083326472) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828891648401546) (lf 3375473) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12148170899) (lf 7527046284777389129752) (lf 12148170899) (lf 12148170899)) (node (lf 112713566560397) (lf 8265105220901695832128) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792429613) (lf 101166210285606) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12147957909) (lf 12215148598) (lf 12147957909) (lf 12147957909)) (node (lf 9076653868811560468630) (lf 95669054717996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134155184259268) (lf 11141341222) (lf 134155184259268) (lf 134155184259268)) (node (lf 135805928259766) (lf 1153022670682914852) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1269907) (lf 819754099167117364) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 7084324430306089467934) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 138001997561926) (lf 8389402717) (lf 8389402717)) (lf 3195149)))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 138549404860528) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 9298023791147809767454) (lf 12819226783) (lf 12819226783)) (node (lf 1826975) (lf 1130538761970434152) (lf 1826975) (lf 1826975))) (node (node (lf 40134926016521) (lf 3490125) (lf 40134926016521) (lf 40134926016521)) (node (lf 12684992677) (lf 7527172381168909221904) (lf 12684992677) (lf 12684992677)) (node (lf 57730333745221) (lf 7896026214343152943150) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 91268994875406) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911367) (lf 3359103) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322573461) (lf 8264961083723387158552) (lf 134702322573461) (lf 134702322573461)) (node (lf 16040648847) (lf 738675560167014408) (lf 16040648847) (lf 16040648847)) (node (lf 7449960495) (lf 13154058308) (lf 7449960495) (lf 7449960495))) (node (node (lf 118207768879251) (lf 1335408) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543129) (lf 109963242962996) (lf 4362543129) (lf 4362543129)) (node (lf 118211661586583) (lf 747687708499165220) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072827) (lf 1098979471933505592) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630585349) (lf 3424553) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 9664004112) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 1135001672419213352) (lf 565315) (lf 565315)) (node (lf 843877) (lf 101164197019656) (lf 843877) (lf 843877))) (node (node (lf 900799099506311300) (lf 3490139) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11142328850567594852366) (lf 98966247473176) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912455598217) (lf 8265006135112823734324) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584161833) (lf 135249863294996) (lf 7584161833) (lf 7584161833))) (node (node (lf 9731956873) (lf 10939990040) (lf 9731956873) (lf 9731956873)) (node (lf 1499191) (lf 963853890657894424) (lf 1499191) (lf 1499191)) (node (lf 62127843385361) (lf 1130537656016338952) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986896979) (lf 15570108504) (lf 7986896979) (lf 7986896979))) (node (node (lf 7896026205551489900690) (lf 107212987826206) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499739) (lf 123158187999296) (lf 499739) (lf 499739)) (node (lf 53332287234073) (lf 1130533259983028262) (lf 53332287234073) (lf 53332287234073)) (node (lf 210014640521278) (lf 8707908145663846449220) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999399) (lf 8264852992934283558928) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490495621) (lf 112157702848552) (lf 13490495621) (lf 13490495621)) (node (lf 8929278100447367282850) (lf 8707610875103090622472) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887797121270329483274) (lf 3424615) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12953444497) (lf 8264852997332330070040) (lf 12953444497) (lf 12953444497)) (node (lf 1679437) (lf 8265042165009354391606) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 91270471270436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 13087522846) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 138549069316126) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728595) (lf 828747553519894548) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 135256305746036) (lf 16443547829) (lf 16443547829))) (node (node (lf 84122774184073) (lf 878301994438541356) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056371) (lf 138553498501216) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 1130537659237564472) (lf 1827027) (lf 1827027)) (node (lf 3326211) (lf 1153051262549065832) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 11208302727) (lf 11208302727)) (node (lf 11745452171) (lf 7527046280379342618640) (lf 11745452171) (lf 11745452171)) (node (lf 15503777927) (lf 8264961094718503436332) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 90169349013516) (lf 15906676933) (lf 15906676933))) (node (node (lf 17043571204103) (lf 3539313) (lf 17043571204103) (lf 17043571204103)) (node (lf 8929043885775664726162) (lf 7084333434206809341976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121509793800333) (lf 1135012667536048192) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639757) (lf 127554489745446) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 17044108140563) (lf 12885450816) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339772813337) (lf 109962706092076) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269451923604) (lf 13154607172) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1112522164304265398) (lf 8560181053094384680996) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10551960982613777399830) (lf 864791194952532022) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091053) (lf 8264916051025648255006) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 138002668650576) (lf 16980386013) (lf 16980386013)) (lf 3162383)))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 684626310882066448) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441187619047702584) (lf 8265060166213724373022) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348696) (lf 1099009161364930670) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 79791760605869319544422404) (lf 3244369) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15906349229) (lf 9298059812248247402512) (lf 15906349229) (lf 15906349229)) (node (lf 48933703852041) (lf 864786793483468846) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 114358739402766) (lf 16577847527) (lf 16577847527))) (node (node (lf 6420178585566483398790) (lf 3473791) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973625493) (lf 8265006119719660945432) (lf 101716973625493) (lf 101716973625493)) (node (lf 1071978771065159822) (lf 1130504670667014152) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 131407344877742) (lf 114362497499206) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615582834823) (lf 16912449603) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107974297) (lf 12080513076) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553951430) (lf 1044925283906158628) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1711436585663037532) (lf 9076843020541638803512) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 2483200005) (lf 3391789) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 100065222246416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 1008905279020367912) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 9127526408) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3408225) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 112160387203096) (lf 16040452267) (lf 16040452267)) (node (lf 936859236700815496) (lf 8265060178308352278580) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 128108541542600) (lf 90170020102166) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114908697043081) (lf 878297595049787416) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633258023) (lf 1134990677303492632) (lf 65424633258023) (lf 65424633258023)) (node (lf 12396716473473078722576) (lf 10403020812) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16309182643) (lf 16509747288) (lf 16309182643) (lf 16309182643))) (node (node (lf 1253401) (lf 107214061027368) (lf 1253401) (lf 1253401)) (node (lf 11584834534455200006170) (lf 117661166649416) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778333) (lf 140748629696550) (lf 778333) (lf 778333)) (node (lf 17249042656) (lf 1044949469739286608) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 1006706695) (lf 3473723) (lf 1006706695) (lf 1006706695)) (node (lf 57727112224777) (lf 819734300642836496) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 1135030259721961512) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1153022668803866632) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835723) (lf 3342697) (lf 112711552835723) (lf 112711552835723)) (node (lf 105564794618000) (lf 810731499300388888) (lf 105564794618000) (lf 105564794618000)) (node (lf 44535388872717) (lf 963870383332311094) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478797) (lf 114360215797796) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10182836929063844724740) (lf 11544059948) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015642742935) (lf 12214255656) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728659) (lf 10066550806) (lf 1728659) (lf 1728659)) (node (lf 974951) (lf 8560036937906308562980) (lf 974951) (lf 974951))) (node (node (lf 828746454143238280) (lf 94568939651116) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 819741997224230942) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 1130512371275055172) (lf 1728715) (lf 1728715)) (node (lf 3449251) (lf 1153055660864077932) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964965) (lf 7084333429808762830864) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933166964805) (lf 7527172396562072010796) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 114358605185036) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961448974183116652550) (lf 3424633) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64324987412517) (lf 8264925054926368129048) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898132620) (lf 1008916275210747976) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 107764488110136) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47830836387863) (lf 13422362691) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543159) (lf 11543642156) (lf 4362543159) (lf 4362543159)) (node (lf 48934106587159) (lf 2056280) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986815065) (lf 1153049058962374692) (lf 7986815065) (lf 7986815065))) (node (node (lf 855771350710796430) (lf 100066497790006) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 532543) (lf 7084333437505344225310) (lf 532543) (lf 532543)) (node (lf 1826911) (lf 1130538760359821392) (lf 1826911) (lf 1826911)) (lf 3457297))))) (node (node (node (node (node (lf 155653) (lf 3162391) (lf 155653) (lf 155653)) (node (lf 303139) (lf 963880277192015939) (lf 303139) (lf 303139)) (node (lf 516143) (lf 8264952079822667284510) (lf 516143) (lf 516143)) (node (lf 6376054815) (lf 138005084799064) (lf 6376054815) (lf 6376054815))) (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (node (lf 11068532857727317475340) (lf 8264952072126085890064) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535120453641) (lf 8265060173910305767468) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986864231) (lf 135249326424076) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731956871) (lf 3375485) (lf 9731956871) (lf 9731956871)) (node (lf 64324987297813) (lf 7527082313574408159256) (lf 64324987297813) (lf 64324987297813)) (node (lf 14966988999) (lf 1008923971792142422) (lf 14966988999) (lf 14966988999)) (node (lf 1135037413527748780) (lf 129754720993336) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 84022336846697872777953286) (lf 14362001443) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737953542169) (lf 109962840309806) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426780905495) (lf 15973179502) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852466233) (lf 1153022670817132582) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1597579) (lf 3162407) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 7084234350616960499728) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575609) (lf 1008893185466564638) (lf 12953575609) (lf 12953575609)) (node (lf 141302345474257) (lf 76974940848136) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 110511187370119) (lf 3490135) (lf 110511187370119) (lf 110511187370119)) (node (lf 25841409253391) (lf 1008885488885170192) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614661) (lf 9298077843139431333934) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 82473304375316) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 13087408144) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322458773) (lf 8265042148516679974936) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843418185) (lf 137997836812296) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992464) (lf 17181491270) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118209782145171) (lf 783715955963707422) (lf 118209782145171) (lf 118209782145171)) (node (lf 864792845495992472) (lf 117659958689846) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9076798001593970114710) (lf 140754334023716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719037) (lf 8707755023276515573828) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10000343173) (lf 3457327) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 123154966773776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11953940561512800755778) (lf 900825483422728232) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892547) (lf 6125057697579801018376) (lf 1892547) (lf 1892547))) (node (node (lf 13624270987) (lf 3539297) (lf 13624270987) (lf 13624270987)) (node (lf 16040583343) (lf 6346391613663047041048) (lf 16040583343) (lf 16040583343)) (node (lf 1663051) (lf 9298167918430513791028) (lf 1663051) (lf 1663051)) (node (lf 15638233288) (lf 10067050518) (lf 15638233288) (lf 15638233288))) (node (node (lf 1543675923) (lf 900803493190197272) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 100066161770526) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027399313) (lf 1130533258238197772) (lf 14027399313) (lf 14027399313)) (node (lf 68727329300533) (lf 135255500439656) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 31337759285257) (lf 112163272884264) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056381) (lf 123158993305676) (lf 2056381) (lf 2056381)) (node (lf 778267) (lf 101165472350264) (lf 778267) (lf 778267)) (node (lf 141304157438144) (lf 1153049061915164752) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 2617368583) (lf 2617368583)) (node (lf 1400875) (lf 1008885487810969616) (lf 1400875) (lf 1400875)) (node (lf 12027736550504384708614) (lf 783720900679024684) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564517) (lf 8560226073697495678984) (lf 7852564517) (lf 7852564517))) (node (node (lf 774698310208405636) (lf 3211631) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557187603) (lf 83570400231448) (lf 3557187603) (lf 3557187603)) (node (lf 100344827939109294114947084) (lf 7896125303430559924288) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 134151425392676) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12147925139) (lf 12080930868) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925142) (lf 15033172008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832672917) (lf 137998776336406) (lf 14832672917) (lf 14832672917)) (node (lf 135805995245751) (lf 8707691955289546227748) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 101165338624136) (lf 918829992434565166) (lf 101165338624136) (lf 101165338624136)) (node (lf 8389107765) (lf 86868935114782) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 1130531062973005892) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211529)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 112163273179212) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 7896071241543333707806) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 1130534363923857512) (lf 15101321375) (lf 15101321375))) (node (node (lf 13745036271621) (lf 3375437) (lf 13745036271621) (lf 13745036271621)) (node (lf 11611234445) (lf 7379562399781945344016) (lf 11611234445) (lf 11611234445)) (node (lf 48933703852101) (lf 9298167914032467279916) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798631) (lf 6789077437138304417806) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911371) (lf 3473789) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740197) (lf 7084369463003828371480) (lf 101716973740197) (lf 101716973740197)) (node (lf 13624729743) (lf 698140414741495816) (lf 13624729743) (lf 13624729743)) (node (lf 7584211047) (lf 17181376568) (lf 7584211047) (lf 7584211047))) (node (node (lf 84023517546408279848181766) (lf 15033720928) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3825639449) (lf 11677859886) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215052822) (lf 16846340214) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1693418338862694456) (lf 1153051258119880742) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 872488965) (lf 3309863) (lf 872488965) (lf 872488965)) (node (lf 1026915284114751620) (lf 8264825971336519286800) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17248559293) (lf 918828887084204072) (lf 17248559293) (lf 17248559293)) (node (lf 1153045214564942032) (lf 82472499068936) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110511187435657) (lf 3359067) (lf 110511187435657) (lf 110511187435657)) (node (lf 11142112669538808283150) (lf 10200875032) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912455614601) (lf 1135002771931398190) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584161893) (lf 9932832788) (lf 7584161893) (lf 7584161893))) (node (node (lf 79724190736521) (lf 900827137522073616) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002839869819446395028) (lf 918817894384107544) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62127843418129) (lf 1071941932593037320) (lf 62127843418129) (lf 62127843418129)) (node (lf 1657386792527921232) (lf 130855843250256) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 118209782145159) (lf 918823944785068062) (lf 118209782145159) (lf 118209782145159)) (node (lf 516157) (lf 109964048269376) (lf 516157) (lf 516157)) (node (lf 5973401673) (lf 137999850078246) (lf 5973401673) (lf 5973401673)) (node (lf 9335178535360133824700) (lf 8707800059272789360708) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074117765) (lf 3359031) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 6346391609265000529936) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758963909) (lf 109958679560232) (lf 13758963909) (lf 13758963909)) (node (lf 1925283) (lf 1153011673687425032) (lf 1925283) (lf 1925283))) (node (node (lf 42332338626565) (lf 3260771) (lf 42332338626565) (lf 42332338626565)) (node (lf 8781505959233624260750) (lf 7379409281792660979736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980235) (lf 8265006136212335362102) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 1107967979624792086) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 107212585173016) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 117658348077086) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085556881) (lf 828747553117241358) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980549861) (lf 17181802604) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330428896601853558792) (lf 13087146024) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2056383) (lf 14362214486) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 1130533261190987832) (lf 1810635) (lf 1810635)) (node (lf 3219847) (lf 140753058463832) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 4765048839) (lf 4765048839)) (node (lf 11745468587) (lf 6715389541134645952528) (lf 11745468587) (lf 11745468587)) (node (lf 118210990497927) (lf 810742498443296812) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 1153051256106614792) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891648401540) (lf 3408241) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16308936883) (lf 7895981166252251250712) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323589) (lf 9298122889031309770816) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 108862791794726) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12147925125) (lf 12214362166) (lf 12147925125) (lf 12147925125)) (node (lf 1515577) (lf 98967589650476) (lf 1515577) (lf 1515577)) (node (lf 120960373522580) (lf 16845684774) (lf 120960373522580) (lf 120960373522580)) (node (lf 135805928128694) (lf 7305793448880598712356) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1269899) (lf 878301994975412276) (lf 1269899) (lf 1269899)) (node (lf 16980123837) (lf 7379472335485979164702) (lf 16980123837) (lf 16980123837)) (node (lf 8389369933) (lf 1044943975603830854) (lf 8389369933) (lf 8389369933)) (lf 3244301)))) (node (node (node (node (lf 1335429) (lf 3473695) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 138551552344176) (lf 1351717) (lf 1351717)) (node (lf 864796144030826654) (lf 7896107270340352737310) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843297) (lf 140754334580840) (lf 1843297) (lf 1843297))) (node (node (lf 40134926082057) (lf 3539277) (lf 40134926082057) (lf 40134926082057)) (node (lf 11611185293) (lf 7896107262643771342864) (lf 11611185293) (lf 11611185293)) (node (lf 48933166948361) (lf 8264961095818015064110) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 101164599672846) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480967) (lf 3383707) (lf 10671480967) (lf 10671480967)) (node (lf 103916265447589) (lf 819738702581776408) (lf 103916265447589) (lf 103916265447589)) (node (lf 1071978771065159878) (lf 747682759421771784) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13503521126143666995246) (lf 127556503011396) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 87421443301511) (lf 917571) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825541145) (lf 112162266251316) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164759) (lf 1130494776941264932) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056435) (lf 1107986671322464312) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409392645) (lf 3457321) (lf 1409392645) (lf 1409392645)) (node (lf 30239724216359) (lf 94567664025616) (lf 30239724216359) (lf 30239724216359)) (node (lf 581699) (lf 900815587817930792) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 107761266884616) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900803497552822404) (lf 3539291) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11142328850567594819598) (lf 100065759117336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128106595131529) (lf 9298023803242437673012) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 17181081620) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 114908697059465) (lf 10201096216) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772698647) (lf 9298122867041077215256) (lf 31339772698647) (lf 31339772698647)) (node (lf 62128917192721) (lf 1107970729612066824) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577896691) (lf 15838576728) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026202252887867526) (lf 94568939094056) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516139) (lf 12885819456) (lf 516139) (lf 516139)) (node (lf 6510288921) (lf 1071947981182058534) (lf 6510288921) (lf 6510288921)) (node (lf 210014103650366) (lf 8707800060372300988486) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241161) (lf 711647913478176784) (lf 57727112241161) (lf 57727112241161)) (node (lf 15369609413) (lf 1135019264605519912) (lf 15369609413) (lf 15369609413)) (node (lf 1876069) (lf 1153012773199069192) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270329483268) (lf 3178857) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12953428113) (lf 711652311524687896) (lf 12953428113) (lf 12953428113)) (node (lf 44535388921925) (lf 8265060179407863906358) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 101166076067876) (lf 1941613) (lf 1941613))) (node (node (lf 10182836929063844724740) (lf 327715) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 100617327796375) (lf 11543085096) (lf 100617327796375) (lf 100617327796375)) (node (lf 12470512451469747699730) (lf 1130504671472320532) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1135041812513980596) (lf 17181868148) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 101715094462613) (lf 900827139401121836) (lf 101715094462613) (lf 101715094462613)) (node (lf 1400987) (lf 16912449648) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 1107986673805738040) (lf 1827019) (lf 1827019)) (node (lf 3350935) (lf 1153052362060709992) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 13355786375) (lf 13355786375)) (node (lf 15772016811) (lf 8264916043329066860560) (lf 15772016811) (lf 15772016811)) (node (lf 8486466154191170060422) (lf 7379562415175108132908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 91268860657676) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603766799) (lf 3252619) (lf 25840603766799) (lf 25840603766799)) (node (lf 1482805) (lf 7379481339386699038744) (lf 1482805) (lf 1482805)) (node (lf 130305886822541) (lf 918844282663174216) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 129753513033766) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47830433718291) (lf 13087801408) (lf 47830433718291) (lf 47830433718291)) (node (lf 3825655861) (lf 112161729380396) (lf 3825655861) (lf 3825655861)) (node (lf 134155184144532) (lf 16845946950) (lf 134155184144532) (lf 134155184144532)) (node (lf 7986913385) (lf 9002902910864219226148) (lf 7986913385) (lf 7986913385))) (node (node (lf 10551960982613777399822) (lf 963870386754863158) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 774706004842872862) (lf 4362592311) (lf 4362592311)) (node (lf 1810637) (lf 1044949473161969744) (lf 1810637) (lf 1810637)) (lf 3211535)))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 6346364587667236257808) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441187619047702584) (lf 918821192918990878) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 1108016360619688046) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 79791760605869320014209030) (lf 3277139) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15906218125) (lf 8265060158517142978576) (lf 15906218125) (lf 15906218125)) (node (lf 57729796874249) (lf 9298023799943902789678) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 9530179598) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 864774698855563288) (lf 134702591025317) (lf 134702591025317)) (node (lf 1071978771065127054) (lf 1130511267736879112) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129856946281) (lf 13288276038) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118207768879239) (lf 16913031292) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719513) (lf 138550545711156) (lf 106115288719513) (lf 106115288719513)) (node (lf 999917328870719638) (lf 1130533259848810532) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1711436585663037500) (lf 1153049060304551992) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 105562780467216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 900819985864507432) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 127552476479496) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3440993) (lf 1006739467) (lf 1006739467)) (node (lf 12819226791) (lf 117657945423896) (lf 12819226791) (lf 12819226791)) (node (lf 8560226109437932765320) (lf 918833287546896436) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638249700) (lf 101165136543766) (lf 15638249700) (lf 15638249700))) (node (node (lf 14026940557) (lf 810737553325326360) (lf 14026940557) (lf 14026940557)) (node (lf 65424633159703) (lf 10603528222) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432137) (lf 16845471756) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 2097240) (lf 2007157) (lf 2007157))) (node (node (lf 13745439023113) (lf 100066497314856) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 123158724870216) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 140754334040102) (lf 761939) (lf 761939)) (node (lf 17249042624) (lf 1107999865461997648) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 1543577607) (lf 3522875) (lf 1543577607) (lf 1543577607)) (node (lf 57728185999369) (lf 864770297587630096) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027736550504451858498) (lf 138546787516456) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852630117) (lf 7674728314962298044424) (lf 7852630117) (lf 7852630117))) (node (node (lf 95117487743109) (lf 3178861) (lf 95117487743109) (lf 95117487743109)) (node (lf 12886327440) (lf 864774695634141208) (lf 12886327440) (lf 12886327440)) (node (lf 59928820162573) (lf 1008906379606097974) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930661) (lf 11006574628) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1243022085866012676) (lf 13087637548) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 135802505322663) (lf 12885426216) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134419) (lf 10403102742) (lf 14430134419) (lf 14430134419)) (node (lf 974935) (lf 8707610890496253411364) (lf 974935) (lf 974935))) (node (node (lf 84122707067016) (lf 107213927350316) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362575925) (lf 900806791724859422) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 1130517868833275972) (lf 2056403) (lf 2056403)) (node (lf 3482023) (lf 1153056760509939822) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 3211591) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723173) (lf 7527055287578597376016) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729259987013) (lf 7896107278036934131756) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 9395961868) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365067) (lf 3449251) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987412501) (lf 783709905562746904) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854107422429315212) (lf 963882477960216652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930598604) (lf 108863999754296) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 47832447000599) (lf 13423370312) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772715033) (lf 138550008840236) (lf 31339772715033) (lf 31339772715033)) (node (lf 52232775721031) (lf 15570526312) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986815033) (lf 1153051257985663012) (lf 7986815033) (lf 7986815033))) (node (node (lf 999886538786652302) (lf 107214598438966) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309039) (lf 7895990176750040891422) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 127553751547992) (lf 6510338135) (lf 6510338135)) (lf 3522833))))) (node (node (node (node (node (lf 155655) (lf 3211543) (lf 155655) (lf 155655)) (node (lf 319523) (lf 109964249923656) (lf 319523) (lf 319523)) (node (lf 516127) (lf 810734801861902366) (lf 516127) (lf 516127)) (node (lf 778271) (lf 138005219033176) (lf 778271) (lf 778271))) (node (node (lf 13745036271623) (lf 3457353) (lf 13745036271623) (lf 13745036271623)) (node (lf 11068532865973856059404) (lf 810727105280507920) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57730333745223) (lf 8265105209906579554348) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927751) (lf 17181016076) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938927759) (lf 3391869) (lf 96217938927759) (lf 96217938927759)) (node (lf 93089501971846011145191444) (lf 7896017195049270280216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040730823) (lf 9298167937122211463254) (lf 16040730823) (lf 16040730823)) (node (lf 1957999) (lf 130854232637496) (lf 1957999) (lf 1957999))) (node (node (lf 84023517438318590189256710) (lf 14362632278) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362543157) (lf 112161863598126) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215151174) (lf 16846274670) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7047159865) (lf 8707800042780114944038) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1597587) (lf 3211559) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 7379382255796850196496) (lf 125906229502117) (lf 125906229502117)) (node (lf 17248559295) (lf 9298167906335885885470) (lf 17248559295) (lf 17248559295)) (node (lf 1153045214564942032) (lf 5534662808028219293704) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 84122371432581) (lf 3539287) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026049810471) (lf 9298167898639304491024) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147973) (lf 8265105211006091182126) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 90169885884436) (lf 1908841) (lf 1908841))) (node (node (lf 1225023080250851340) (lf 878288798419763216) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 6936804533563976614036) (lf 900803495874592792) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535388905489) (lf 1044920334828765192) (lf 44535388905489) (lf 44535388905489)) (node (lf 1657386792662171752) (lf 13959364688) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 100615985488007) (lf 900806791724818462) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717040857240) (lf 123157516910646) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332287348809) (lf 828753601303609382) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445872513900345131196) (lf 1153030369411907652) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11074084997) (lf 3277107) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981061849222) (lf 9664593936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11953832472922519257092) (lf 1008911876090232872) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892515) (lf 6789140484234552836104) (lf 1892515) (lf 1892515))) (node (node (lf 13624500363) (lf 3162467) (lf 13624500363) (lf 13624500363)) (node (lf 16040452239) (lf 6420178589958019465240) (lf 16040452239) (lf 16040452239)) (node (lf 12175328511995280900106) (lf 1135006070466281524) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449976939) (lf 127553416003606) (lf 7449976939) (lf 7449976939))) (node (node (lf 3422740499) (lf 900827138058944536) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957911) (lf 105563719991326) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101206673) (lf 10403037198) (lf 15101206673) (lf 15101206673)) (node (lf 16980549875) (lf 17181769832) (lf 16980549875) (lf 16980549875))) (node (node (lf 48929945329673) (lf 117660831105064) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564851) (lf 13691125836) (lf 1564851) (lf 1564851)) (node (lf 12765570287955020955674) (lf 138001058037816) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3162371) (lf 1062977062656868440) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3473729) (lf 4764852231) (lf 4764852231)) (node (lf 3154485291) (lf 79172353720336) (lf 3154485291) (lf 3154485291)) (node (lf 14430052551) (lf 7084360466799689891884) (lf 14430052551) (lf 14430052551)) (node (lf 6778560549) (lf 1044909887320686600) (lf 6778560549) (lf 6778560549))) (node (node (lf 918813498284261508) (lf 3244399) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 92487031301390908245950482) (lf 6420241640352802766872) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344827939109294114897932) (lf 8265060184905422045248) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722466349) (lf 135250937036836) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516071190661) (lf 12080144436) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076626847213796245654) (lf 917544) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443482261) (lf 1044920335768289302) (lf 16443482261) (lf 16443482261)) (node (lf 135805189939383) (lf 9002839860469435924516) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 253979) (lf 95668451278894) (lf 253979) (lf 253979)) (node (lf 8389107757) (lf 1134993975837786142) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 1130517868967493702) (lf 1810525) (lf 1810525)) (lf 3293449)))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 1135019267223158860) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 8265006123018195828766) (lf 12819292335) (lf 12819292335)) (node (lf 1827031) (lf 1130537662458789992) (lf 1827031) (lf 1827031))) (node (node (lf 22541666230281) (lf 3391821) (lf 22541666230281) (lf 22541666230281)) (node (lf 15906218155) (lf 7896071233846752313360) (lf 15906218155) (lf 15906218155)) (node (lf 57729796874309) (lf 8264952088618760306734) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 8559964868217642598414) (lf 6912794663) (lf 6912794663))) (node (node (lf 10671480971) (lf 3506557) (lf 10671480971) (lf 10671480971)) (node (lf 99517816152213) (lf 7527091320773662916632) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040681615) (lf 10402988040) (lf 16040681615) (lf 16040681615)) (node (lf 62129856897071) (lf 108864805060676) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 87421443301523) (lf 15033172035) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953443865) (lf 138550143057966) (lf 35737953443865) (lf 35737953443865)) (node (lf 103367511432038389123694614) (lf 2097307) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1693418338057388088) (lf 1153056755678101542) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682161262724) (lf 684626315713904656) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17248559289) (lf 1008900880973791272) (lf 17248559289) (lf 17248559289)) (node (lf 140752589668560) (lf 90169080578056) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 684626317392527492) (lf 3391835) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11142328850567594852390) (lf 94568200896536) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128106595147913) (lf 7084369478396991160372) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258185) (lf 127553281785876) (lf 7047258185) (lf 7047258185))) (node (node (lf 9731956877) (lf 918841536031588368) (lf 9731956877) (lf 9731956877)) (node (lf 9002857884217955877012) (lf 9298077831044803428376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62128917192777) (lf 1130534357481406472) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986913395) (lf 135253889826896) (lf 7986913395) (lf 7986913395))) (node (node (lf 6715326495144419672198) (lf 963877533244899358) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499763) (lf 112163071557696) (lf 499763) (lf 499763)) (node (lf 5973401625) (lf 1044926383417786406) (lf 5973401625) (lf 5973401625)) (node (lf 210014640652382) (lf 1044942872669519940) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 13221601413) (lf 3408183) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 6420178585559972954128) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713432342661) (lf 1135017065582231592) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 6789149491433807593480) (lf 1990851) (lf 1990851))) (node (node (lf 42334217707533) (lf 3309923) (lf 42334217707533) (lf 42334217707533)) (node (lf 12953444525) (lf 7526983234382605828120) (lf 12953444525) (lf 12953444525)) (node (lf 1925323) (lf 864791191529979958) (lf 1925323) (lf 1925323)) (node (lf 16040943819) (lf 1153049058022850582) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161207443) (lf 10940039198) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 123155906297886) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085524113) (lf 1044920335231418382) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104664461493) (lf 135255903092846) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10330573028832560988168) (lf 138551552344104) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1466539) (lf 138552827412566) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 1071957876786708536) (lf 2056413) (lf 2056413)) (node (lf 3227907) (lf 140753326932056) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (node (lf 11611234443) (lf 7084324422609508073488) (lf 11611234443) (lf 11611234443)) (node (lf 15503909063) (lf 9297969755648862617644) (lf 15503909063) (lf 15503909063)) (node (lf 15638241445) (lf 1153056753664835592) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 8264916047727113371672) (lf 12282388627) (lf 12282388627)) (node (lf 114912724033677) (lf 1008911877164236864) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824881924623630630988) (lf 114360350015526) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 810731505810817156) (lf 12885426211) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953558581) (lf 100067101294636) (lf 35737953558581) (lf 35737953558581)) (node (lf 134155184259220) (lf 12349300792) (lf 134155184259220) (lf 134155184259220)) (node (lf 1112522164304265398) (lf 882795692824231972) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1302559) (lf 864790095440904244) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 7527046288075924013086) (lf 12685058221) (lf 12685058221)) (node (lf 1843421) (lf 1130531063107223622) (lf 1843421) (lf 1843421)) (lf 3293453)))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 83572547584016) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 8265042151815214858270) (lf 1581121) (lf 1581121)) (node (lf 53332555800657) (lf 1130534364192292972) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 79791760533807327459983364) (lf 3178833) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15906218149) (lf 8265042144118633463824) (lf 15906218149) (lf 15906218149)) (node (lf 57729259970569) (lf 7527136368864564609070) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 107761669537806) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222791) (lf 3408255) (lf 11745222791) (lf 11745222791)) (node (lf 103916265447573) (lf 7527136356769936703512) (lf 103916265447573) (lf 103916265447573)) (node (lf 999913480043151502) (lf 1130494775062216712) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16040943791) (lf 135253084520516) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615985504407) (lf 1597552) (lf 100615985504407) (lf 100615985504407)) (node (lf 94298575369917379513745432) (lf 117659824472116) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 135804653068487) (lf 828752501791981604) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056427) (lf 8707908139066776682552) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483134469) (lf 3244331) (lf 2483134469) (lf 2483134469)) (node (lf 56628003282983) (lf 95667175669776) (lf 56628003282983) (lf 56628003282983)) (node (lf 614467) (lf 1008901980485435432) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 108860778528776) (lf 1892581) (lf 1892581))) (node (node (lf 900803498022609030) (lf 3318163) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11745452199) (lf 105563317338136) (lf 11745452199) (lf 11745452199)) (node (lf 128107132035209) (lf 7896107282434980642868) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047028777) (lf 9076626827968315326484) (lf 7047028777) (lf 7047028777))) (node (node (lf 14026940559) (lf 13087473688) (lf 14026940559) (lf 14026940559)) (node (lf 65424767508519) (lf 1008889886931681304) (lf 65424767508519) (lf 65424767508519)) (node (lf 12396644407632368042000) (lf 1130538755527983112) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577880275) (lf 15972810840) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551489900678) (lf 107213926793256) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516123) (lf 138551351017536) (lf 516123) (lf 516123)) (node (lf 5973286937) (lf 1130534359494672422) (lf 5973286937) (lf 5973286937)) (node (lf 1720439936224313406) (lf 1062958370959065158) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 7231862348606289805445) (lf 3391803) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833158153) (lf 9297870661063897497616) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758931077) (lf 1008923970718318632) (lf 13758931077) (lf 13758931077)) (node (lf 7315726437) (lf 8560117987306438590472) (lf 7315726437) (lf 7315726437))) (node (node (lf 95117487743115) (lf 3211625) (lf 95117487743115) (lf 95117487743115)) (node (lf 12886327468) (lf 9297870665461944008728) (lf 12886327468) (lf 12886327468)) (node (lf 51132727140421) (lf 918834387058524214) (lf 51132727140421) (lf 51132727140421)) (node (lf 68727060930667) (lf 107763145932836) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1243006692703223812) (lf 1335336) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 135801968418983) (lf 11677319208) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761491) (lf 137998642118676) (lf 1761491) (lf 1761491)) (node (lf 2023543) (lf 17181884534) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462601) (lf 918828892922937388) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056347) (lf 774706000279437342) (lf 2056347) (lf 2056347)) (node (lf 2056415) (lf 1130538758749208632) (lf 2056415) (lf 2056415)) (node (lf 3375365) (lf 9076897090125446414440) (lf 3375365) (lf 3375365)))) (node (node (node (lf 10134610055) (lf 3293509) (lf 10134610055) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 774698308261478416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 7896071249239915102252) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 101164465455116) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603750411) (lf 3375481) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638579237) (lf 7527055291976643887128) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898132676) (lf 8265105225299742343240) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 135251071254566) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 17044108140551) (lf 13422362659) (lf 17044108140551) (lf 17044108140551)) (node (lf 35737953558569) (lf 117659287601196) (lf 35737953558569) (lf 35737953558569)) (node (lf 1761367) (lf 13959913552) (lf 1761367) (lf 1761367)) (node (lf 7986913369) (lf 9076689887159191650340) (lf 7986913369) (lf 7986913369))) (node (node (lf 105014031999119) (lf 963877534855512118) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592303) (lf 9297933719155262193694) (lf 4362592303) (lf 4362592303)) (node (lf 2072797) (lf 1130531063778312272) (lf 2072797) (lf 2072797)) (lf 3244303)))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 6420151563962208682000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223028284) (lf 8265105202209998159902) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457315920) (lf 1130538762373087342) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 79791760605869320014209028) (lf 3342675) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 130303739076749) (lf 918813496337596432) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745161) (lf 7896125293534955274286) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 127552879132686) (lf 16040911015) (lf 16040911015))) (node (node (lf 9346855575561) (lf 3539327) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025301) (lf 9298023787849274884120) (lf 134702591025301) (lf 134702591025301)) (node (lf 1071978770662473870) (lf 1130512367248523272) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856946257) (lf 127556637229126) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782161559) (lf 89620801191966) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288703129) (lf 105565330604086) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108007568553951382) (lf 1071946881670430756) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1711436585662906428) (lf 1153051259327840312) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 4630814725) (lf 3522861) (lf 4630814725) (lf 4630814725)) (node (lf 100617059360903) (lf 109960827043856) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 1008906378532012072) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 129751499767816) (lf 1876131) (lf 1876131))) (node (node (lf 9597722763) (lf 3473761) (lf 9597722763) (lf 9597722763)) (node (lf 11745419407) (lf 123155503644696) (lf 11745419407) (lf 11745419407)) (node (lf 1044945627757707400) (lf 9298077846437966217268) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108541542600) (lf 107762206408726) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14026940553) (lf 819744752580083736) (lf 14026940553) (lf 14026940553)) (node (lf 93694038668630720082395158) (lf 94568603549726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101206733) (lf 828747552983023628) (lf 15101206733) (lf 15101206733)) (node (lf 8389566579) (lf 129757942218856) (lf 8389566579) (lf 8389566579))) (node (node (lf 48929945346069) (lf 107214597963816) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548467) (lf 13422690376) (lf 1548467) (lf 1548467)) (node (lf 761931) (lf 882806692436803640) (lf 761931) (lf 761931)) (node (lf 141304157438144) (lf 140751447720016) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 2617319431) (lf 2617319431)) (node (lf 10920940896786378440740) (lf 900799095143464976) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12027664485213765386246) (lf 7084333445201925619756) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315693637) (lf 882780299661443080) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787525) (lf 3244397) (lf 112709673787525) (lf 112709673787525)) (node (lf 12886311056) (lf 900803493189976088) (lf 12886311056) (lf 12886311056)) (node (lf 59928551661581) (lf 9298167919530025418806) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722662989) (lf 127554355527716) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1243022086067363844) (lf 11678277678) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 135801968320663) (lf 13422362664) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443400389) (lf 738672804676984854) (lf 16443400389) (lf 16443400389)) (node (lf 974903) (lf 1153012775078117412) (lf 974903) (lf 974903))) (node (node (lf 101165338640532) (lf 1135001675037114412) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575917) (lf 918821190502776862) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 107762542116932) (lf 1728667) (lf 1728667)) (lf 3547567))) (node (node (node (lf 13355901063) (lf 3227975) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 8264925050528321617936) (lf 59926403915789) (lf 59926403915789)) (node (lf 40136939708425) (lf 8265042159511796252716) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 127552744914956) (lf 7449944167) (lf 7449944167))) (node (node (lf 96216999387275) (lf 3539321) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339638464533) (lf 9297942723055982067736) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898083468) (lf 9298122895628379537484) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930598572) (lf 114361557975096) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 47830836371475) (lf 13691543628) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825655849) (lf 98967723868206) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254343) (lf 16846225512) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986683961) (lf 1153056755543883812) (lf 7986683961) (lf 7986683961))) (node (node (lf 999903581552459926) (lf 1135007172595253302) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309023) (lf 8264925058224903012382) (lf 4228309023) (lf 4228309023)) (node (lf 794719) (lf 138004279394392) (lf 794719) (lf 794719)) (lf 3178773))))))
set_option maxRecDepth 524288 in
private def p31851 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a2881d09511a9438614c90e08b4710cc331844a8b4316842e985a2a20310d423181871012220287fc68b0b0a118a87ec09b0fcf22dc3f343698d4201d423a436786ce0f1c1b450fb8cd61b02842c205210920a641487f791ea1fda87cc013001e06ba87bc00f0361202647488088663151c843432d86620efc19650f583ce17fc20387b31fc607ca879c60f08ce166a822c5ef1e0318243144ea98102411265ac60b0c5915262a490da98cf3aa465a83e718cd3aa61f083dd07be31ba0dbc1b71d52071c78041b7838a072c75641b3836e006c0d950f1a1e243cc76f82571e0543ce12d825d1da943c671e8e3304b238ba877cf551dd20c1475a50ed841a013411450eb87f218042df50e9872a0e4458147058992145a381c7050c721c0a873c5ed019e419c376828721cb243441ec8f11079031628e8515018a046a41fc86d107d438e33d82308ac315842f250e1817e039286fc7350ea943760878028a1b717bc3144e89819e3a2286cc40f06c1435e0a481b0a1ab18dc869c6390e353fee7fd82b2a1a3033c5e248db90be236a3e4c7c911a9087e102803704fe087a867c0bf0235433630785e4a19702fc07447718f261efa3b6c76d0c861dc280fc1e9203e1792124c6a3049143262e485cd0a2918c62f790868c5f18c42e4862e90bb247c1dd886d10b9431e1a190c59232214647e88508403104c10050c388161c6a860c21104de00a2698cd310eee348a850c061214142fe19b823a90f71f8c3e4c7c910f6118285ec01d0ca542ee3478461886a11827e8cfd121731e0c3c08f949fa33e843c38fd0a16f07641d550b5886a01b423150b385d20f62858c7790eee3e42857c20f0d3e194a856c8250fc542ae0379082a153026440ec81d214f240c3f250a5904a2352851d095112d428621a84610132427e43d89010fc51cde32987950e6e179284ec6930d79426e1c08393199142661fb841a91f7242c3c687db8fb623ea84bc3e10f391126219844888bb10d422e5095920221ea849c5d10bc613e2848c205043d423e6c58d790ef635f2846c4330cb2123c224508b899213e2844c55f0bc9421e3058628a10b0bfc32d803b0441420e13680c3023503b63a887a881d703ac00880eca00f104480345bf8b7e186a840c5f5089a13e283fc1e707fe05e40f9506987ee41a283ec74d0e8e194a83dc75d0f5d419e1f386ed0f41419630e85bf883e139e46088c310d107fe0f481fe89c7138c2df84e69fdf17b43718fee9dfb162c82088128f5717e43d540b9841a011c33c831d045d02de05c800f016d3bb603880b68f9b14242ce47cb801a1f343e54e998c3a3a2e3da880d9fc222e2045c8fd1019021e02e805f00c2016c02c80871d323b0477682bf041e41cc78f808b0d463c8c3be8efd069e0902045d0731e3e083c83682491dfa0d7c3be8f228113196c10f4087824a017402d80871d8614247454087824a017c02d8059010e3a6c77782bf0d4a41cc825906d1e520d7c77f877d1e5d021e04480870116017c02d805920ca1a9483690670a1241cc83d8e9ea0cf1a9483682bf20ce41ee74e87871d2941b6107907aa0cf083c35282bf1d3e12ac833906ca0f70d3c1235067a0ce091a83cc5570b3d41de25586c2a0eb157c2b185e4a0e7083c34c82448593030c164811aa0e319ac35e42f185e20f62837c5f509f541b621e84ab0d2e11d2835c2e906c541a61f0841ea0cf067c56f485391d2214a832c5091d25418e2fa85e49003240c40048e39202238a282c5010a0a164c2f250618cf6015422c4877916e21da411c90310391f563ea8822819307b4064505f857a0adc1ec5055819e2dea455c8e911551f7e40c861d0fbe2312407d055101d41763518246a0b7083c1245059829a06ba82bc149035d415648a88b8a0a7058c0b48028a0a317d42b6504f8a16144c78d504da0861872100c61303d20464100504b841e1a9412447ed91ea1fb2401c8e91005237e47a88dea0931e4c3d55047920621c2822c6a5048d228648a88a09077242441d50439fd622ea452c8c3114941063ed88a2a07f21dc45b8820a07b17e427e503b90e2240c454503990e2240c46b50378e860f943cf50358d921bfa819c8ef0e513c2634a86ba922718dc3b546c58d8a1e043c18f008d8b3c0c3c28f328d871b0c31b86c4920f3c2479c87871e8523b634d876a8fc3244c35987e111d61caa3ecc9070dca1f64476872c91df244c48a88ea8fbb1f7447750319fc22412817c36b079e0b32816c21104260f62815c19f03b940a63c983f30df61eb2813c6b30e5540963bb87751e65408e3ee87fb024d4086807841aa03f053c0ff48499212212280ec43f088217927f6cfed0e59406e3728286a0330ba480a501787c22f0280ac26d07de0f62809c3870e86106c808c79d201f3fac431500d87720d0a805c2e3068540260b581e4a00f07a40cb81fea00b206c412c9011049400e2118420a003218420d4fff923e3ff620d886b8fbe21aa463c7c9118e18d27fdc7b51ff3246c422c8f110893fde15988eb108324544204ff5829200a27f9c1e904013fc62ab856e9fdf1ca43d08fed91da3fae48489069fd3079c1fc841f03ea3f9e4308fe5922a203a7f1c91d102f230c40b4fe1922a244a7efc41f0847244c48a88608843108c1d684208c43079c30083f903e5187e31085bb0c3d) (ReplayFast.packedGroup 6 0x46de74881211ce546d68c7907b0ad9454e8a2801300e2240c2cc81d721c343848a951b3a08e112a8d8c5a90b6a2c8a8d7cfe503e5468632c86b8a33f1a7423a51959dbe123c76b5145a28a01c405a81d71da9464676f8edd0ef63b9a8c6cedf09323b728a9cf611ed21dec7b15109a2124452846c4db2119451603880b503a6438447a8519231e41ec34986bf0cda15b2880c3230ad543fe26d8446a1cf19cc22c50e19dba1e1c76f50b18292240a83dc5d30bb6145a80dcedd09023b627b8c60d1fe520a607d882904713dbe28c8f6d8582245634f8244921324247b884791edd242624684811ed9241e01e844a920706c40da84111203184c7f948fd8d4a11d247ac69708e923c6843860b231923a60df914491a701ac88045658d361592468c3e721cd233e1f3901a8d8b1b1448344ef887613ba466c0792341232e021919e918701bc8ca48c18d261afa45bc6690d7922d609790e0916710d487f48af80da454a456c77521610226102808881db1e4c076489f8c0641ea0fac1e703e9088e1028222843b081410e4221840a0882222c4330889111e219844683e7079c0f941f183ce07c211ec2070479118e21a84628473081c11c4465886a1192436c4932321206643688188ffb21b43fe485991862162449c8c31181217e46188928fa7217c3e947f990be1fe23f8c85f0fe11fa642f87e88fa322dc3e84883916e220a405c8b710151fbe45b87ee912323c4448488791e2221a41ac8f110691fee47887fa8d2323f4348484b91fa212a419c8fd1065215e48488568f9f24243e7488f9212223a42dc91510b5213648a884c908f23a442342e791d20b9a41bc8f5106d09ae47a826a913723d444d47eb92061faa3e3c9010f8d1a4646986908c6b234431a489d919e18d2445c8cd0c69222646586348b8f22d42e3485b915a171a42cc8b30b8d215e45785c68aab227c2aa4847913a1552263c88b098d20de44484c6877721641dd47d790b60eea3e7c85707750b9e42382e684d720dc13540418fae0102006c7cf00191f1e3e3800c8fa31f4400647d38fa60032899c06722654456036911486d310f41b4512f891244ba871c20d21c5087e330821ea17701b485d47ab8f261eaa842c25921090b2603c82c882a307ac0a84277842209da122c20f0489090e107824284630834118422f841a08ba115c20d045508b6106822c8483083c12046d38f2e1b4a3d4c7930f511e9e3c987a688eb10f423a42f384260bca114c20d045107f60f481fc840707a410141fb83d207ea3d6c7930f59116621d8458a0bb01f482e45998d421662836c07d20d944c61089130a27701e489d504b8102412a830c43b20c140a62fc902889df13bc22c51ad879e0f241b151ab8ebe28ea8d4c0290c8a09128d3c049097146962ab859a9ddb04cc77651a3831e00a28d0c1330165467e09c80aea33b03f4014519b86260f628ccc073041e0afc122519789a217928cac133015d22c624988b0a32702f407d5191807a22c28c7c5c9231b173428b5019881e40628c5c073224120be42f882ea31310bc1d5514384a6450a8c3c34507b1461626484faa3071a6c3b450a5a14a1ae23e4c6810f913a662ff8e98a0bb083c1af905ca207440c35c51818bb616928bfc2a301f545f610783510d46090a8bdc61322f3132428a4247841e091c1229177868a417a890c20f224145ae21a916a8acb44143b445618aca1582225c433089508ee103823aa287081c3419142a2631b348985175869e0ea28b9c68110f5092603e820f06be09228b8c68108c13aa61078ea8a2df00bc0e3809aa2db0444014516b8b02118a458c4330cb2112a451c5870b8e228c47e88b09d530d3c75451218d4644828b4c6cb0bc9236e3f488db0d71459e853809aa2c705140df818aa26b07648b145978b2e44d2288c5110bc9166621e807f0b3211d28b2c5f50add002e00580fa8a3b13242f245198a32175428e47f392021fca473c8f511cd458e02280b4a2c302ec07d4855922a21541dd44ff8bea13fa8afc6410d79457614c8140a2b71cd43b45159a29a44ca8abd155012d0276334809c8c6718cc23051558fd2217c442845f886a117a8a9c335222944460369111222945461078ea88aeb074c05a45718ae2172c2ba409f80da027a888d111105d453e335909ca29b03ec3fb887ea29719ac8a4c6950d7944962ed85d50b3521c6438890300da44928a3c699225312d48945145807a0514225818b10de20164808804a2870cd411d468b85461c5204fc68b2212027a889c0612226026a8a0c4c90a35027e103809ea27f1b1c378513d8aee1db289dc2bf20e544e63228647005144268848882a26f008400980e4a26b16442f251338d0e1182898c2b9051e030c13b512f80c21a2a1aec35706ba0f621a6c34d07b1232648188c90c6944b61078246a2571a5c25391298cda1b02893d0a7012d449643e90baa247444c04b50bf840e017c04fc68d217d0276364870080030274000809ea2430d44123511b8866446a88fc27507b1429e8538870a23b00cc2d1511b8066112a88cc2070d1a0cf411d51178d321af288ac2070d1e08ea836c69920d9444e3f4911190be221485d468b886a1a2c2bf8462a21f0b04839510d8aae169214cc299051a0f62885d04710f9442645b882ca20f1a6c47691058c921c6a27ac29d09ea)) (q (ReplayFast.packedGroup 6 0x26a633f89a8a41319b425884eea3cf015487f44ef809e13ba288c66d23cd14362868510a40f19bc902c31b045d480e3338448a15b1a24016811f2159454e3339152a40312c435f51ff85d20d928fec13705b147ee23b86c290f721ec04d51f98d1208e28fbc9450fc547d634b84a721f547ce0408246a3e31a2402f8123215b0aac04c90ad047147b68f6809aa3df04f416f51eda3661f928f5d1e9048e18dc117822d061a0a2c82f83d9069609028f4c293062a08a28f3c4a708b147963528244a3c70a2c1ec51e18586109416e51df805a047c8eec05b2266427c04b51db80e602d281cc44920721ae217fc03d05fe08828ecc679045d475e174840f06c9474633784af239f1a5c36051cd82d63fc28e3c19302a1470e03881d7016946e6023807321fd4676337822ca323155c866518d8ba618a28c5c03f0cce112c17f88790faa08828c4c03f0cce46ca8b5c21d228b251440d49a7934e1ae28a1c55b02a1440e3339091207e112a87fc6990cde44b4122822f203208b2870c67b045d428e02484b30165416e33d822c9eef01c40eb80ae9ee746cc43e4f6f808e08a27b3c7d3110a1192772c60f22813b8603980ae9db3183c2cd4ed780ea12bc0594ebb8c2607fa753c049096a02ca6afc03f089533e6341825504710be63f287e3104620941109091047208ec1f182f904ce0ff43e78aa3909e0d0a502c6150f85245602f825522dd111e01e84469203422c26485c90a290b2e165869f20b522660a4919d21ad225e1658914852301ac8b540c185221b3406045398072136c29c46338c36215c45d45398a72226444b9047212a18ca478c2e9064d15e62b4832882eb174c2ed851a801b00340ba918b1dce15e476e87771dca234e33591168af315e476e41759db2116c76a8edd0f0a1dfc0ba48338bb2178c28b4831a21644ca3e5c45b0a3110ae32086fc86330c6421583aa8afb1a8c8ad40c1818209da2bccedf239e1dec8c58ee68a6f16d42d48b3289af103448044d58d2622da006ce911da63b7400684771db63b6485d887d208e281425a84d502723b5c739803921fd135629b800d08ee3b6485d887d208e281425a84af19f23d9c26a8ed71d76473426b8ea70af23b9c34a8edb0d7a1954334844509b23b822bcc7771dca3ba418f918889af1a3c21a8065040e05140df84d689ab33e400684b5095e1a9c23b808509aa3b5a29bcedd001a02b40dd84771db242ec43e868f086a01941038a05096a12bc35380851ee6075c0ec8ed709aa3a9c75d91cd028a135e01e87cb01e2234a26ac36d09aa16a47b7883289ab3b6c29b8f7709ae1354131883111e216042be85791abe216a478c8f115453dce0068a05095e3d9e7b38ed50f0a05d27b3c77f0eee3d9c8a785189db3003450284af1db128165028edc952b476429c4a059ee62a54006844309723b7c3c0877b1dce28147724f778c6229927b9c45b1dbe1dec3c0817582ea146254aced7001a12a47b9877b0f022a547bb4537a176428c29b4cf980e233e2547c42f05b9298e21782de9067298c54782631066219421041759dce05d4772508d868e06d27bac06922853dbe2178ee89dc70c7c2b54cf9a37202ba0c2c0f103092c8e2f7856c952b3dd40ba8518940b1a848ad49a988c21c8488149a791aa251684a90ba801b003403988fd1edd24260b281508fef00e484641758e6a460a006c6c3001903ee81c8444801b3a44769914512122a5400680b7023a05d407d81391db2251403190bb10fe1fdc4d489a701f126a654a8edf02f61acc67c49459646160476e4175a28a3aea006ca951212451476d8075233e02dc05a811d005601240218045001903ee8709195231900368df8ebb00c603ec4a28c15135205d400689a7817a39ca4a2c0631dbe3b4c0b9817b1ce63b5c1038a05017a269a07dc063128a3b4c7398ee323a202f415587f501f5463656f8c4902f62f72870cadf189205f461e501b809219b422c4a959db6406c03a88f5231924268c8890921c2451409c8edb11e22a548e68cf70a6a33e28cac41103f5464603a88f523213da63ae8f6892133b6c8e1919512123b6a8e0c073016546ee34a915a934f46ec846400d81f2269c3fb800ca1c3438474851b7a216118a8dac5db09f117562ea8628a1c343848e491c1231e41ec8e3866b0ad544460398f6ca1c346d40ec8edb236e43848e091d7228a146454a8ed501423db48888ed2a36b470487091b4a3b3226c43950e1a382451403a836911fa47640ec90e0a3b33aec76e80631dbe3a9c76b8e731da621b40a28035086602f410391baa3af24248cac07511ea46528e0ce91238219b48e3d1c9238d474e22c86770add47068c891c103b2474a8eac60d03f9474e76d91b72386451454a80a10a32474c7b68ed2a3a73b6421a90bb10fa474603282071d4e39cc75d8145006a02f43e551c1a32247040398f6e952b2a548e6ced91dba160475d51c1a322470c8a28ed31daa44468e691c122223b628e7cedf0f0e3b528e6c3351d7546461b49190a39301d447a51c3a39201d48e191cb8a3244a63499128a393470c47a866d238f230428c51c5899a03228e1d18d1db540be207902ea383094c76f51bf8c2607f28ded047088d454e26d84488c6718cc224514580e2454c47a9144a3771f1c43751b98026240a8a9d153228b451402480452369) (ReplayFast.packedGroup 6 0x7a415f811aa64f074c05751cf89aa0b326aec29d01c90a7e33a829f045900366ae800d264635aa006c00d1ade092c8e7532583d607b44fa89f70051423e847825904a6364a847cd97049e369a6aec00d1ade35f412c91ce801b35740069121211e4c8e3349116801b00340eb85d90bbe4c949938669095e4c8c8e45325a64e1b0c25b93249abb01bc03980751aba4c9e98f91cfa63635a26aec5d90bc6135428f400da63600340f581e91aba01c40d881af06a60d3c6b491cf263d4c6e0239350a39f1b0c2ec85df095e166a89cc6690e0119ce33491ce801b00340228049262500360b885e30ba219cc9a888c326a602d446580af22724d5400684f926361c0416886bd2272091498f8d68a63707ac0f6931a801b17642ef84b5264e12a42ce820f263e00329aac1eb03da192c3268028a6a701d4461867310654c7e6b5824f1af919ce33985d10bbe4c7a9a8c29725994d3e853916ea41b19e4906534d90de0a8c4128238a69719bc35f53499182147a802d0052121118623f8460a68f012c072413b82764d1602180b2a15342a484853438bc617440f680eb01ca013c27b53418d2e1af299ac2bf00f23db499a533f849a026299ed20d045e4cee18d856e90530aac3448828a673181c0fa53378cae095435c53358bc617648f28514a667093c76d53319fce1072997c497093e377a8f2c08123c9482e24e865b04b6482a41ec83d10cd4cb630392931fc641fa995c6690d7d4ca60e1858124614c6e31e863f005119ce339804909664c6a993c1eb03da10ec0248028a64b178c2ec84d50a29499e3039266a6473c242cf532183da07a42a2811a88c7018423150af8d9242ba98fc56d1dc707ac2e885df1dc605ba98ec673263713b422c531780c2095c98b531984a24c5e0e5809aa27307ac0f69138a37b02648de87e4a6234c4410f5315809201142b653138ba2177c2b6531190421f9c043530f8962145297ac60125e94c361fc841c81db17dc1f880eca6170c7411553098ce619c42b546cf8f2e1b3c2f25307834606a4014474f8aae15b23a4c7490e9e194a982c5ff254a203430d5303811e04aa980c4110c2206ac0ff52ff8822065c0fd52fd8c2206640fe52fb8c2206640ff5089a11213da97cc80f0c3d4bde30f81270ffb1ff446252f583ea0a26407861a850b0a241d88284a5e73f847f2840725a607d438380ef0a3d460630791810a3d4ad62ab860f08ce43cc2ce90f58eae05c487a490d881a1f0a485c8630835212e1ef92b486131d0c1f386e50f3a242c486884b107a0c22978c41b25df108c3d9454d8a9a4a32965c5f325954bb63518242a5d717ac81b52e984ce2342973c55d02a14b9610b838b0d6610bc7b152e3808a02ca970c3ed0f7248d296fc3ed20914b761f4839f08614b6e03c82409fab1acc7ea52d98b3223f41b152d78a8e411296ac71125a7101c30387b4a5a3134406452cf8a5240ca966c67504594b2e3dc9048a20b190c88252c98bda1e82963c3e908614b163c692570f654b0e03e8240a58319d411552518bde4942184c21705060ee418452bf8e221ec295ec267120a2434420883d0fba0abc141824f0e4d4aee34d871aa57308ac33c86750f594ade36a92b584ce0a1a833c5ed20cd4ace26484f688e711cc28c529b89a24a6a11fc23f21b14ac61fd92858c064a12957c75d255b0fec3d952ab86c20d8c0cf8564a55322942c552a79fc24a962ff9252a54715342f88628a53b037494e52a18706106a94fc7110f694a7606b8028a5370404064529985d20caa94bd0210f3d4a563ab817106cd4a4e3039252a523106c947d00f0f414a363de862e90bf217c270528b90a2204a944c69f04854a1e3af87b324ae1e2a47fc86b11fd4a163ae87b2a507241481b52818d661cb293fc5570b3949f611a8340a4f71d7c66852798b960cc293bc16b065549d62f78330a4e71c4481952718c1618aa316c60b0a8e17bc316526f921e224c30c526d8ebe0d0a819d0330f6949ae30690068faf0b8c11a87d7108a0aba927c413249d49a62d4861ea4cf101c3d992659fc607d2931c91724c33fac81b525f8ebe3f7292ec6ed17a9496e818879ea4b31e3492bc7db123149563b187b2a4a710043af87b2a4a31824315524f820e3dc2926c5ef0c55492e34c8242a4931f6c48548a5914a247242fc85f121d491e33c822aa48b242c3ed87909123243444884e4a48715bc2b5924180a6439a91fc051045148f604a8e66a47705c43ab8364a47319bc1155237845608a431b800f048948d6204839d086148ce2079187059948c602f84890d1e026c84f8462a45f074c86b522d808e08b2915d1c9095e067c05a51c9895e47227fac0771fe948a63478238859701e41654cf98cb600c43f287e310462094044822119f20f8c1339228810f026c0438000a4531a0c02f8cf904760b8c1fe82b3108a1f5a438c52d10e1459e01981cb0b47459c2d152278cde1af2458c02f22de429c4585225823a4282911c03323d9225e03c8896a44319bc84e521f89921162279c04f09e61162909c02f24254876026822ca437109c1ec487190e2112240ec81d0441481e0289206a433199c6af52178c223fca90ac00f045d484e24a844aa423014433c8325045d483e019809aa3fb0afc8fe520d863a08ba905c02d0cfe049446dc72111b60262277c4a509dd))) (q (q (ReplayFast.packedGroup 6 0x302a9c3c3290656014411653858dca32129c1c5ed17894e0626786d2a6ff30949648c1aa6fb0bac01453378bea113499b856aa6f705ac9b453798bb614529bbc27305994d0e2e885e3268613ea9bac04d23393a467488e9f04b6093c714936f1d250bb617683d8a6e703d40fa533385da0cba40fc8df103d3e1e9998f86a3c70fbc18691e2a6e31b8c7a6536f80e609029b6c3b9055d4dae22684f68187030c13b5369889a15c29b3c30d07b14d96329844d26c715642b5502187ea40829b0c3f903e94d7e29e9080a6bb14f48c248d187c2419c4688911076a4d66435841ea6af10441ec5353830618140f94fed8dc614b47f692c8a68321ac81f53378bb613da964c6e325914cd63598f46a65f0e3c21053258dca3d3298ec60f0a354c660679302a4e7101493948718a6621c2943c401250d1f2623c87c88a7311e429c430588fa0c120adc03b02b5365e25b8d969053019441453178d064cda989c05f26314c462449316a61f00dc98848b1892622c28f9c6a523e5456603391589353120c4d450ad80ca42b294fc405253d1186030846086130e2c1844087805a021a48ac49f122948063369200a2a700dc8a95103807e440a846c14d211913d602784f4a36316c48d848478872211a2aac4390aa90b9e10582e684d708241354837886e20da263c437098d46de30391b6a2ff10048bf51218c16448277ec60b1df937162f88dc49b4701d46d15203807e480a914c06d24514c2e33c930aa23b125488e522f80e248ba45ac04b116922ce03588b2a02710347b84fd187c2404a7c9cfd10eea1df43bd8f92a17b184c85e505b80aa416a965c3ed259523f604088fca1c701548715255880e3f947f091f4a3fb103497d51f58c0e46dc0f9875702e2167a8f6c5e90a5218728dec60d0c5546de20387b2a3670fc40b58751065545fe3019254a24f180c1fd875d25de40fa890c4c90a7e146a87ec6071fca3f840f983390f6542f62098119040542962ff861aa09b18042d481830b1618842de8288a07f0e4c210501b8356465277ec5f10a7e189a771cefd03e50cee7f087b50f62171419d88549c3b0ddc2104e1b8c0a05ec0f94e1182120502705c5ab0c3d38063098df582123fca6f6c61b1bc720343d94dc9832e10441b04dc5899214fc27d4dbf8df61eaa6ddc7df03e9112e2f4861c860b00cc32c91ed0d0200cc32c85af236e112a0adc30502b5368e256813a8a3b472430784af203617d42ab851c9b3717d426491909b2f1a6435f4d939a76047c6a34d61807e46ca6a9d0a50471353629e87049a97141c1664d359b02012c6ae4d238cce00fc6914d31806646f2696c01f2179348e224903f21213456258931c85ff0bfc0e290fd10410bfe33382fe9a2719642244d0d894a4c7266dc4a5053d13b682687a0853f13b4830400d809a0a7a005cd81001a002a4fac7a307ab10bc3de400d87aa4c8c6868da319b6176445b869713ea1c1c2f18515264634340068d130d8610bc2a187c29a1b19a414b93511a32013445b86410e02424c685c53d0d85336e334914893eb135499183d50cd236d46dd8e011c3a094414b8dcf26161ddc70d43d58cd2445c00686691a960f546868d0b1a4606fc68a85d907960f442ef91490b3e0dac69a833d0b06077458843d5801a352c6868d151a4619a41ea85d907960f442ef8d4f1a2645242cf836b1a6a0cf42c18cdb13ea4c9426a8d2d0e22324c08b82cc93eb27d44fb800d0cd2452469a81ed001e34c418f9053074d352e0068d4d1a96344c6a7c05126a1352e33481eb0bb2177c0f4914903aa352c771800f03624d042cd4d4b801a19a46a54d4d801a19a49898d4ba29234d469885e30bb247d436184d5261d346602a9350801736040058675052e3464985935100aa350e02885708017002c9af4d3fa66a01e469f4d2780f24d4a005c00d1b5e349c005800f00f2352c6a6811d023e35746a14d4d9a3200346d78d4d1ac2349c6fe800b010237b42c084891b3600c40e1805d22ad002e68c800d1b5e35346b08d271b3600c46fe81c300ba17642ef91211c22167c6a7800b0fc6025c23b848911fa37b2005c5830386017484a87f3100a44bc6f691e522a20a8c15f83331a96002c0c54d4f801a36bc693811d26a6352c08f81231a8637d414e84f101d535360f585d90bbe07a403e905d069e3aa42cd81b89a7f04dc9a94d2784b635a268cc00d1a7e34649ab93609a3334649ac8d269a7f00346c99351052e0144026800f005601547b68d9723fa343c0068d931a9a353c02d8d3f1bfa37246a18de3092a072c05e811f012e47743f18ded0fe645fc8f24d3f80b64cbc12e8d531a7e36fc6e281c710da047c8934d979b26003c7b6935c9b27365c6938d1504a634626a7cdcf04ba382a6a6cd4f04ba3532689cd931a2634541258d189abb07b46ae4dbb9b6a09346cf4da39b4609346dd515f8cd2457c89c535d8bb2178c99a851a9b5f36bc9ae8d269acf012c0a04d4b9a9e096c6a54d619ace096c6b0535f801a343a9adc42f1b1d369e6b7825d1af9365e9ad935e9b27365c12b82511b25365e6d3824d1b2d4d866e4825b1b2d4d5e12e93569b5f4d846d7824d1b354d8612a825b1b254d7e6e482551b4d4d7668a824f1a254d6e12e82511b5d4d6612c825d1a254d5e69382571b354d560cf81dea6571a64995535383da) (ReplayFast.packedGroup 6 0x32a407a823506fe4eaa654c33319520dfca16c75f0d663c2ca0d8f02a793181c20382e906c651843ab81712791506e34a942d0ed54ece11a93b29d1f3a3ca32840b283551c63ab9078a8cb5194a0d546f8eba499aa36c4690a315196747842528c951ae5c59415169d51967478409081a510ca19842728c951a611a8ef89d1f3a3ca0d5467880e181c9e392d2a8cb0dfc7864e8f859e3a3aa31c75d19b151861748360a8bf07fc03b8ff2a8bb3f848bf545b808602baa2cd0dd03f5515e2e485cd0a3d514e35e83ef28a55156264851ea7df01c40d753c5844e45229c7c4671d23183c28a4e8f9d1e4f148f2917d27de0fbc08e938f1932311c74882e907360d3c58d808f28aa390471b8d0f1a2238b42c283d919d64c0460782c901ea38a2a2ac11d19323aec607944b01ea1efc7514e91988e3264119811d04824b6c03e81fb181e03d46a4941923c63a429c7c399085e090c12092db0d3201f40fd8ea31e8e50cc359938e9c9b393472a53c59d1e51541cc93c4a7b7183c9ed545596ca3a3c9f78bb3085e363c2178ef91b22478c774824f049a3d1c72186c3096e12d42578f311e323c94333803f10e232a411a8cdca8a7089c3358328a873376470a82591b49369e6d38d0ea83f0ba4a1c941ea8a31a8c03c8244a87307a417483ef032e069c9f5907321e20a2c1ec8d111ae209746bf4e279c4e2bec64a808f06fa38ca713d4391c4e4e3c07a8ad30e220df47834e279c4e4eac19c8ea09ad707b46b58d8502360aac6a3544f986e3164a0a8be2a0b3047482c8c9518162c4c07a808f072a3a54719944b80de512c0575059823a0dfca248eeb046a2bec04781791c663af4038905927d5513603780b32897004408d5449a8162ffaa23c533288b1ac4395543da87a510ea1c8c94a87b0474a1e8afb17fe023c1be81791d7a38cca20d0f900e202baa1ed43d07fa3bac1be8b37280a2b4aa1fc24d1da950f611a9438a8771814203917f03064f1aa1cccdd282a302a6b6d43705160f6468882511ad950dea1b825704a23b4aa1bce31049638baa1ad43504a6094471e54359de609747185433986e316461f8be307fa5012a18c405250950be34a876f285b18ec35e542ba75a4f72a14c08f072a38caa13c5330251509617583d89d1f506c1f78e8d8f7610c2713ce271d1a0974747540b846a502a9f5c3ef00e24fac0575423832e507c6e453dd8c2607fc9ee8ff2a8430964769541f86ca1a8c122807903f550761f78ee127d708949f5541ba7de2ecaa0ccd271a8d505e3af8f56a82b100ca024ce78dc6339aa09c7570f6d50462048430a76703d49b98711276620529d7c3ef07b24ebc0b390c0a81f35bc74a83d900ee420aa06c0732259502e1bf8eeaa81310341f78430a80f006407354058e224dcc7f192d2a7df105c9f7540385c20cbaa00cca1046a33529ffc603253d4ff60bc8342a7f705c40ff53f98c0e41fa9fbc5ed09ba1e829fad07b0b394fce976904b048201f42d04e4d9c9a093c73553f187ea0de420e53ef823a1f046c78d9127de406416e53efa3ea1f049d083a91e194fb69808b30a7d701141934b25811e024c592537fa6fe337a9f4c3e10f3d1dc63b88d90a7cf047416f51f5a7a647d29f2c3df16f14f8e2fb87aca7c31f0c78652bf8ebe4afa153c2a70f614f7e30788fca3eb47d45e9535587364d529eec18f21b911ce38c8029022e11ca9c0c27527014f6e9bc859c909720f442553d988ce12ea9ebc39116c94f561cd91b385d246ca9e9c7c301d94f4636a87a30506085419453918bee0fc49c84e9387de3a4a9e7c75126d1492e13282ac9d270a843d1832c9d233a449258e92a79b0f2415053cb8ea240a29c8c7510f594dfe62d8235195547d69c887990f7e0e6c9e2937f06da0f841fd841d10c23f847f2928519b20804307855723ea302a9bfc36d07c20fec20e88611fc245fc4318feb1b1e4a4c1008c1f1b22366c9bf53c5823a0b729d8c75f174d057e13983d882b3119c28c400582be00140ac5391a7220f841fd93b105d24f1420f53c9a36e4f1e7f181f2a78b103c4308fe51fc24e745a78607247746dc91d81f2a7634ec49c853c38b96176c27e53b187f60f8420f88611fc22e9c8bf8bcb2762181c9de8b4ea7630fec1f0841f10c23f849d853c1872210829dfc21326f93ff61fd8ffca77b066485e53bb9b1e364480c53b1a4a62e9a9c8cb8b27624e429dcc79704e20f629d8c3f707c2107c4308fe51fc24eec9d893b8a7770ba42088dc9032e0d943ab86a30f6617ec101811504894dce303937286770cec1575391974e1e643df93909ffb241448890fd1ff94ee699c8b4ea34706548d153b780de02ca9dac6e504ce0a0a9d9c84505694e3e9c78ca8a7632d3c07a8b8aa75f0fbc1ec8327044a4302811d0231029437608a90dc868307940ef807101650a9e1dc82a7068145b620181f4822f045c8b6411383d60bac80a410d822604329d6c22502ce0cb29d4c37d27514eae74a92db1dd54ea611a8eeaa74f05ac193539f87224e7a9d2c73d0f3d4e8e03e8244a7430e4c1bd8b12a73f0dec61f539d832e42f29b5c5f526d54e6e7f3841ea7330fe41c993311c354e5e196905b0ae14e561fb83f917fd4e4e0b5832ca7230dec786538f81ea30929c6cb3103062b4a9c5c3cf07820ca2086c10d00514e265898cd902f6)) (q (ReplayFast.packedGroup 6 0x184c2fc84c90bca407481486fb0ab6157ca6b903ca9b3010c07354d781c6036ca279458a9ab18dc38d54d382fa52aa1b2c2ef06c90a9e3af82a6a9a31b5439442b5856a2182a67c3fb295d53364308fe1250953167f28fe126724b4c07794c4a9970e1c1c68b1aa9930fec3038fe9083e03bc4308fe51fc207cc8db92d3298f05c43ab8707205d531638382cca9871b5439e87aca9834bfc57147358e6a1daaa5fc6970ca552f66598393161152ee7f0929ea97303bc80d54b78daa1b9c3d58bc4a96b10142008c94a9673644a58cd8f1b35393e7278b8aa95f0e1c20e45598ab6156417954ad84660abaa55c4010ec6431c8bf54a987f2107aa51c66f045d0ad67f2933885630ad41da82b0a937057c5cc54998cd61af43218754a903067ca1ec60f20f14d4e17189171232212442887db06160d0c0df878ca3eb0ffc9a951b38c6e1d52870c05521c1434633587549fc73f8c658838319993f8e1b8837719653a0e009801b015d35b6256859c936335b4781415fa3ea26c408e815f07320b7a0afc11d13620b7c4d88fe323ea0ba40af8c258bf227263a894a282bf3f8c1f8943d23ea103c21891b3023a26c43c982e902be4344a4c8d3b04022724816911f07b2417c15d8363184a3a0ca4085f7294552063d187491d021a5438e8e7ea3673f8c8d991f482bf520407281ed02bd5206026804b064d47d6a1e820123e9518e3af9462a3eb47d45a793b1880e181c5d38abf2762520290ec4bb098611a435e51f5a3ea3f8c1f8879313620e7c90e949b0bf21eb4a5183d105d605ac6cd832d26a2011c00781b903b5526e1cf89b12936526290ec7511fc5057e0af921ca94f0f7c14154a58a3e119c2a853c995a6023c5f14c25a7923092a51c3f1270e1eb24e4c94b072a27229a3c32b00a20ca290ed34724393e8e3b68fa2a943009400b80e4a93f181c20381f2a1fb101c87e549d8086470299cc4072671526e5b2837f174d3f8ea1e82011fc5414622b816d20a1525e2fa84fd0bb615ca7f1cfe329355236a158047064d3f8e1f4943d08163f8c1cc8e8c9fc752346138cdf07fe525c1cf8b390c0e4fe43af8fe2a91b526c1f4948d073250f42078e8ca93726c49f35499823a03ac8688e76a92f50f4a4ac3e908163a32749ce930599524e3818f4ca3eb47d45d94e5584a63952a48c6ed1a01523e2de858a88330fd420c548d93622e9c5a783ff0ebe181c9499267122e24747f080ef1fd6205c0f981831796183c5bc948d20ce119c6a68bc4a91b23ac5e88b65177a1b9435a85330e594fd630793f4a91705f40bc8c1ea913155ca43c44d20a1521633886fea9073ffc3da52d184e64b42a40d3f91fc73f8c3d9547f8fba1c9aa3ec4cf23214a2e945833ea8570c9ca15822ca8f74cb463954798cea1bfaa3bc7630f6d447e3cb911e91e720fc47954758e2e1c6432954738aae17d4226856aa8cb190437f54538e0e4b4aa27c1a7034200a2176c79505d94d7e264935e9c6338f4718824f1c5d4eb69d68afaa1a343445bc5449957e023c5b2543f9636023c623543d9362047416c484b909650ca452c8a50b0d50d62ae85e4a8670f7c20f4e178dca1c4470b521da8564874193523b8c0e101c7f28fe1247550ae19386790655507e3ab85a4a83b01fc0da535785d24d5a9c3c3290cea4e1aa0cc91d102e386aa07c7931b350cee2028841067550260d59460a80f0fec20f53eb80ee06ba0e8c395011e0742153c3fd1fc221341538854a7bb01bc05753c5a01e107a9dcc4d924054ebe202871105654eb60478c36a75710347f953a18a6604aa95fc6b10e594a261ca81ce9ca3184c8034e4f969e50545e84e459c9e391412c8e50a49717742e7856c9d1f50d47198eeb04aa3c0a4d8c9b127a63a3a82cc5511e613b8e3028ee29e0f010ca034e93a2a2147a713d3a11ad6311a6b6c24f1dd508fe0cd823e99530ff495f49b193623a3c21780ec93630b3c4d88e8f0f260fbc6548c3715c6101462c940517c607a42068d6d05d20f641458751065135b661b8c590e2230fc3af83811e16441c7834d3f881a10c2654c9b11d1e1e4c1f7811d1a7e07a42068e271d2632a4174941f07b235b4775828b287e38ca654cd6b195238cc0478b13166e08d438894331dd53a4e75d93eb00e20f3ca2d80af044a01147494ca999523252713d4091a7d35ae1bf8395162534fe4d88e8f0f260fbc08e8d6b084e389c1749059283a5124878828b052a0f6469f8d931a1d416617483ef023a0d8ca3093eb20b235bca078e330532047c73b5059a86e4f14a1a4e27a87a08cc121928925da4b6c120936f0d3201f47134d6b87de10c474789b1078e102482c904b25124b6c9b7944921e20a5ca2b92de93f31a7c38d49b19d1e04744d8840d13f227243c983ef03d240b49ee8751275927e63c983ef03d240b497d8d6b249627e464a8cdd19b21db438886b30eba3d147a7914f2855492e174941f1b9135ae97d83330eda1d7c1bf8f0a93634eaca2984272886513c1748e8f0f260fbc08e924b13622ffc6128d6b0e221acca248f411afa1a7c955d3b90e3535ae17494612556066c0c88d6b275d492e1748e8f0f260fbc08e8407279208cc5c580f526e6506440a83d9108a492aa29d3ab07de48d4a2154498d32514a9d5c33327562ffc5f18c250e2251241bf9433a5123c1a9d5c3332866) (q (ReplayFast.packedGroup 6 0x50caa85d0430f3d3b363b08eccaa131d7c5d25507a60a2d12a82d305147537b62ff8decaa0717e427b55019eb24c32a7fc2490b3553f62018288a38f156c8e341f18c021f7c0f84ce18b623382a7dc0df005124261758908a9ef17ac5b454dd8cea48b28e3c2eb238d526e18d949aa9b705ac0ee54cb8bd617a45e449b193623b528c5ceab1db63c448c58efe864b416c2b683250ad54d9e008800f02353e061f085a9179d3d8e76a827f1e093d6e0b380569eb30f7c1f08b7c9c533a5477f81211ced38967148e251cf6047c71c4829817a093c4144e258242048c7124e7180ea395e02380b2901f203c0f94e299d3639c40928e288513180414481f29c93033c5a54e47862a4d9a722ce491cae391c127825b1c89395e724825d04a63912723ce4704aa3d62724ce491cae092c12b8e449caf3e041268e569c933d8c7ad82511c9153260b3816121b952f62da85b115bd16462c8850ca97706642ce54b78bd64fa2a5ac557232214042ce549ba0c2526618e8570a6fb40b49be83d8a91f224c30e548ba01e10829e2c3e1278a4fa2a3fc60107f236eaa35c40325e92fde1fb906928662fdaa25c5db0a3d51261c7837914b5510e449861ea87f16d43c744a18b66024429884a0a82f042497e53fd82124bfa9fcc4c901c2150483752bf8a4a4afa9f5c3fb1fff3ffc94253c9882238029d6c4031c354e3676a92391e054db6a479036908751fc48d47d788020f8c3eb4839a7f220544228711046a4db4421428385062e623d3d05b258243b427f42838f4e0b4c16a8df517a22d3c5c58b7916ca181c133821707c64e345e983ed296e0a0ca5d8838a71b2d941848b789087101c0bc88428f4f001c5328aa5150a4e341678a75042e4eb43d38aa6a75b2a14532830914e94e360038aa514fe1c4453286b31e8e3d44869d09d0d26434a9c4d29f20624b22945c40127f937d6309840d1be9210e94593f88f6f1c4430381e705c61004a638267122e204442187b703e60cf41575373a0621e82941c35720bd49f693e93888cf319e43aa42ff80660bfa696c2c906b933be3878d2d0ca5006e00d93ea99cf33bc6738cf0a4fb522c9c64fe39fc630fc61d836f188d05361ac814ca4af532ca5e523383ae07fa877c047015d006e010801b02353fb626a84fe9d77092c76d4d2d9a5a009408d414d829a393e39c82f29a7f08d41bf936d24f9344e120936f00fa076a2e2c5c525052c967ff917e9637495c3c748cb8c264fea459c19d00de078a1a4c20105b1001e003949a85331acc7f640079166232ca7b815f023a0b74136829907e62c6c78683a31e1a0a8c6c881bb1b1e0ccc20783d9068e0d241a28ecb1eae3be4034868d047a20ac4048bb307ba53243ae80068533232c69f8bd10532363c5d983fb07ba107c4318feb164a2f149648bd2964b36445a78ba72876537214cd4f7119634fc08e82dd17a22c941b6826d1b222d946c7840f169e101c3038bb307ba107ca648fe910ce08cc16082bf068a20d47a8923305320a6c7438f4d023e1c741304b2596ca0e2c7864b1b87162d92459c11d1196363ca7b815f16ca364416e826d16363c341d08d3f081e2f4445983d905320a6c7a68b2507e6344c5e986e31789344e2fa935c964b047405b8b251c8522ce0af83a106660a8c08e8347068a0d247658ef91eae01a4346823d104e20b482388831c9e390c05b8d1308ee14b44598f31095a3c92727d43f27920f74a644d13816e11dc4598f2500ea12a425780af1e323d1c0158d129a7f232c08e820105b92c6e1c183891635232ea7b82cf29ee0fac4658e4f081a505c21848cba9ee43bc5e88dbf07d60b3c69f88cb1c864f24a0a93ac91972d9408e80b72896232c7518e8702421acc79884b71e8d34fe0af840d1a7e0e9c9808ebb06a6536c5e550efa9ee0b3c8778bd129ee0faca21839d296a4dcca0bc39d081a47f4a0b8cd90eda536aa21cb65086248d4786840d06e2510a877d4f7059e2f44a358b6529ee0fac0af811d081a10c487794491c8543be1d38ebb069e3ddc77c8045008e43bc774824f29314ece2068eba831b10040c6537396ca2e2c5d393b3169d3c1e202937291973c1c46554f998b2085c64550e3a48e4b0487690e3247e525aa7bd4f729355266a4c8f46a9ef047416f8b7917a22d940af821729ee1e9e1f68ee9248e4b043d354f796ca085c0af8ee925824c945e947d78e22099c3eb479d8dca1e72185c3dd061553d607794a4a9e7183c92a54f1835642f2a77c29d05b53256647836f192906a60d4847101051cde1f087a08b8b0f940c4cfe10312171492946a18d421cda9fed3f9102621449fe54c784ce0f8c3e753fd8ebe4ff23cec7430f394ff6171837327f9506620394192509529630794a52639524607794c6a76b20ec3e782fb05050bde37283e71fd60bdc2e087a085ef099c1f3883b0f9e0bdc9da538584020b6a681d3851a0632343738d08a70b52443719384a92352446454dbf87e636faa76c36f266153ae1f983d88e1f008c00e811a8d531c3c354872aa9d316ec93054e786e60d0a2acc5590bc91cee39d855d05e553961b78418a9c7108c949548387f6520aa0bd41725f61db2a70c171217951de2fb9048854f0f74a67418d8c0651da0c4c2e3054d001e0c680070311537e9808cc0a9bb366c5e554db8eba3d5aa6bc1e90f26) (ReplayFast.packedGroup 6 0x416c13c94bf1a52336c6959593227d5696ad08493092e110c23b95a52b1d18d6103872f067a18d4ad3c82f0479569669295a3827e39c2ad0cd7f297f083433794beab3f374c3c08dc6aa631e5c3ca843d2a6145568aa809aab3b1f94acdd0470cb2125c88d46798f2a1e4c33c513d8fc6425489e90b48cf30c7433c516fa3ee45ba884d109216952fe3cb8795087a52faaccc12f2195565e3c18e048133072c0e28d56805b00b40928098ab2b137c22450bfa17e20ac42983370f260e5c20b87bd1c2951e63cb879328f1564e3cb87930e3a34aca3cc29728f1483e24b920e99271d7464949f78eba27daac7d58f1bc2123c6f955919b8e121c6e0558f892612646ee4e239bb21df47115585ab0e56146e3558dab1a11f42438de0ab1b37ac2498ddaab171df43bd8dc6ab131e5c3ca820d087619ec32955878f0e1dec6eb55858efa381a984c3ed2611395e0398e56ab0719dc7f855818a521b8c2764aa195422aa43768a9e95431b9c3728aa0aaff19bc14b822a8de31c7c363827f0de146d68da8572aafb10bc16b4d538d06354aabdce3104b609547694d67808a359a93bc3fb0bd649da159c3f7083e0ec415955798e223a62abbc3f90c024192abac3e70dca13b220cc37b083155ce306840d03fd418e26490628aeb01c40228574aae30ccc4129114a67f00c499f556f852a416a9bac29526e955ae2bb90b4aad3102c96350b58d1e42d2775ced51dd609347195567807e088a977c3fb0c064bbca0344fd8bea13f2a47d48f255953e6a7c8cc2aa3f180430e880d236d4d162ed85cd0ad533d6304927e953333d454c8523153d33d6298852b19e93d76a9993449c973d747258e590496394a7aed51f04ae09447ae551f9eca09347c14de38bfe378a549c52f0a6a2a4a619c6e71865546e2da861ea9a705e41ff8288a6131ee43d44ff18bde3fc28b4d3090dfa1e5c8b4538785c6534a9b2c543210d0ad615a8420a4ef0f848528ded117623147f5886b27d21de420e523d85d20e6c93b48fb91f64fa28ddc3e10dca4a3ca194df18e5234d63ee88be9a17342c51e951f0f26546c30a8d350df61f0c51a80ed1b1e0f7c51c838727d6366c5214d359a1628f4a8f939114720f746f88d352a3614f4ab34fbf91263efa7e1d56d0839342ea8f8d0b2a36291c6f887930a7a366c51f86b10d8635f27dfc5b10c3d342e521875d0b5237c4a8d85bb0a7a291c51f86b11a163efc94f92a5236e28dc51d8a31273a28cc05b923d142d3efea8f951b1be2291c29e8a3f0d621d742d483ed1a6a179c48c891b0fb61f743c4873d1f7b1eb436a872c9a17546c6858df19a6a547c3c9951b0bce3efc51a90290df64acc523844d147e16c43588df11f76366c8dd8a430eba3ef27dfd51b2a3e55ac51e8d3504f255bc36a93651f7e1e4c36a8a4726ca366c521827907da1d7451995690d6603b43a88fc30eda10bc1749386a6cb002c5194fbfaa36547c13c956f2ad628f469a87930bce366c52185a90de60fb43a68921124a3efc3d1875d1f7a1a549b286baaadf547cab58a3d07da34d43c9951b0bce4acc3d69343089a366c51f8a47148616c43ae86b11f7a46ec7dd5567947e16c4ab3556baa360fec69a951f0bce55ac51a90290df61d449598a39089a0f741c38a3f083616c4ab6d44310d155ae69a951f0f26546ca198869112649a45218d771b3555a651c8a3514661e9e3d382171db5559e30f84e7299d558e406861e9a6b34d4ab155658eba290a69ad5670a42547c3c9951b0bce559436a8a470a5e28fc264844d210255a45218d9b1a6a1d3aab4c75d2ad21a4c28c917b01de499c5185569889a12e2ab2c5212a36179c959844d2ac9559eab184692ac9558e290951f2a36179cab19565947e14bc52355639242249422692b30dee1bcc329907d26c5558651e955f87ba0e1c9f5474d8dee1d343d6555d880e4a12a57c3dd295d556e3598f02aab3085c1c5825e90bb099c42e929eaaaf17f42d4861aaaab01e4839458d8eba16328cad4512329554e2028decaaa3090c1208637242944b6114822b001e18dc89653cf82d64f3a182c06106094c460189310a93b04e4a4e53838bd64e0a968c5ef2379044608892d0a7031c5c9c0554f80623b6a17cc03b05f133e612a8cf8a5e7181c979489980ee2262474c43311d141363b0904c89db17ac27652d980fe4b62aa6c40119213a2e2ff8e8b0c35397e72f848f1ccd2b162da8ac4aa974c145d5554987ce1e7aaa3c5eb133946a610791a8a38f05848e355459fc250c2aa1d2a7117155062f48b608af315e4193546b81ea51aaa9fc7a1121e224c852553d87f2386aa9dc07d21ad54e6307851ea2db03d48b655378c1e1672a25c5d3289554d603f8474aa67006400780e4901f203c30e55318d4a194aa97ca5d0726286a82ed05d0b35242e3d08feb07f6242aa96c5ff20c9523ea47891c9bc7378c30e52ed8bfe4ab28cad05d232a4bb2a95c5ff07f60f7c83255298bfe0fec83255278c3e139c210552589be39eaa91c5d70bc21452a90c7871afd547e2f58a48aa3b17ac5e042eb80260bac0b2942a944f16c451349098ab62422513c5b5144d546e2f48a409f53125c7d4535783d24d5aa8cc5ff0c39501e1f09406aa2f0f7ca0355158b622ee2a89c5b1170954462d88b5ea6f34de42d2550f8cd619bc194550d9fce))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c96e83c705aa50aa11ec68d0479370e1f092969b831844a5d4db98ae21d5421d84411b6317dc2b6432b85d20e641954dad85d20e642048360987b10f47928c3d08fa3d1a6d5ca030a52281a497c535125d35d6359943e9acb10147454d639c86093477c4d57a86e3baa6aac52b0c3934de9fd858a9a5f203430c4d1b9a36191431e8d250d7534a62f8853f210d34962a1863093fb08d44fe4d1f819e3a0268dc6c112fa10f421d89dd8a8612e24d9c9b301ea27a24ecc9d9141a1bb44ee49d98dc61b944ec4d1988d23b1268bc6090b39252e2d885b7129533ee20692168d831b0468b848719f611dc322863d08761aec78a4d17887633ec21e8f0e99f71b0423d8493087a30f478f46c1887a3c7423b86450c7a1b0421d8f3308fa3c4a668c43d08823b62407c60107fe203a43dc63d0c8a10f421d887a9887104c7f94c3d88ee2f6a61ac43d087630d478784831e2930d623c848f1e3d2f6e322863d0d752326104820b0f9d21ee2a288538d7a12e2415c3fb08391e0e0cf88ec8efb12dc36147758696461a357c6370c821c02349c073226919f60308031215119ee32d86b88cf30f9c37285eb0f41197632f8c348aff1adc3588be488d311a476085831e4511a62c0857f1d910f368e9856c866f1b24a6a86fc853f0a7c62c86b118950a7e35986b719f502662f99308801311a40048df30d5e5624870829f1b860c746fc87810eee026214fc77f0f0e02666fd86951bed002635790e1053e0c7404c86790012120436183cc80131abc14f809921c20c749089589001212cc25884a50cba1abc25886790132120419b467980121abc870829f24220c7404c853f20c2129425884b32b12548432ecd551b96346c6e095870d4636a448a82550cf10f366ec83378f0e385204cc3370a7e0a7c9088d570d5e438418e8dc72b1219f40049061096612c42528d251bfe37ac04c802f04ba018443d43378902382214fc6af053e19ec3be85cf0bba15ba14fc6af053e12c419b959f1b950cde357829f09620cdc3c18bdb1c090cde6218e0e853f1abc87083c507a60cac0b59061053e346419b958509f600241e6825d15be072cacb43cd8d5e5624351869b0012345c4158d2f04a61c7462643378f261dd46ec429f8d5e43841e283d3065605ac82d829f09f6562433e8009297e1a4c34a8699066e346c6e08dcd1b8e37446eb8da9086a1b1c897820710fa374c32e872f11910cde1e983cd0d2a1a641b1833710a634a461e8adf072e0de41678c44866f175c2ee859b1a2e34dc68f8d25066e15fc6684d298d321a541288dad0efe36e268cce0f1b96310e3c28dfe88d31abc68c84691b051a8630a87ba8cf31f8cab8913c88d31484357958908d252fc62144698a42175c2e786290d5e36ac23495890f261eec6b2869b1c463852234c6af0a4219e4234867b08761e5c2f083d70bae173c10686a1095234946d595871a5111a604285210d5e562433c8dab08d21c7c42984c10d3a35d2429c6930d2a387c701877f1ba111a635785211b5619e423495890cf610ec1068853297e1a4c6b24853810a1e5c2f083d70bae173c26095310d42214c70944698a42358c35380850a421abcac48469098136ae357867b00aa173c2ee933c9aeb1c8c38f8e0c9acb1484a914d638cf21aba6acc5b524ed354e0408f6c9a6704e494d43d58f260f52695c071264d348612a805f1aa51a2e34591e49a3b12b4ad1453980ce048429c4cdb80ce45c2621c6932a4530d601c959497b71e043c38dd291bb018401781c50135214e6d88757079a0f4c6e5836304a20cdc620482ba8f234aa3bec05124091dd629f87ba8d5f17742e7856b2422492a1cbcc4d0e2230d2004d1fb1afe00241cb8d7509163442240c7930f750e5e0048047072e528c87084812b1a37ba240c009072e438402394a3090211f46bf4481ab1a37921cbc48100de175c00485e1072e145a33cc6af20c10e5e23b839709f704fc05b4397890201bc2eb801f00121e5c2f08795041a0e5c33c8def0cde13ec3294679890201c40048d6300e636ac1e683d30eea0db4129833506c21ac46204397890206ec17a83cd00de175c038820300e61e4c1e98679090e1dd41b683611b5a359419a82531eea310c5ed882b0efa101c42991b7072e247c1f093588eeb00242e785dd2b2202e499d46799afe1204037800908ee17842eb866f269113ee349851e8903011c23b80b3001211dc2f085cf263604fc09c84fb20c2120433c8deb08f237ca33cc48d08f6379a240cddb1bba12046f0400988ee17842e78679001239c4ad0931b027e04e427d90612b1d1abe2f085cf1a3255bc27d46798cf252fcad28de50bae10f410685cf0f2e17841eb867b0d42384ca988db121c237fc35787771c1d1abe17a9211063a35646e581c704a242fa33cd5a5093e378435787752b1619e470246af8bae10f410685cf0f2e17841eb867b0d42381a004d4bf1a521abca5f8d29001256a4690400999b6569468e95890bae10f410685cf0f2e17841eb867b0d4234dca988d1708ee19f4a5f8d292b26237441286b700121d7c11d4cdb841a569468e867b2a62345c10395890d3a34bc2eb843d0b9e1e5c2f083d70d4234dc33e847700aa52fc69495a91a42336cac98d2b11be1b1c444872f1a6648343be8d1aab5312646925593ab121a74697906109a6) (ReplayFast.packedGroup 6 0x25f217fc25705fd08c63e18f3c802f08c416a801689fb22e4aab4017802e249221fc4071c3616ac97c401f9172187a00bc43f002e08c468d8991059e271200bc43f1a36264400b801f1296379c2da8947256a24e200fcd1b1322007c1189553059e258a21fcd1b1322007c00b89ab087a10fc0f486130a3e04646ed89372a8e258c2da9552803f007c27e80170c8a193a362c4091385193e4a68939282a24ea27ec0170c9e1d7c27e464f803e1912325c39920d5191668d8991132e14d4a8d88b91fc2258c31ec5ff253d13f63ab875d1281007e1678230802f08c416780170c8a007c12284fd0c7a1af43ab89290c9627dc3ab8cd08c9710241ce836720d63a3c0e9877289fb1d5c8fe86c513ed009e29a8025880a55e200bc4fd04620b3c013801f002e00948d444fd89fa192c322864f23fa1da2325c231059e13f4322864b0c9e18f467789ab087a10fca9c876889fb08c4322863d059e1af427e89bb13d21acc7a244fd8c8a18f411882cf1356192c32784fd19de1afe77b8f4f05563a8227ecd1b1322191431e86bd09fa14d48fe86c51e8a1acc49344fd939a13f436289fd1ded13f611882cf0c96191431e864f19de26cc75044bd8bfe355221dc5b526090bce69792a48463271c492843b138e0bcc49b84bd12d2005c31e8231124a007c0578959011e37e471744bd939e0bd445f87dd132e13f425e85212722384c36a86be92bb224ca8d44fd9a3626444e394a1097a14842ff895d133a17ac30e88bb1fd626dc83386d509fa260a4e7c4bd0a42346ca8c8990938f346c4c882f3126e265c501897d0b66257425e85210c9618f42ff95750c3e267445e83ed0fb61ac44e385410e01271e2fb93910f5a25a439e838d0f21270e1cc91fe937f101c70d49538eba547a498ce4d049a096c7c5492b9ac63ba221dcd1b132217ac08e82f3097a148421f843b294224dc4d0899d132e546c81e88bf0daa1f7435fc72d0d621afa3b9c63d0c9e10ec6dc42f385e6005c31e822d097a47f420685211a362644322864f0c26401c3b9801f004e005c0128201235227dc4938ee71dee092c1268f0b24663902493c9c7137e550c93446c5873a065c1b342f385e612f42908d1b1322249c498840b07da254c21889591322148449894a10c8a18f435e843f087625744cb86c50d661e8c4958f3e92a70e741cf842f0c8a193c3b580170c7a08b47748f570ebe274a498c953132e18046ff492ba07a278242ec40510b9249e49889c3124e100c4954931938a270c49595791261271668589c392c6265ca0a8952936f3fac4e1899c8d7f14f44be42f3897a148468d8991087e10ec09f82d3027a0bcc21786bf1bb227344db89bb0bfe49cc36a86e7207a271235fc2f3085e007c0138017004a0b4c8d484bd027e18f411685211a36264432586450dfe273c7228e4b0d7e152c4ec42f3803e009c00b802505a646a425e813f0c7a08b42908a091a36264432286bd05e627344db89bb139e17fc93983ed0daa1b9c3d589c485e7009c3278e451b5e0e741cf82f313d9273e4e689b7139e26ec3728a078bfe49ca501c545097927562f5926f0cf124be0eb85a0897b10f421d89d5097a24bc05684ba897b24dc25e89d5087e26ac21e938f22f6262ca0c895293ab25f45ed8c3493871e841f3895c925f383425e492d8b6a186a25ecd1b132212f44968a0d1b5524b64978f2b0c9644e4325863d0e0224bc25e843d08763ed47d68fc108fa24b421e8fb508763eb423e863d004e007c00b802505a646a41168f87138524b650189d5002e00940748e89125924be50384bd186a24ba503c4bd17b524be4ea8a030dce281a25ec43b087a3b6425e864b0c7a1c044978017004a3a6409c80e89d33260c21d8e989eeb1b9c9394ed98c8a18f435e492f9a36264449789ab087a146421d8133097528264d5843d2a461e4c68d86c113223b64290853d13aa282450385ff2ae93b663c98d1b0c9618f437f89d90f7638624f6c42508520b4c4f64ec1a062419a4a4cd1b1321250621e84411282252430881ab0b49310e0838c42942b4dcc9694a1187f250ca4f0c9970dce260a4ecc9d9142a27843738a1089fb10fc21d84fc9d333c44a928f2a9be337c430f4e2381de4ce24fbc75f13ed387ead38884941b14bc2918a0c9c27192c31e8701272225a24d5c6c1135625f4429c6450c7a10f421d853d10a5383e37d95029c1b192c31e843f0876528427c84ff0bf21bfa4d5c64b0c8a1c6c1008d1b13221c1c4d089ab10f624bc32586450e36080438389a11d32101c4a9492f925e24c42958a0c9357346c4c886c1140e26ac50184070a523a624d9c9b312613826322863d087a10ec429492f8a5224ba703c3e1259138161f085be9c0754f47f3930c986b30d421e843b1e223c6c23e8f289bff2574aba899c93db192c01283d905aa09da4e9c9ed137e085c4e94c3d8bd60f84abb4a99887630f478c4a93953214a454948fb870e1d0c3ab88fa9bf7139c20e4df9842e25726f9d261117537bea21890e9bd70e6421849a18bd2260a494c9bb134224a4a0a89cc9bcf16d42d489489bcb10440cb91fe9bbb105c9e94ddb8f2617dc80e457382d615ca6ecc6450c7a007c00b82d3048a0b5435e822d1c89374e807930c86570fa41954573887611043a885f70ae5372e23f8e3c9b8f1f0c003468d87d2)) (q (ReplayFast.packedGroup 6 0x24044c685eb09de25ac109820d06ce1cf40b5832f07860f14323863f200a15c44e181dc86cf0f841b394b6920318240cb86470ca21dac83c44ef832e25ac4cc83e112ca40dc1b3c91110d610620cbc9990c7e19440cb8987033e0d9c4a783f912021d544b283871dd623ec4c68dc30c12179c93f896909de421a480c20f042608341cd9461077a4e9a47dc5eb07c20e1c6e9903686cf065c9808986832f2664107821306ce253c6e4926b032e10441cd898d06d625942f585a911f50d9e1b3839b12011816821955686cf18142bb899907c20d9c0b883f9273607ca4e8c9ff13a14076300907ea01724cc4a7932d12d5401632386510ed616827fac6010b6a283e2f5861a93e717fc3da49eb84ce1c4419d493f8bd64f1247fc41d11fe1e3a1b7c36f13d627cc1c2893e93bf0f9cac049db941e277c4ed89d78dc6275a7f3c54f21b53f463da871f0c39284e323863f0d79283e7e88a130dce283a7e8c6ed0dca282a4ffc9ff0dca27ea775c74313313b5e20683ed20593b4e10b8f7c9c6355ec7188ef3049a3b7a73ad4a9129d343637289a293df2664372895a89df18fc00a8d0d094a13bc6e284589287103ca62493d92b6033c4bf462793262484a02895e86f3182c2a1862686df0de41b9836f12850de649e837913dd0d9e323820f0ca21da41b34e7390c216ec8d74d3d8f864122273c4e7084100764ab8d3d003a047400a802301ca083c1068e731cea092c73b4d3d803a04747698d3d1a763f9c16f4ed3823a005401180e4803b00744ab4e2987ee3f42688c11f1c852406aaf8964803b240408e8647041e19441098e292602104400e8ed31a2100761078015003a084c1068ed69c5338a408e8eeb1a23047400a801d015e3fd41d58409085224cc0478d111a1e40b27fac39927cd3f9e204842920593bae1ce82de9daf3bac6e480ae9da7065c3b4836a9203256c067897f023a005400e820d041e50dc05980cb1fce3b4c1298edf1dae3a9c25b890109fd3f9e00a801d041a083ca1b80b30196092c12c827f1de63bd476b8ea7096e240626a89009df7103c1664e29819604741078015003a083401189b11dd63b5c75380b31df612dc7148eff0236136c163890112fd3f0617194e69f6b1d448e64aa18ebe2a2a53ccaa114e629dc3718a789f5b17ac5ea4f8782521ff430e4a9782be2a5a76cc15f14c93a6600c800f01cd353630784671a993a260c183750ec20ffc8054e4ba66207ca717c5412309384e0bd85ab0511383608491be9c13104c08381fa9c0b17a41fc86ed1af537fe3e08f4c9bf30fe4462886b2865112e295844a9bcf14c4a8d4ddb8a5617a4abb4dd9a4aa21826dcd3f50a3205c438394669b5f16ac0bd8407051136ae12d8f469b531ff40944d998b56186a273c4e70c353656ab98017202535fe300916c9af70f84947841e9acf119ca9b4d6387f6249a6b0c6d52721357e2ab90f29aab0fec6f64d1b8922265a67cc031049a017c802823a8e731a5439c865299a302ac0528028998f41ec8794017817e012c00b49ab8cce26ac8538d5e997f1b2434e8652997b3cbc75081231c8131be1f094a898db181c2038fe51fc24ce43da80ef0e0e4482634c6092349310e0c8819b12911a7e34f82c10eea090a61cc6590cfe1c7426f9038826304c48654017802e3fd261ac017277d2f6e00b94c895bb005c9be4adb802e513a54cc0172345283600b94749413005ca2c4117802e045a501c01721b911ce00b8472821b005c08649fd802e42ba4fbc017260d27b600b90528e93005c3a449e9802e4a7244cc0171131278600b90c093b3005c83e4653802e194a014c0170051274e24893b8939f0a74acc499180be33e44c849cd8f76001a4e3c4c920c1271609a93b69387012403a84a908ea366c22c49bb82464282438c05121fd1f269a792128cf71a3c03688710f9219ea4dbc5eb0bfe37b430d83ad2a1526be2f5953e935700c402e809a933b00244ce89ab1b312676004825904a636521eac99d07aa26ba4d9c7950b9e1e4c2ee87550cee15b24d7cd7b0f0e35c24d5c259049e36a24d0c9a1135631a43718c6c93571bb43728cbc934332fc63786e7198d26763618d7e932f454c853802c9323017c99f43d587aa364207dc0fb0d71262e8d08d6111ad260e022807103a602c24bec6370ed125d61c28e0292d3155c2b54963a0d23f9c78349598a6a4192237c46f23010f061e783c1064d253605e91589297085c1424949802e0364a7d49379ace05ba429c85315ba0e1c56d4853871a0e4c61c46c1802643da1a3c1e5068e0772322cb790dce2f4200bc0170d8225f22c2c39b23ad10f62d48dec802f005c4298d1b1342264200bcd1b132224dc2ff8e090a42187445c8fe125da1d5c66889371a3626442ff8e090a42187445c8fe125da3f9421e8621002e160c4c540179a36005c118443d887a1d744d745738b0a3c72220c3dd254110f64a4843d03d224dc3229277133a1e4c2fb901d0c22262caaf857312d110f6322843d088216a46e0898a928f041c97f494185d248ea322c645129124de00b89748c8b19142da89368c8b005c4ba8645126e0e4c4cb89258a6a549a322c645124924ee2f58e0492731f0c6df49298a6a187a493c3dd070a107243dc3e121d51dce2978d2f253d193e3088c428c8b252430a8645002e1f0c54c464590f6) (ReplayFast.packedGroup 6 0x3b24199831900c606ec0ec8eb3243223a40a2886f10e621e42d487d3100a226c0c2853a9b431a9c2178f951d4244447a78f171e7611dc79184b9226604fc43e8a63208e208c13c886d1b423acc17a90b69f2b04cc15f82dc9e9304cc79bc7870f023d5c7858f53085e02e416f8ee704f2440a77dc7871e153bae03b807b08d13b5e0e381c31d66005c7644e75873a1db22d1c033092a168a739c49522cd207e009800f0369137626e8661043e207c3784e4787ce242a70ec3f9286639cc8dd4dfb8b563a2a6ebcadb217937561c3896492ff550420b897e8b1b180c2c6497587ba25d26d2c5ff255d21c6004887086e70dcc9c34d2b801250e239cc00923cd0de62f783788427084c39c4cdb808a34aa325c4090c9525a62f789688907120c66d474d8bf21d326d0c6672acd367600491b89b2700246ce4d5d801236826a5c0091b4934fe1f193b49a770dd49a9483987fa20e2663c3fd1a7d313620894d690970fdc425479d87c61e72239c64708e5282e00491e2940300248f549e78012391a0d4c115035125fea7b897f10c23f947f08a0113cd25fe1fc897f20521d44a578b589403007c685895707f253dc3c985bb03ea03bc4fdc5411b3620cc0f681eb08e225240148457212527c626485412639279eaae8b6293c714c429a8c4c9397155c6b3401f93962d8c5b385350c1e155c95a92552a22007a4e5cb67137b14d44d6d269131b22e47f0955c930f224c934497f96aa28445ae496b8a6a546a4b2cdfb0c35256e177819121b124ce1ba8932929f1e4ca75493385c652aa1edc64d0c8e430a108c3db084e191c1ed863f12661af41f68793041e0844109820d07b210bc8478d7c92670fb418587930c9a191c108821312660f64169871b139626e43888d849267109c1edc3ed0f26084410983db1b1e0f621edc20f041a0f6c77c8ee904961094786470f8c9a191c38d863f041e1944106876b0d7a1c3c3af8f7f1f1e093c7ec470f93c61c447ea43db87b60c2c169864d0c8e1c6c38743c3937226f438883c28e1f3d4438889b887b70c2c169840913ce27ec1ed823513950f6e1078ef887970fe4a7691f486170c2c49043c38ed6497a1b7d00325a90c2e4f88201141627c44c687931326253c29a860106160dbc1e18e751fd2218443480ef1fca224c310861f02e20f2c2d489868797083c108860f1b3649fc1e58d4b1aed0dbe065898d0c02264c29a89f10422083449e897f07e617a48f682a128fe22fc46286d501de1f74435872912ae1c1c70e8efb12d50c2e08e836f0f260054108821300460c2c1ed83c301ce34ec5008e868787282c1ef895b07b60dbc3c986470c7e083c1068dbf1dd626b4816430b823a264c505894f131a180429a8793002a39d4abb8ddb1fd22184431886710d2179c4bf80ef1fca21243fd88930c4204ac30f81710386021449981dd03c6054c0b5836d12ca1c3c4b591f505c6261c1858d9b0e7a0f0c6c98d5d0f591c3e1b7870f12720072505c70f12e1280677583d893e30dbc387864d0c8e1c6c6eb87c31ea126361b7898c8e1f1c3c3c983ed081640b4323863f041e08344d6cd6912ae1af498f470f9dae253c76b89ad12be047438780f5084e3a8a4d6c3ed0f261934323902d0e36375c6c2497987ba25624a1c467198d189e18f83a486df3d247ca87b912f20dbc4b88993126625fc81f8dc50df6218400e8fe113590dbe4bc8f950f7204747a4879306de0fc4107821112e2264c499903f07f621847f089ad26ae253c4a18626935b25ac8058ca90402257a1b7c6470ca226b41d2876b06de3cdc78549ad803a0fcc7d0930113e125e67ca87b91e9217cc108820d1baa25e4935801d07e60a8437d89ad13e30844106801d05421b544b8811d07f6264c4b2894f0a5a0e1c15a86070c4e40cc07787071df526b6107821113e2280450589ad07ba533c1fd940510c2250c4f24fa192e22594aaf898692f31944323876b0c7e00549b28d290d7611644bc8f378ebe25aa4bccf171e8a3cec24989789bab3e547a485f30c8e19446ea876b1e6e08047da8fa091ff1ac447f4fa192d6261ca1d894e9e6f17cc32686470e36421c2908dd71e6d37561f882110426083400e839b1baa0a827cac60b0be618aa77dc20f04223bea76bc1e90f263b5a7a4c11d002a008c69480e69e6f191c31f8f4f1e5a150c35d8f370ef63d02775c4270f853ade7a48f2d0e463d026ebc95f0e22264a6eac7a30651374e0eb859e9087210c9694d8787224faa4ffc42f1df12446953886092031044a0448a98422084c6c28d8707b11dbe09f862e89df21ac84c43678eba4bba0cbc99907c2065c499839307f60d9c7ff898686cf105c1b387bd24a10d9e4cc8197126635644c64197832e25ac277875f06cd13be0cb86470ca21daa1b3c76f06ce065c4b5837b13320fd40dd820d1baa375c27782f502d63e541968eb70e7a001440088a9120217ac6e149018aae15dc31f8015131a16e430485ef08ee15b490f85e48edf065c4b5837b06ce191c328876f130e1d8478544ef8c7e19443aa89651dd63e821b3c999032e25ac1f08367130e1064a2e886086cf065c4b5837b13320fd41f0836702e206644a784ef0b76392a277c99907c2065c4b583f506f60d9c0b88199129e13bc4c681d513320f8420c88631fe23fac9d244ef8c02392a1b3c999032e))) (q (q (ReplayFast.packedGroup 6 0x16846248cb7042e31f200dc01b1c8201547a2802d228e3bda016c02d00aa3d1479d801b1c8212d40278f23046601b434785751d9211a413e912907761afc27d81d908ca3c2c44283352b4d013e00d8e411b16363428e80551e89006e01680551e8a006c77392071e763c2c2b480318f0a3d4a00dc0551e8a09ec01880551e8a3cec04284890036093412b8ef71e1644ec34c906d1d4248047648cbd038601ec041401b9e761224030845b0062006c76484690386455200dc01b1dee00b402a8f451e7641b478581550641006e01680551e8a3cec24481b50062014c6c58d8d26521a3c764804f1e5e482468a84e91d0a3d2c2b08661043e09fc987881b19f219f40dd88250666047408f92291d420a8c0fc801a809f00c402a8f45009e3cea0dac031005a01547a28f3b0cda014c28884591e4612c479782c71dee0934027d3290d1e3b240278ea100ee06d2163c02d00aa3d1479d80530a223c8c2b48f5302aa3c2c018906d1d92070c89d807b058d0556332803126220c0412b881c80ab00b42b4803b9ea600be3c08f3a805b00b47a28f3b06323c2c02a802d1e8a055479183191e16118c79d803b1c823acc0178d890cb6096c2528ef700be245417c87e50fc605c4411882503ba088411d82f506660e942178f56894b00b47a2803b1c82096c32d81551e460c6478584631d663cec0e3849f005e3aa40408ec903ba3db456f91e500ba3d3c25282bf1e5e32f446d44638d0619fc77b8d531e9d0c6601683191e8905567598f3b007639040168f45093e01840aa8f0b04ba45cc46e4155805a3d147598f3b007639040aa80559dce015490684a682ab0db4030868108b6071c24f802f1b12196c12d809b0fca1f8c7ab8823212a10bc110846305220bd423482f91dee0d3c1d1403b9e7600b47a28eb309d63b9c27984f51e461e1c7858f570ce610bc43e8881110a2004404882f00763b240eb917507523bdc199824f222900ee01d814500d606fc2c0916306660e8c17a81548ce700b47a2868100920a4476491c31eee12cc0998f2f09063a8227acf3b09d63b9c0168f45009212a403a8d8b1b1a1e047a98677016611644e1811d026604e4242869d1d423a1477b88291e9d13ce024802d1e8a11dc24384991e463cbc03a813f016513ae0168f451e763bec05c84a689bb42ec77b44a78f023d4a242cd9b11f9013e24289ba805b00b4750866d1d66362c6c68f3b009e390428e8049096a23047918f4f086a019c34383bb2412365c09f8e851dee02cc01a80bd040e01c47648469028a3d9a1ddcd8d1b1614748e5404f9e7600b4759802f038e013c163cea10cda0b1c90484b1118244ac7428f4f1e4612248ef42c79d4202147978cbd0936020c13dd12b1e45020e02d80970fc6425485d91dd1dee443c7a7404f9d663cec0e3802f005a3a8402d8085009e3b2403f807d1e463bdc2448083197a448a041c66d241212c44608e8523be3d3a027ceb31e76071c017802d010a05c40ee80851e76013c773807b1dee020c1268697094e2b7c900849b1e5d01ee750805b010a1a6404092011e4611a465e848922ad013e00780851e763a849ba8e85023e013c04185a108d21a6451592010281013e9ba93510d2e129c2889201138e41ba016ceb3005a003c03b806f00f601e47648e411e463bdc0de802f009e3b9c8ce94a31e763bac24482c7213e42d2016cf3b1b1a362c0168ee704f63c8c39c8ef700aa3acc13e8e41005e071c244919d294647dc163c05f1b164c4c04b8f0b023a4784505427b80aa129c47a8d9b0a2100b6759802d22763bda016c27d1c82093413d8f23094e144c2848f4f1e5e00b40978e8509ba19cc7a5427b84fa390401d827b058e122479d42c7849a444a13dc1c71e7506d6347827d1c82093401684852449013e13e8e41049a00c403b807b1d923c8c9948f3a805b09ec7a2827d1c82093401882c7009e129c7918f3b26523b241dd8eb3005a15dc8849231066606ec82b8611234900b613d8f4504fa39041268031009e129c7918f3b26523b2416383bb1d66052402f8d8b1b1a13ac3f1802d01363a140dd8ed7116a435c0da8411205913ae13d8f4504fa390402784a71e460b1c4a243bb84f63d1413e8e41049a3cec02f916e809f09ec7a2827d1c820934163803100be19b46c58d8d14be27040928e85009e02fc2798459005213ac2ad85e50c1e23d479189450fc6026c76b8f3a858f126c79d427d80de04cc753427b858e3a1402780bf025e13d47a5872304f63904037827d08ee02ca13ec06f025e013c12786830cb61ae446a8945100a3c8a13dc2c71d0a04bc05f84f51e961c8c12786830cb6362402f8031093a4c5c69088d711aa236441188250fce0224110823b013609f413d82e307fa0eec4288fc103863cea163c0ef1b120b1c720805f093a04949058990858f093c32d813311363c8c03689a91e9e0b1c79d87871e162a3c7ab489b809204cc0378805895202ca39fcf4f0a0e3cba345d2191e2d0c862b48f52862320143458f532616491c19083111e16523412e8e408d1719fc32c84330e7e2274103868b1ded2016908923f1ea60c6c85c453b9e160c663c38f3a840b01cc0238a00830b3c5c32c84331e7611dc6c58d8d0d661e1c3c08f571e163d4c21780b91dce081401f824f1dee3e547508da1095a3aa48a891f31e5e) (ReplayFast.packedGroup 6 0xb477b800d1dce47ec0198e4100363c5c90c886f212a1b0c2578120806320c47a7400d9e7600347599207006100360198e41007a00cc72091d11e4647ec0168ef700363c5c85d887d208e003422340319e164844018403d8efa3cba019c01b1e2e00f40168ef700363c5c79d805900663acc02a92211dcd015602f8667049a1f22019c0591e760154785802d1dee481c773914f006613547a54033849a006c78b866700be00cc7a9911d0b46440c43c81bb038609fc3ea8ec91d0a08840a4804b05ea05ba02ccf3b00aa3c2c0168ef700be006c78b80591e9601ac03d92070c7e19ac7738f53049a44742d1910310de070c13f88251d923a1400b808280f73d3c02c8f4b0d8e006c78b865f005a3bdc3448f3b00aa3c2c02f8033040e10cc6c4806b240e3b9c126807b1ea644742d1910310de21e40e18825118e1f5411c823b0e62088415494c7109e3f0203dc02d1dee0154785806b240e3b9c12680591e96006c78b865f00be01ec32186bc80f70c7c8688567244606ec1d5842f25bd01ae0168ef71e76006c78b80591e96197c759921310de425402f87c9049a3b9c9ba8e850066071c43c87e9012e047c750812502463cba02cc0551e1600b477b801b00b209347739207293255fa02ccf3b00aa3c2c0168ef700be006c78b80591dce481c75987c90cc63d4c18e957e80b300b477b8f4f0d123cec02a8f0b00be006c78b80331b16363433387c91d660164797806b1d0a42b47508509226204dc79193291d92075403d8279228a424203dc07705b20b7c15182c3085208e41ec882d211a220cab5406b853a012c8f7813d09e20b64098840b26ee03a202ccf3b005a3bdc02f801b1e2e199c3e48eb30d1200cc4cb91f11d0a3a8414e812f00f64d3416c4055805a3bdc00d8f1700660154035882d0fce016202ac0551dce006c78b847708fe3c8c34b934a80d700b477b801b1e2e00cc035815510f101ae0168ef700be094400d8f1700d6020c02a8ee71e7644747a992111d661f24223865f09a63d2c14b809c80d701ac79180551dce006c78b85091e5e4dd474284db0cba111c7a58d4f1d6501ae0168ef700363c5c019806b110a05563f4805880d700b426e405580aa01ac3f280bba08e02ea091c509024342ec79140bb80361a2a041cef71e9e1afc8fc407b80363c5c90184d3005a3bdc02f8033132e274c7428f4b009602744e78f4f23e23a82035c02d1dee006c78b8055006601669898f3a80ab006c78b803d892a3cea016c01b1e2e00b475980551c8200f4773913b1d42016c02c8f0b23f60bfa02cc03d1dce01ac02a8e41005a3acc836805911a63b2443a8f53028a200c0ad403d807a0154720913b26ea3a8408f8e84807b01ac02a8e4100363c5c0168eb3007a44ec750805b00f61f94823805880f747ec04b406b80aa39040168eb3038a06f4785906d1d91015600d8f17005a3acc01e8d8b1b3a01cc773907305460154742913b1d4202f43be8f2f09b604848888f4f00d6034413f8f4b265611dc257894d1e4501ae26d86670fde1fb447088730de2454c7a5847726550156039806b22760152035c4b7027501567508f2f00aa01ac79184af293901ae764806300363c5c6c58d9d1dce199c34c940d066600b4759845b08f23cec23488e880ab010c00d8f171b16367477386670d325034039802d1d6648ac7918479120e21bc84a9133009f44447a7402d8d32083c00d8d8b1b1a00b42bb804f00aa3904039940d008a472479d9073081e11a40a481d319b648bc1aa802911323fcc13985d30b920f64880893680ab013c797801b1e2e362c0428033092201ac764805d00aa3b9c903887124223c2c03c8f53038232f433180970fca411c224800d89b2136c7a5800d1d0901560358ec9009e3cbc04286991b16363403d8f0b22763a8402a824306960d147ab957d22ba2a3a03dc01b1e2e12440e08257135501ae0278f2f0d32083c6c5814920da01f49d18f0b10e20a8c0418ee71e76072c03d801b1e2e1244019805b0246346c04d8e850fc6012c3f991610051013e016869900363c5c0278e410d8612ac79d8f2308d2018483693a31e16020c73990711ea5013e0168577096e472479d857508d100b6016804f00d6390425b869280d7006c78b906d1d92016443a88ab1e7612540e185b90c2a3d5c21787c280b3006c78b88d31e7644747a9404f80363c5c01692071dce3cbc035907323ca01640398f231c8211fc22f887d208e274c027406b80363c5c01692071dce199c01f906d1d9202ec720869308ee12bc791806b1ee6117a05dc02d240e3b9c03d8f2f00ab048c00d8f1709220b047a7804f09b24ee438f8a94805b1b0c0168e411e16362c23b80551e4602048f28f3b10e2020c773913b00363c5c3338e4103963a8405ac05b2445020e6c58d8d04ae3b9c028919d29460af4187901480ab00b4720806108ee3c2c00d8f171e76117c43e8885208e1fa488e93111ea64844773402d841e01cc0229073054600b42ba814919b611dc2578029023a03fc79180bb1d42019c8a6845e805b01cc8398699281a362c6ce8ee71d92475c0168477096e12bc7978f2300d6015203dd13b1d41015600d8f1708be21f482393b9009f4c8c7a5402d808a01cc34c940d20e6362c6ce8ee71e76006c78b91c1016a0b440168f2329024722016c45b08f6)) (q (ReplayFast.packedGroup 6 0x1bfc02f8e2f13b63604035902c8263048c323863f0d7a083c10689b1072225c2091c0fb085e00543e187bd0be60cc2090c20f041a284c71840fb841e083450980e99dd202ee7a3824f1df102e61258f8a813b3e747c2824f1ed5025e4988e4d1ebe09547bd40838bfe017203dc421201e1e7202fc5cf0ba240b201dcfe11fca181c01d81f280bb14d4aba40598ebe003202ac75d0019013e92d955c802b00544c9404d82e2507a00ac01506162662011c6e30bda00761fd8d7a802b0054185819712e10056185801507d610b431f864d0dfe27bc7a6401586161934323863f00b2007402e805f205a1c6c1ea804d0dfe00544d28e17134500562eb85cf124200547f980232b3224f46a286e513ad008e00a802301ca4d72026c0590c9a191c02e871b009a26e438888a8809b017402c805f205a175c00e804d07aa17842e7864d0c8e1c6c185820f009e267401f805500d61b8c38f807b0e22279203dc5e10bae173c29e851509ee44ac6fb40558c9a18fc107820d0dfa0a7429e84f90a2a44ac2548e44809f10bc027404d934a267c026842f00a9017e02e801d00b24d6c0f4899f009a269202ec01d0616193431f82cf0dfe01740f48d0d1b010176185863f0c9a0b3c37f801d00b2083c816805d00be01ac3728201134501ae6c98db30496373202fc201133d0176185863f0c9a0b3c37f842f00aa386437289b4803b0c2c31f864d00ba0b3c37f805912420074035902d1b1e360421786e513a2017c6b7406b8c7e193416786ff1b22360c21786e513a235c402fc37f136901760f7805912421934323863f0ca233bc4af80f51a8e352481640598ca2191c205840907b6109c38783c280ab191c31f820f1b7a352c12786bd1c29013e107801503d240b42eb8dbd1a9607fc1268f771a7101363268647041e083438d8711007e40b46e78db50496367a01fcd5d1ba2092c6db403d8bd635ea01dd295236d00e61f085eb0b6a43aa019cea31a223a1a018d05b1a8500be8a8905c805b17e43d6401b8eba4a142d78b1a80330d6c1aa83d88023051403187c6801b006c78b800d1e8a00442498f3a80230034016801b0032130c00c8e4100363c5c0068f452b3a00647208011005a00347a2801b1e2e00bc284846708d63cec750805b1162483c75981bb038642c4764402f80363c5c00c8e41001a3d14791806122e2566c43e40198022006c78b800d1e8a196400c8f4b005e3cbc39184d901f600347a286830cfe013c77b402f802200347a2801b1e2e04fc79b8f3a80334c6c77380191e9e00347a2803b0d92006c78b80110ce23d5c3d190350dfa09e42698d228033006c78b931b1dce00440068f450cb219fc4c5800d1e8a006c78b931b1dce004401687211e5e12b479d8f231e923a840199132802300647a5801100623902008c02f1dee00347a28d8b1b1a097412d8f0b00223b9a018c02d001a3d1400d8184805f00347a28255049e390498d8ee6803300b400d800d1e8a006477b8255005d0066016801b001a3d1400c8ee704b600be0c28e40803300c400d8f17001a3d1432c8d8b00323db47a7867f0e3a1b1c1028a011c820134742865d09be21bc4398877212a238c46f913f0dde09e4188802e8063003429d8f44803300347a2801b1e2e362c6c68019001e01e403980811d423904791825d1e1647a401c829505163a1434f80310cb900e68f48229045a0c3431b863920be090c13b8774802319d414b9351045600440078315061a091c82f864104ee1dd4120402d805a390400d8f17001a3d14acd802d1c8200347a2801b1e2e21f4472803904ba095412d86b30d563c2c77b8ee7005e362c6c691e523e60a8c1608293062a3d3c96087150d8e3d2a01cc8270fca00b4720801b1e2e00347a286591e760c143c087871e463d4c7858f5708c610bc01c920f0f9206ec0e18eb31d920c7c75483a51dee0ccc11d403980be017477b8ea91d9100be2308f22805b00bc0068f45005a3bdc00d8f17222252747a78e85007230e47a58f3b0f023d4c3c38f0b13ea3d5a017cf3b005a3bdc0068f45007a3b9c12c8f0b0d263acc8888f4f005e3c8c340801b1e2e21b44379095052244cc7648ea103ae3bb201ec02f1e4600b477b8e57008e00347a2801b1e2e4444a4e88cd027e3d3c7428ea11e5e1c8429c402f805a3bdc47e85770d4a4f7c039820f00363c5c0068f450cb252748cc915123ca3a8419981111e7600bc759886d10f21f5401e80471dce42147858ea91d92018c474403d80e6083c8ed8029033e0bbc973402f808a15d4014814b0b3d00b60168ee7001a3d1401782531e1602e401d402f805a3b9c017931b1e9500be0168ee7001a3d14341801b1e2e196401786b911ae411c32e8e85007a3c8c09c8e70807b006c78b800d1e8a1a0c32c89a7005f00b47738047001a3d1400d8f170e463cbc68e813f1e4602cc01790470cba3a1414a9532805f01b443e9170805b00347a2868300363c5c127802d1e4602ec46b91a1005e3d2c391871d0e7d00be0068f45049e00bc7a986d51e761e1c7858f570f4610bc6278c4508420f84808402f801a00bc7a24033a31221f2016c06d00363c5c0068f45005a3cbc09f9171007e093c43e8885104620bc044922904f20a8c16c402d80363c5c01f800d1e8a093c32c867b14be04e40998e851d421fdc8858482801b) (q (ReplayFast.packedGroup 6 0x18fe1fd8fdf253d034601a80d08c730e4c26d430b87260c2a31ad0a52682231213dc27b20d118161fb90648baf231443582a68ba7218445c8905083a283c3c294b6806308a492380308ba30f842e4d253084610622e3c8b923d901663b680588b4718549e9459f84f6501a29cc811122e46dca4f875702e21b12288c3991281120e06586d51c5d10e630981090a82450221bc55729e510d63bb879e886717d4288434588ce132429e8e908207040c24142ff8a7a4daa081c439086e040c2d8897b0bd226042d4844d05fe10cc21a87c3068a3e9a21cc1030b6225ec2d489890a7247f495a8950886f265421b85350a72040c2d885a912f6262423385570c1e49fc6e08171033e2544407896c886f248c08184370b52262221bc5ff132a14e421c8437282e25440f3840710ae245c45d87b5253e25841d991ed130116262ab8d4d0992521c00b90808a73040c2da893489f711c4a9b44f5889a152c9a284f889b71b9472344a58eee1eca214c7b30f6a1d5c38384288943099c09143359be6186a081c10313120bfc4c783350bd217ac4c0899b0f2613ea230cd9b048607b40f58d73020a13d21dbc10b04850ece383810b13e10cd617f898f0bfe10e421b833507660edc26d8950876f07bc29c43b3866a25cc17f898f0bfe040c4c48433087210d421b86330c360edc0f388b9117e3a2c6f689511fc2221c383875723fa24d4250897b0766258494f8994876726240f389510c220d1408c8339a896166a19ac2ff131e17fc2c489510206262421c84371aaa18cc1d98335072624d219ac6110332401c6ad833912d9040e2308951094a040c728896c8207180c21c8435066903f608180fd00511296252893488c3118421a83148b1310e421b84db83ce18ca252c4a502f625440be896d0822232a1d9c439086e186c26d88b90766216a2b3c5eb0c0a40da28ec8931251136e21c843712ca0edc31944a5894a120a253c75d0acd1296252857709b6129c4b944db886a10e42fe8589208222f420b899512d614e2252c435087217f42c488a71032527a241c2ff131d07e60b881f888ff1f04003446188fe0edc241433588021d8c25242ff85fe0cd4692897b1312254420384da85ff0bfc28e83352ae605c44c4846120822464100943112c1159e1c6878c8a3b0cd4301898889c3182c29d44d58d621e2223fc439086a10dc301875d11450cd619a82ff85fe25ca19ad2d70a3a167c304853b09a60cd42198d250b46265421c84371246266c2b3847f09aa13841d98935111a47f442d860712a1168e692897a8b3f148482244d5886610d40dd85b709a9163e8db85878eae14522b3c6d50dc64b2c4cd453b8be61ee43154539924625cc6fa8950866b179c31582ff066a1ee44b94335866a266a17fc2ff0a3b34a44c044a7894e262227dc4fb1b35145630490788a2313248c8855703da07ac288819d08e249fa288c1850052115c2b644fb83d607b421984351bd2377c23884f588ae00a2279c583236d13c60cb91d489d713242f881e90c1642f408c912105221c64a9a859309d30f542f244dd88b225a217fc2ff1329136e2d6848289b34bf40cc85570f9913560488e3b1e26135478e43218e860e1c2f68dc282430ccc09042ff864207bc26982fe89ab012403a80b088930dec210432192a234944bd85250402258438886b10e5623ac7f08ca927fe25b4980898885ff0c844cd8d2512f617bc20b86b10c1649d449190db05fe24d422485571f6a49544b38861054d0c864a8833503ce0c8225ecf010c5e12ae2f987bc8953114c3a744a787f6120a090c76d0241120e21c843509051296452928489071d749428603114911fe21984370a5a1b8c42f92c888f31cf43d086d5266d11963dc85f32379118e226936b027a1bdc9b1822c88c310e421a875d0b1d112649a898912e650ecaaf896d27aa259a223c31d01de07d493388170eae2474a2985430853119c892938e87b7150c82243cb87c24c321e1c6d526d50eee2f6835b8dc635ea1a5c0ad02810c86303832083c302b40f0434588ce262219ac5ed13010c8621c84370b8e21aca03431d88ce36e218cc3e127d21de498643158602410448c955c862331b4430430f8c2249fa186c3e921650c2e2da9526860b3e7473582511f150c062de85bb0eba161a17fc5b701223ccc3be8e3a85f31cac47792d2858f0dec1c0837516050b0e1f0902127d10b062f987ac839f17ac93192a480c71acc047839525021cac0e7812904c609843c8878f0d8e1c3403186650c6909fe3ee88350ff61acc0479303072a4a0413f8262857b0fec1f092770bd610743bf878524b64bb2154c5e909790a4629f870484fb2a5c65c427b90d2224c4308fe107f617fc2f58fd10079095e305853f22f101b60368e1f2175091e096945a802b00546eb4243802a27ea00bc015002d08ee00a8cd084730054621422d802a32fa115c0151b29088600a8948843f00545ed4211802a2b6a107c0151531083600a8c4c840b005450641f9802a282208bc015022d06d600a8a02821b00540864197802a27da0c2c01513d905be00a874882ab00544f4413d802a276209bc0150ca500a600a8028826301a488c4123880a3fea090c761001903ee2da85be80d7099c9d7405f87ba0f2a00ac957002a193431f820f01f6048409c81230262084416a842d084e) (ReplayFast.packedGroup 6 0x36a430f470d880a5532095c61f0ffa04aa385cd9b26be0f5237ec50d0b491b86a2595368dbf067c2c246db8a5651fa35cc3dd29c91aa646286a790d652ba330c19d0cc11a96177894e8d27183ca9b90f50b351a2e21b88b88ce71d7c66341cf839e28ea330c1930051197e952875f06ea4962239c75f218e4a92142c08d059e290c30a803b020636fc142403b820602343dc8bcb08e6040c0468a430cbe2ddc5e685ff0a6a1cbc204839d16c61acc7288b4d0076187430f86df0b622eec9ea853d172e0e2c77f403b880e22e445f803b247620d411982e92ab22e5a32fca4308e62ddc5e68abd0a6a546c45f827f16c511ce04682cf011a040c3dc8a4317962f345c48b630e2218f429a87e0856b18f429a880d2a350a1636d8bca84d70e2c10b865e8317546c406863c826f48ec45c408d9762290c04682850206062c09b826a85231e8c2b8426b8d162dda09bc3fb099214fc30585f30f2640a437d8dc52566038c06d86770e8e41d43a8936b03d61c2c20f886110ce1f74349938108e604da0c5c08d09920a1429f860b020617cc1358103050a023416d84c90c1617cc3c981e90a7e062a135c6fd023213ac38c871708c60a420c5d0290df64222066cfe507ba0e14800408d979a2f0c5218bb1019a02341fd89850a5a0a8c55e8201169a079c15a886110ce3f947f087dd2672527c8db867301e603c40b887572a121d643af85850e162e5c969875b0e121ae435f8b6310164a040c586e704d50ad6210839116c5023652183fb130a023438740cd979a2f0c5218bb1050a2e24a0a8b4d019a2af4935872e819b0fec5c49415169a1c444c2852d207e21844338fe10fba32a43d886730e521aa4330872b174a1d6436a86a70d62104435c8bbb1106150c22e8f71209e3ada046c6070a5a0e4c81f82b510c2219c07980f11fca3f843fd87dd293e1ed48db867302e61c3438487590d721a9404680cd02550b9614e8e8684d709ac17288548ccf1a9441642859486371c5e686670206290c29a8bb1050a2ddc1fd952b28661b7c430886710d213247f087dd11264bb4494877b0b621cb45dd86d505fd0a1614289390dc11c2e1ee8b968dc314d436f85ff07f654a430e83dd117223145cb8fe110d64bb421087570e1e3f940f990fd02e216145d2428592721b6a10dc6e104360a1210cc21904361ce236cc6b32502530c3c546678db2290c3338bb08deb0f7c29a85e9019e1b9c38591ed0b86139444a886b107e1bd2385c3df1176231441d886b0deb0a1c1da94328de3053ca0e4287819e1b9c14346678cce0c2c55e46df8bd22f0a36dcbc30bd21b6a36ccdc714851ab637c86f5026d1a2607186468ce71ab436f872c8cc31c2c36c87288be31d7c665410382062f3a225cd7f1fca22e4300844a853303ac37b8e86820719846948a430de2040c5e18bcd059e2ddc5b183e70531040e3308103148619cc3448b89169a17c49b28bbb0e7e2f32344d26b17122f345d287112a1232a448c891b10a221146638b628ce719843788a430ce62e245e18b4d01ea1a245e6473f8e221ac429982f88ce72f0c3398bcc8de32ec43308d290de11c3e1008b4c8cc32f2c33084a587f60f8420f88611fc2129449f4663a1ca233a330c70f1762290c33082cf0cc519861678a43040219843008b4c8e731a9435c47378bd6187482190668e6311e45dd472f8eda54240064371974a2e5c1b88b628e3b097472a470f9486273452185eb0db71b6c5e6429385160a4c1ec46ff8ebe324a37bcbc3019e2dda374c6010fbe35fa36dcbcb004e2e22101c0ef0405040e5e7810315790f0e30383f9077617b41f08d7b278a107c37486db10c23f8495692d30d0a1cbc1e1405980b22c42345c3fb0dfe50ca251c44309450f0e38a88e70d7d040e01c868b02061bdc1e183fb07c2107c37fc86118da2d321e1c6fd0e0e14fc26484eb07c22d8c1fd838f290616ec1e18d7a8dfb046489042f18f2a0bc237bc68b07c22f0c5e692c90726522a378cbc300462f3234ec0cb0daa212a081c0390d3a14fc2f8868b082e1ef465a40638206018a008c10300211bbe08187d28d7f040c44446b982062272355c10311151a9608187d08d3f03bc0b891d48d3b1a2c5e6869d07c2107c4318feb25922f0a34ec3f717111a2e3458bb08d2731b434946998122509a349cbfd1842305438894468d1700e43458d2900711a2e5e68a4317861b8c3398b4d0d162f0c5218b770e0603ac68f468ba82a0b3c5c44673a02603bc33986898e221a0e371852d1fde1ca41d883ad1fed1a0604893a08cff408c99c467d82ea156c08b467b9fd61cdc84b85c11a7d12962ff84a524ed19ce1008b888ca7016466c40399796194c10080388ca72f3c52186530ccf14d45e6466587ca5602329c5eb179a00945c440399486194c23f8bcf0bd6194c52185ff0cca199c1fc83e112b200e459946678ca62ec223cc4790f3d19962ff85eb181a2b441f083fb01f5194e3298bca8cc7341c0af8cc11a0a321c1848c568cbf10bc76a46538ca6197c1678bcf0c02290c330cb7700ba2f3232fca430ca6308c2ff82cf0cbd194e5218abd169a2f3c3298f071711194e7f286528cbf2fc402e8c208cbb17ac6f98ff48cb317ac19a465391723fd2328cf852aa23daa326c6c52a76192a323c5f92052132437d85e520ea4f0a320c52f2889)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26c28786150f7610bc29e93f30fc6027c0c985571f6a43cc0a69107294a178c2688715066708ec6ab4213830a07920e5c7bb035b1e4c19940778c2a005c2408005084e10bc04d81cb035a1eec03b92db2aaa01e46939301048a4d9c8418637015e0c3411790f080ef119c21783eb042601dc03784fb0b42355c74785cb22960a5c3d64213885e140c2859321072e355c7478297051619bc38a86d30426357a1cbc4b721de092a0d6c1cb0136119c002842707d606b49f9807d04910ce69f9918123fe3db486a92148493183c2d0859d0dc20d5c35185df255501f6233860f049201f47b68338835b18543dd8005085e272c0028cfb08ce183c1f585570bee166c1cb81ad0eca1d9c35687ad2296092c8778e8e872f510487c8d570e320a5c9c841cb8a1e005c00281cb0a06185424081e90f760cce2fb9190839733ec287409f88ce172ca2b910721e5021e2ab8db0803f17a400f8bde80c3130425d866d2139005e3fb801700de018404d84670c1e00142178087039647f486780c50e0e027c9af852b0a6a1c7c60e8601080635fc40b891d0f69027e0e49221013d072e0378061048e02bc87793670092092c980809f03963fb41a241cb8a5614d4596871f2752335a04fceef1d763bfa043c005085e1fdc00b806f010a0184077809b08ce183c23b8577039647f486780c5010e3c6c777870f1dfe442404f8333220e00320e5c06f08ee091c05790ef009201148c58087a6be1a1a00bc7f700c2026c0028615085e021c00b8d570fbe1eec29a852b072e50a4596408788ce183c8fe84c127b222cc336909d0189018630792db26021f9a00bc005084e10bc3fb809b002e14d45b3401788ce183c23b85771e3638e477f806108be221441787e911ba3aac00b81ff1d861f9c4578eee802f11dc00b8e7b010e072c79347f78fee026a3fecae50c7a2b623f3d1e5112e01e406247878c76244a32bd2eb16d115fe7f089f28a1f007c59e4241a89a47f405b409b8c2a026c2a8860f07aa090421980b68483183c30a809b0aa20f542198615000a026c2a886c3085e0f543dd839721e209021cbc6fb09920a5481e939121c1090630a8551297a35e46cd409b81360014217842704824d9ca2686c307aa18543dd83971526278c37d902921e24e448ec43978c1e1b0c6bb8eff1e5238e412e85570bee14342f28f1b0a1e122c1cb8f2c8483183c361800523fa517c98080b704823a3c4f187fc8137183c00286c3085e0f549d5809b016e195c794857f1dfd195e3078433152515fe3c38f2681371b0c21782791c4a0a5414e90f113c63a6c7948f2b1c723b6c32b805b2a9e424441087e70ffa06ec04d801f0afd1ff6a5e8f268fef119c38b40b18aae4c5405887f380e201d493f47ef8c1e10ca3f6c5eb0d1d1f965c7903716fd1f8e23385a11ace441ca2546cf8c1e1f8c28c907b0b4a1d9c36747e388ce463a38bc60f0a32145c89284cf2575096630781ff034606d2125c9b10496094ca10424b9dbe092c77940b984a63be204ec09d0172094c12c8f5e860b0c1438b8e5b04aa3e1205cc0b91ef507267948eff04a63bba0dbc1b71c5638cc0e48e3a8fc333ec00247d58d0e1f52215c63708551f7e77f8e3904a23bba39dc73b080e1d3a3ead4cb0e761ba45ab471b8bd617a459746cf8d9e1c6a39dcbd9004a2f922eec5dd0e760f623e9c5e1271e0f523e8c5eb0bd232923e6ce8f21e24794004828b003216923a3ce8f2aa243c238fc5350a56328a38ac00907d60a2c90d41a5834a278400c46878a6a14ac62942ed87ca2eda036c49f09263972002c06d000a28f2172c52900490b162fb8fb4843b1c1ca7a406d940a52cc2bb8005140a117423b806d05ba36446c7901908ce3c94033887f11ce21f4411826d0546342c1f782f504f21d1c8e38d5f0eae0b147a8868705da3d3414e829705ca04447748037129a08ec10e8ea3057e24aa176c6c70e2a1c7c22842c591da0b14176478182d652223a3c3a91e1a51243a3952e835f0e6c480415d88ce4f6a0a1c165290d039e2ab859b00fe41e2002c06d000a4f2c010c6150f8a52ca002c06d0c2a4f4c30a82dd04021dc403687c51b1e406430a87c508ba11dc2ab82f50aee119c6b38f2500ce21f44008021037605ac0028eb480431e0487c81af20ae00840a18eb501ce3a1c01a815c8f9314d450347c78a6a14ac5e34795a4ca10a2347c5b1178119562f58bb688a317fca47406d8c1e15dc2ab8a0500da1a3c23b846721e6359c0c9819f1b22363c79e8f2500ce21f482384510caa3d5439a90df0d2a17dc2f284d10476198422984be8cab1e141d18f0c88a311dc32a84511e32446c4838e4303a63ad2347c06d0c1e0f54219845c86bf0124873406d8aae18546c88d8f0ef2366c22e84671e4a11dc19990f31ace0d7c77c868f00da0a8c16e445d8c2a1e52165c5f7099e134409e81850add019e22f90bb08ba019c77c86871d460b2c7a8479d8c2a0f546c78d9b0f2b2a4c82c44978f2a125c23e8dca892f3c7c24b8e368f2b3c3c78a848b1c691e260f594348f033a6403b807100651de61d282c727c11dde1fc94ae8e9f18046dd42c78e9e0b1c1c9838716011d3e1638b0d071a32ba3a4c5b514311d1e1bb8a228e7f03bc18e4739a4ee295a397c2e906d51c766aa955314f51c66a5190e1097d1c5e38e83048e1f) (ReplayFast.packedGroup 6 0x10a212cd2b5159501e697a8e8b01de01e20e4cbaf01761484291852b156e17a430881c914f62a3420285b5260a119c0e5871d15121c1c3ab81ab26f1072605d8523156e17a4084901b0392042480d80bb0a422adc2f481590e0e1c340e5c5b51d1505be1f8816f0f51072621d8cc88177072412c82e501761f4455881cb0c02187445d88c508a23fac4358319171d072e0e58c0285cb072417282f38bd22e1a172c1c904b20b941fc8ab10c021874462886b124e168c5bf42e5839202ec5a042599706072612c830b039217a45d742c988ce151441986ce84b30964138c5e91575096605d825904e230f4164802516750b2612c80bb04e2180430e88c510d60fdc30a87c3295e03b40128b0a84e32b3c2f4802515a9096658b85e9004a2c72127c6e3007909262a28158848f141c88641cb87f6072a120d56d083d08be39b90670dda170c448422d962e2c7c39b8ae88177005c084901b01760c2c55d8ab50ebe17a422840bb802e042480d8ab7175e17a405d41cb87c216d41c98fc2839300945da414d8dce1ca2071c37b254a031621183df213102ee5cf85b5013717fc1794089953e1c4453e4087a1aa08b200bc2db000b0014167801680cf412c033953680fb289c95a874880f31c1c0ac40778bb61bf2022cf931f91005e00b800500ee342c1f58079246a4fcc03e8d8f0f3a3be40228f470176094c12a8ee91e1a390c145809a80fb001403b91fd002e292c95a808880f301dc00b80050c2a183c03c8d0b0f761e4c2fb84331f6a031403e89cb008a067c21787470496074c870808680fb10bc03e407987d64fcc20480788113342c044407d8d8618545498551039101e60cf93f323ca0924a2885a0808b01dc233860f21a601146b3859b033e506a022c467000a01dc8fe80170bb6512c9c780ef0a420114203807880ef00141f580770aae038c9f9807d2821038e2ab8077002e00141f5857701c63be43ce847708ce272c8798f251e7a42d443e8885208e1fa40a6822f0862072c2068409288108be1a983a7044a089c18d8f7722923ad472189151e8d053623b8ee9125602ec90c84b51e3102be2048dea80fb4fcc30791e522fa0d3c2d24077802e02bc07186150f76155c2fb8077262a3b8203bc615000a1eec03b913b0d8601f44e54077a7e64c043078427085e1e4c1f590f1052e0a2c6d3871506ba0c3403b87cd26ce172c8ec87ac815f005c00286150f7617dc071842f0aae183c0a690f303961fcc05741cb9d1e355c34a9226829b1b0c05b8e8e81c7299c52c8a1b080a1c442da8d0b1d1502be98a80ae818b299c52c8a61017317a417240a58e223592044ca5f14ce2964297802480f31d3c0224067a09653fa030c79728f9011652a8025149d005e00282cf002d007e2fa84550ad9005e00b801f068a3534233853d000a01148fe8061014a433c9af4045802e007c6a6804527ba038c9af4045802e007c1a284670a7a018201bc60f07aa10ca00bc0170f39007e0028067002e0fac307814d01de01e4120806f08ce00dc8fe90ab023603140f684b7013648d496d801f1e8e02e47864037800a053403c824108ce01bc033801707d602bc8779367008a10349808431074e00dc3be938f224a1a540444037800a053403c806f015e4d9c206801707d643bc2189301074e0bd41238036834b3bc41278edc81131dac39a9332806f3d1c774865b006d01e6044800500f2053489d91fd26ce03bc00b81ca80f3001404491fd029a03bc00b83eb003e01e41ce92db03273d1c72182551df101e69b383051a564b6c03c8d2723ca34b40d285a0811305340778005002e022489d819326ce072e6c78e431df2007c128892b1e1a0a2ca51842513cd007e343801e8327001404486c308ce11dc0a6913b002e0fac13c840d2602096421883a700560bd41128ef91e4a24ac8b58ee881130534002801707d602246c7819281130534002801707d609e4206930104b210c496d802b074e0894718845d1e8e27fc774847708ce02248a28f24832736447218f470a1e095412e8ef91e1a4b6c1648774803f007c39d414d80ce183c30a94a50bb617340a686c308ce1464258859b229615aa0a6c0670c2a529426885db0326072c0a685510156088e3308d668397064c00280670c2a52942ed80170c1e0fac05b8e8308ce54dc2cd8cfb27de10241a98430832700140338615294a17842f185db002e0fac3f0850f00660a54146860f012e4fcc3ba835d0f99053603380170a32119c22e406780ce144c0028193029a090430791050aae272c3c1859a81370e741cf842503ae026a0a6c0670a16144c030814c8327019c289850b21a6064c05b91a71185064e260814d802e117204fc3512219026e2ee8d6680cf001486a909d00ce0a5474c8f6d0135019e00290d5213a019c2068409084a4fcc00b8f0d1e8e3be4129850e80cf001486a801707d6019c2188d8f1d463a1c505822f023e011c7214067800a435484e910500ce0fac15089fd000a026e67d80171dd202ec2874077a7e647941ab83550671019e13889f900ed00de13c85771d0e3ba422e803708ee119c1118f2510364254033407785160a3c002801707d6435484e94770fc23ba405d87d4802f0014167800500ee027c00b85030136185421788b32642072a04fc09b00ee027c0cf89ca813f005c002807723fa)) (q (ReplayFast.packedGroup 6 0x1b9c9408aac863b18042f480170c3a47b42908523164e042c18e43cb8c3a23144358319955e284455b421d880e180400b861d1bc622ec4628feb10d60b44116831915e1049e295873680fb01f4287844880fb087429588bf0fba1fec45d888f079617a430a845f024e117c00b83cb000a22fc3fd88350fba22f404587db00fa087429582a308b9117e1e58005117e1fec03e821d0a562fd498c8be488bb2b140318bd6843b01f445f87dd0796001452a8a4d0a521b9c9408a4a824f033c37384e5024e1ca4262821c84ef091c2a8407d80fa22e41e580050c2a03ac7f08fe526724b4c0778707009a52942338501016e389203ec8b90796185403e87c30383091c22e41779dfe070471c407d8c02079c45c8fe11fca0f2c2f48017054615dc30a8a470a52527c99c92d3236e05c40bb817301de1c1c3ab807d04ee11bca52846708ba1eec1f6845e8a1b103c859441d8a52187a1e5c22f0a220f2c286841c8797144411783cb083b2d1c1c9841c8a2728445b643cb802e103c288822f0c2a1f0c28784cf05d203b445c87031e9a0f2c1b6923a87972314435807916fa0f2c5b8451185a2005a224c5ff0bd21122287c6010bd224b2224d1ed0892186a286c5b5265a2e7c1c986010bd2534c30d88c510d62e7c41583df16dd10762da85ff0bd2186c462886b168e0fec20e84f587be2cfa267c3ab1e1a214c1c490e8831714a40c544b18fba4a0222ac5290dce4a02228c70706a3042c124422f85a6005a0e5d245206d065e2948f74831717fc69787ae818f14a42958a8080f31b9c92e40778a4614ac53840618bee06b403080c6802f01dc5c38077157601e400b807702b3342c3e3818b178d01e603b80791575027e29a8def0cf101e600b8077148217fc2da93050c362e8c45c8fe522da4c045a5401780ee2e1c00b8df500ee2d2c03b8079165a18f495a891d16420d447df407980ee2f1c31e891d1126546c29792b5177101de04f85290a56291c03b809f0a52065c00b822f195a2bf48338df5121e30044498ff480ef027c29585230a4217a4228800514d629c450e84050c1e119c00285b50396554c03c93050e0e1d5c5268a6d0fa605649c790c903d206ac03b4451813e14a400b822f05aa3192117c09f002e37d420285290a4614842f4822f16a201e45df422f8b6a2aac29192b51571027e0cb809f08a212c422a80cf045e2bfc65686e7195a17a430a85b52a364bdc45d8df101de223c38384e5098a5292117c5e9045d11562588451013e065c22a8a828963114404f800516d5114600b8197013e114222ad067121e224ca8d8a1688a300142f485ff004a187445d8feb09621ba4228861116f617a430e88bf0ff6033c22a44b19552419c53b4473819e2cfa228cc2920ce2fd2224c5b515a9027e224809e848f119c02641a38b6216d4566409f8bd2005c239861f11723f8404f86c3002e11446fa85e90876091c20194fd0e9e05c42588f310c1e4fcc4ff82ab03463d42258cf311e1a04fc9f98e43060a133a123c5e91562534c5c041a3a20e091a04fc6c3002e11446fa81970bd211cc30f88b911763fac16a87030876068ca7e817109620e647988f471e9a268409f860f1c86027c77c82550cad12c620484b10861133e0e087fc8347187c45d8feb1172102421d85110345027e8f2809e89630efc91d4451832e1a82219c6e30dce2bc20d1c5e90fc9065e0cb87930bd2005c0d185f70aae114425484051bc6183c21987570b3607a428693aa895316d42d88af488e737d421944518a4614a42da8b26886717fc30e88b9086e11440128c190b662b520d1c19708e62a4c30a85510866001407581a3148d10ce0cb8473152618542a880050bd2009407584331cf511ce0cb84730a4614a45df4473802e17a42ff861b117237d421b843a88bf17dc2f4861b1176223c26284cf0c6604f439987ad0aaa1b543fc919309c90b9686a88c0832f0b940cb83138a5214ac523419788ce17a42ff861d1172013421d82e5000a065c00b404d9fc23f9430792f3293e01348db42778bfe187445c8fe50c1e4bcca8f949f009b176c02641a3a0aa39ea0cbc55721e6272c2fb83ed0f2607a420681a3035606b403084d104ee065c1ec8453084a393c189856a88ab049c07793aa85cb151400b8df508ce112429484550e2e03bc1728405080e3002172c5b505c9115629485ff0a8a37d42f4861b11723f840f98c01080a10a2224c449002d11462da8ac6889317fc2a285e90c3a22e40f98df5087717a45a88025168110ce51b80cf16d5109e2028ac6884b17dc25443a78a5214ac51743979ab22f221bec40108e50d762fa84f4810f4414043430d88120c32090c57702410bb61ee82ec850b001414243578c1e52d20e4c3f91c9502ee1be8838802f02ec0e4801706ab2ee42978bc686a32c842978b2c802f072400b92b516950ce638881ca802f005c05d852106710b9656a86010f29072617281c90b6a17a431a40c7818e09da19cc10920360564883894285cb02ec2918ab905ca4ad455542e5817614a42958a2f0212406c58a81c91222112207dc5eb01f509660028a7281f70f8407d41f3880e07ca0e4cbaf017614840e485230bd209620f9c4670c1e3f947f081f503e603bc0b8815920f61c1ca0985a484b32eb42ff82590b6a0b94202840717f50b9630d88b91fc2) (ReplayFast.packedGroup 6 0x5840b38028869715141a5424984de4a6a105c2490d850826104820b10a9143e2a1850e8a9f182429d451186ea1712213c407084d013e3a183e5009d143e23390c91e0113be112802887633b04942434386f632a448f886b1236211448c88510ebe42641d883af275e1a7c1a144d5aaba1d742d689190fb61352262c5250d621c92062cca906f6031218cc71114290a1e96a83dd070e0a1a172c60b1fcd0b0648d884512322144339428789de247a132c8612a2d07cea7182a6831b47d4388818c81274a04479894a807f2afc01f84e101262b0455b81f304ca2bdc1fb8aeb07be545c43088411fc2099c388833b250a4b540358b0f165252e45674265955e07cc1ef86e71562099ca8b884b0c7e1c4443082650c0e0cec55593c9156907ce55b8abb03e60fec1608aab217a0a1ca198aae850f05c41fd886110c63f84426883b250a02340d58aaf142e2ad41ef82870ebe0dec80642c187f6131418c41f3a49e2aac1fc8547063221844338fe10fba4a143038aaf157a1b9c0f992bf1571024e5608ab7012600fc55d82c11562143c16e82e5123e21ac9e08aac85cb0fdc9428ca905ca2b449e48b108a1f2ac41b7839115590b962a784bc81272b04168803f05ca2c5c57083fb27820e4435988611fc221349428b290a1e024c567450f84da07a420994f1217a253c587817105c249b2049cb1707f628a457093c110c23f849428b29009a119c3618b21016e024c71e44c590c23f947f0949f250a46dc0b8858701190b9601f86310a860b062628ab90a4a143c55886b1080a1c4439588eb1fc24ffc3d8808d05823ca41728f2c85831d5c28882c10d2e31a2288c7571e82141c634450f8d861ac42a38f28898b0fcc3c9826d05a21b0c05b8ab90d6238f46be84c51e66125478a906121e22ab2285cfab1f76125473242c187e61aec87d86f90581139e303863e898b0eac28683a887d709b420786a486b3130c34b84ba866f1014288403f866e00fc3dd4337807e2cac59c8b370dc6524c01f8007145a0b54262403f957613145608ac3007e1c0c1ac86e3066d0d665579067120a3f841698ab125aa139a19bc0eb1d02099650b80cf155d00fe1f582d50a1e2cb42b68acf03d21034809957301de0cdc2858af70e2210bc570859b26022ca4301875d0246003413291950aca0d6401f83d88b372b8457b8b0f25b6502a285c56d04022b3a19bc50f05aa15b456782cf15ee404c5968711066e3d442858f310e46434c7a3456d94522cb4167941515ed143e5608ac305aa143c1678ab10e22285c3418aab01de404a19bcf4d066e3d42287c2cf05aa2ac4a0a8a1689cf37d455544298a8610a2262cabb15822b0c2f686e3003a2ada258c71f14f911be2da839309cd05f62d585ff08021d8c0be85bd1bd9056623781590962074430a87c301da143c5d7415988de13140e88bc70b5617fc6fa856d0b7a342c0ac8b870a6a1d7430f88b9114253842c5456d83a22f1c6fa845f11723f8431e88bd0fb6022c45f87dd106a1fec2d58a410a6a018c5b045558bee272221ac395086912c6a6581d109622f245e3859f175d12c60e88177096215545e481d108be22ec7f588b91fc22f1c31e867916ea0b3c5c34555820633fc67e8df519ca09ec1008c9e8a231c4495e431387fe1d84771417da2fe05f4189450faabe2e52272c3e91bd5131623781d128322d2a258c46f03a2532c22f88b91fca26fc5a5446f82ee07445e1418d902e24740c6445f8bfa366222ec3df078314a4abb408f811e4a22145c28b07811126139850c87970e1449241d183a217a40bb83cb08924cbc5b144498bfe17a44348893214a47b429b43cb8b561d746aa430787ba085ca5383b9060d08c62b38c9c83a305dc1e581d1011a16ac30a823086271d8c95441d187960c4c14c81d1089217a42ff85ab0c3622fc3fd845d263222ec41d88b91fc24a141da83ad050e2d9a22ec5e90bfe16ac30d88bd0fb6022c45f87dd106a1fec5bd802500c62d52224c5e90bfe16ac30d8a35148e1b9c45f87dd250228ca0e8c313059e0a640e885ff0b5617a430c88bd0fb6022c45f87dd106a1fec45c8fe128622e340318b5683a30b3c2f48a47004a28da0a9c73d2532054c0e88b56853305dc521803b050a0a6221dc4b1117d10d63ae8d74879710d41e58df50b5617f42f4861b11723f848bf93c9199e18f41008c90886b05dc5d88df5079705dc2f4843b079617a46d78b510a5210d221dc5e9079617a45e68529004a0b4c5c444358bd236bc169843a874f45fc1d344198eda01521e5cbb11b5e2d1a1d3d43117f10e5e3ae95528383100c7094177838205da15ec3e107f617fc93b82bd0ba6218c7f08feb086a4bb218ec5eb237509de4888418845f0f7c5ba41c1802e18543e181c101da133a0e0c01700fa0e5c5d74017802e05de03e8aba802f005c100807d169608bc2da8177256a2a4a0bbc6150c3e22e47f2804d04ee0704a4f8467085e02dc0bb422d9fea410c33c407d802e080403e421d87c2560203ec21d00fa2aaa10ec60100fa17a4224821d000a0e9c1e5421d80fa005c18e88b91fc24b4c383821d0a4614a41a88b26843b144403e831d1172112430a87c3043a363c798804d0a0206b210ec31d118a21ac30085e9045a284410e444980fa08bc1d3822f0bd2180430e88bf0fba001403e8aaf1582))) (q (q (ReplayFast.packedGroup 6 0x318c64583e52712181c6fa8bf28153018415883890152331465d8cb307c217b42ee890a81530ac41c4825500c202a41688d03191a321463c83e5069d02a61588389037601843e082d7048a085414b80a919ce0c849e483a10ca20cdca0040a985620e2403087c101523e7a122c2b1071201841228ce707ba20ac430832127920fec19b8ca11a0207f466a433787f60f74415886100c20cdc6848cab03fa337a190cce707ba17141fd832109cd0916158838900c21f040548f9f01520ac40dd8061085609122e2cd0919e2309c1b78caa89cf139c68043378dc62f4212ac06104f21c0c681825505a6171432d8cc51976323c66183e7066e419a32dc06104f2340c38182170f763df22e2cf6f246e0a0c91c842f04a1095603082791a061c0c15887c103760e247cf83a104aa3df410b8cc5197632cc633834f8bda242a12ad23f24723dbc75c8fd31cda06f412a8ed1069e3e322cec06d0b89094e009800f0371094632d825104a6097472942519f120944734425b8b3a096a036c67300da142a339c48d0932126c730465b9f2e396412a8f8283873ab475281c31c55177666286e31985171672f8e628b3b316c62886e318b1115e029845887130e2422b8c468b0f2fcc2e28c048153161c15840a38152028c014458783760eaa1c4c389071e32ca12dcc5b188e30ec6288c3707ee0f841c28586848b1b543e2859d24ae22dc7b58f9d013a096c12280731cb5167662d8c47187638a461b406180c20b543e180ed0b3a0b54030459d80c20b4432d859d03761de22cec59d0bba4f2460745dd8b3a196c0dd925717a22e2c21088611fc24ffc2ee94df180917761ee8b4f260217722cec65b176606ec92b859d17a1196e03082d500c224e415842c981c21bec164465781c21bec71745db814e083a262d48d03b50bbe1f893d082c70bbc0b1914288af0e1461d406180c22f421dcc0ad03c90b262fc8e2e85830e64174950f0d7a445c34a864a84cb0ba42aa42118e7a34fc36a802c8417115c108406180c237d432b401b8d66006a0b7c5af077101865bc816f059201841328c0f05a62ffc3888be327aa0b020b7c2c900c2082c1698265188e06ec15886b30bf20fc43e184830f521b54379873d108605bc383810b0992150498e946d19d61354671420b8592018432b839f27aa2e9c5b2835106fe1d7c359800d24ce3c0c88380ef04150b2632b865b17322d9410b838b0d664e32030c06117e613141328c7915de51ec169840905d20e6491d88f715de50646438c630e224b54a33891d02e2205c36293390eae03bc1648c7f0d6216dc3c78395185d13161328c7915de0b4c6358c630e22181c203826518f20fb43c99419071a51ec96a9467190e246448d891d02e21f6c3ee8817267203bc1648c7f0d6216dc3c8873d0bee176c3d68c850daa1312160c2c1181501865a793b10cae0184337c2e9073215521b0c171123636b442294ac80c3195c1698657157e0d84303840903ce0a0c5cc83ed085e0e341f187931ade01841ec82e110ba2e2a1b0c4070812079c33782670e224b54a338917123605c40bd884519820abca63828304660b8421783608cdf5064653465b885e0a0a32bcbb304cb2f441328b788bb7386c0fa85db190d191620983b70c89178e24181a78212184c2a081a6899f04242a086131c5e069e8a080870e0906863a8947282db17e43a8816d08ae46d200ac1072036184c85e84c90a82146c0d381a10e0a08848cf81112116113c00a426584ca377426745c5842e2f8a267c1bb082e0ece3e184ce819b033430383b289cf306c2738ca089070fc469e4281a94e120c14045c38992170a228c5c5205d099622884170562099410085e28c8b184c32245e387f650cc4308fe10f264a141db8c1e88e31d5c36f426588a2105c15885f927ca1e4c23885e104ca505c1fd943310c2195c1fd85e28caf329c4f58cd88bbb17743018bca84cb2bec58989eb04c917869f293fd0bc111c65ff83fb099218fca1985fb0c06218460f88410f1201ac07784708bc31784569860327d9194e2d688fe8c8b07a4264810903f615042f286f120f50ece1d987b488a31914228841705621e4c1db464587f2178c5e545c38f1211c2228c451082e0ac42fc879309921504307878908e213e608081050052088422b84f888e3183c2a089f10e0a021c23885c28c6b181c2ee4451a7ca11441fc85e3a99a50ca2f0c63f15f5177631f8b8a8bb703bc12145c58466097a2e1c221230916961339517107a529a066c3f9173203345e5445188a2329a066c0cd1c3511462738d0487731d7492c943086a31db4a31800c867f334c0c18cf685630ac45e2433b820a00a2158cbb3007e2f441a882d108a105567008e0d0792063c0ca820f02aa4a6a0fec84d10823f84388929f046a0cec2fd82b1077203bc19f817103f911462d2845116ca2e2c5d3859b8e220b061608ca888a34ff45a7435186a22f4220dc3fb16490d462cd835127ca106c9cf894707222f8a20dc20107f6106c43387dd17e62f8c37386b327d64afc3938c1f08a2305a1a8c59b27ae4f941fd841b10c2219c7f087dd25a61c1c32283508b37166c5c593e517a218fc2fd8603200e505c3294351a7ae4fac95f8bcb06a22ef22d2d3d70b3b0dbc5c5459b97162f449f2863f0c0e2d3a2c3c5ed252115b6050802882c3) (ReplayFast.packedGroup 6 0x4e441da83ad05d20e64177457f8c3e13fe29a8b8c89cf2e3404f8b6a89b72bcc0e88c9682a717ac22f88bd011616ac1f48a3702fa1d745c089b70732054a267c01701c62e0a15ac6432365005e15a8df5002d0ad616c8285056a00147288418867317f45b68b9b173a16a429a89d4802f005c0718b9085ff132417f42b5802e101415a8a211a160ce454342b595660ad45cd44cb880a0ce2241c5b5013d113e37289ae887b0ab4583420f955e027c56040398a5e55d200bc0e3002e00e46fa820e879316a4670420f841e505c3b6800d0eba17c21d0c405176a2dc41b28bae8073005c0718038855b1d7421e40398072103496e839f0c2a0b643dd875127220a5c9c94039947a17fc01c8baf0bd214ac156800507922ec2156c52b0bd217fc5b8826725d22edc1568b9f013616a41628bb0855b0e6c1564039947a185401c800506ba2ec4a18891d112616a42ff8bb70bd6186429a8bb4807328f430a8b7100722edc2fc83a1090500e601c8bb4874310d45da42ad880a0ba497f8de51b9203bc3ab82330f663fe4156401781c6005c6fa8ab702b218541d081590bfe2edc2f585b5176a18f448b891d1fd6224c33c861916e214bc07081f9a6be2eb200bc0e303f2005c50b8ac1076335843e441f9802e0ec40ac85f9081a1e4c0fc8a470b6a18f448d891d108a224c30f85210a5e28fc30984c91fe6407c07781b500d6113c7078a3483f3056419b81670bf20cdc2ff840d07e21e4c0f48613099217942a98751272203b42ad86d500761f24a18817d12322ea43ae904105d20e642c5934703f110d636a87c8879316a469794308763168c00bc017147a2edc2f58027176900e637287c8802f07a401c83b10472005a1d8c103080a17fc50b8ac3250a059c2f5891d1126186429a8ac0807307a401c85ff000a040c2d59431123224743ed88930762291c21a8a328073056430a83c9047200e21d8c3b10c3d0f262ff85ab2862245c48e8feb1126187c1d88a47149219e451a43b18a6a3eb430d43a18bf2178a1cbc6ab0d7e211c41b8632866f07a411ccd9b07aa080e29e85891395038e10180e316fd080e071820304720cdca0b8b950bd22e6c0c58b96866f080c0c7823981c6080c11c817702b22c145838b0b0bd2062e2d4875d031508e61fb8239082e18543e18dbf15662e6c5b683930bfe1c441ef9482847308e419b43898b520e5a1bbce0107923834708929b0bb50d962ff87110dce4b3a19bc1090c2615048a08b9d15662e5c38385eb1bf508e630881090a8235348a08b9d15662e4c38385eb0b663a2a071c0e3047109be0ac8ab084b71db437f800c8473096c11c42258b6a16a457c40e381c6080a0d3c5a90b624f3c5dd41678b6a16a455e40e3834e07a407183ef0c2638040aa818f078e0f24053816701ba08947ad832f0542157c2b1875122d1038e0d3820f0c2a505c20b87c3031e03b47ac80e316ee361c5aa40e387ee038c5d28ba307622eaa107c41105d20e6ca1141a7882e18549e981a683171c440c541a7834e05642ff8ac307c209ba0d3c20f034e4fe2107c3f7041e05dc0ac8336841f3d64107433795762b0c55783b11579025604a8260860f2e941bb8b6284df2b049c48aba832b09bc8e2418fa82e04243098e0d031e06542a08705044245041a5919e841f184c08483f70992150428d8707083e15fc430420384062dfc1018307066e0a1420b861506ba0bcc107435d8bf21bec2414337882e0b6a183c203047312945c74203840608e451c420384720cdc1ae8365050a16a41018b950bd2083e18395568407184c3c981e90c2a36fc32383211736243406580db0a6a083c10192f686cb105c5b6951710c221a47f0889306ca369404643658f2607a46cd82a917290d7655983930b6a24945cd434f8bd62e7219bc239094a2e72190c7930d110c1e45c8fe11b490bde20b82b18b520232134c5350a562cb211cc23904b7105c2d142459126555a11cc2391492342c15e4239848a0a1412d83f70bd617f41f0823884b70fdc94285a9123a224c4948bd4848b09141fb8f59083e21847f0825b1b4a040a12dc61303320fdc7ac841f10c23f84a3892ec848b105c30a83f70f7e0914002825504b6056438d82bd1585096e264853d26d653bc8404255a3623cf2122c6151eb2107c4308fe1048a4a1401c42458c2a105c3b881e91b3605da11cc5a90b7d055e3b18de2820f0f7c31f40cd85c60ff4a638aa281531d0c3c688f711f222847f5936c80f708e40b182208023004403087bb050500460088bb2806b06441b2401d889a00748404011973201840088bd2803b132c27f948506b9004600e8011006a038416885f5099d00d6008803507060e1403d810729823f8a03dcb7917a20e1403d83f720d20bdc431407b83de178464a403597a201ec5bc401180220b441ee8bd10c6a2d3a008c2d7006a2f441fd8b4f07ba107c4308fe1003a03340088b78806b0e0c5b2401187ba107c43181e71192212441d88611fca136c70e86e50b762d9433d8307129607d41348035002205143ff8156803b0184054801d05aa0b4c6178c5b1876314461b8c5907c64e243038df517c500760308245198a32ec65985ed0bba0072122c061056202a412282d11a0630bc62d8c4718a20e241f1834e848b0184158825b0153018412a80a905aa0b4c6468c6b190a)) (q (ReplayFast.packedGroup 6 0x133406c80c88703152c8404361979e47d45d543458216353218fd473063e5222189c31301da0bd404494b3068a103c27282de868b0cac08143138c2a1eec189842f0aaa0f441748239065600ea107c20f142d0cae2bb841886274f4c3df42058ea61d2c102420f841e2b0a173c31905ce2ec200ac0150c89069e17a8201011106362ab905081c7060c7664089831a038c010821d002e02241cc840907d21854746839906260ba41f485770ea24e4419583290cea193416a81a70e021abc324876886270c4c50b9415158102260c68021043a005c0448aaa86272b5450c82ab8a6a16a4ab193fe84b347d40c18fe5117249a4aab85bd0c2e0c4a110c5f5099213e2057c3e9015d063601080e3002e50640c641c191723f841d3418d82b20fa430a818d08120e640e093cb1d1907060c68399081205641f486151d1a069e1cc82e9184906360be8b4482db0e040a6cecb085e3af207dc91d2861038e010821d002e03ec2d1814d156e05b42d480e3158505b61fb85fd15ae16a449d414d8b5605640a6816d038254f42f58fe517aa22e470589290a4214bc52484c92a3a0384840416d8952117c462886b20d22d4a0a6c65503822d1a091c861265d03ee010821d002e168c07d8ab715820fdc56185eb23762aba07dc0fb0bd612a432a8b7d08065434a9e40fb8382117c45d88c51fd621ac5fb8c1117d619e460940899582063455a4021804203ec10e807d011202e45e64089802e087403e8b4d01122f0c5e68b77029a1804091414d979a069c31e891d1126187c9e7852f1775022600b821d004201f40448b4c82472f3c273803901964d7c5dd408988062f345bb8abd04ce4cb4388863d174a0d84a33407d843a048c010808900fa0b54002407d82da134c03e839f07d218543dd923527e60534269870317aa2dec5b38ba90dda0dfc782414d880618042f4852923da1d3c45f87dd09a61c0c0a68b7d03472d543719280829b01e40a682ab1de9048e0108089043a005c09182d5013d05b626982c500f9048e002809f967e2d442028364811300840b6839f0c2a08840b6809f043a068c04482c5299502263008345153e022412c8267004a048c290873f15250d163e386e883470d140b6c1a302ee18542a094b304721eec0f583d705de05b4230414787ce051a0d1c00505b1027e00b81a3013d0ec63ec8678849f029c2b64221858a05ac80487bb014e1a320d1c345169504061278b50813f087400b809f020205dc30a87bb296505b622181050442424a080c1770bf21e4c30784c90a820bbc3c48105020208840b68028813f00141d88b3f16a205dc5188b5309ce027c065935f03450ec65a883b11a16132c50c44e784ce198c33c44db82b22ca2267c46f0d1d12c62d88bac85cf0af45e7414784ce100c30081e70c360a249828ded1d1626bc45c875b0eb21c4c37588550d56051c17344a98bd62d4a252c4f50b7d120e0ac8b32876b056456843198bd62f3a117c22f0c7d093e59f867916a5068637283e7063100861278bcd043a0684010824f1762100c30085a3076a3e0420f886310d23fac44991ed179e2f0c2d885eb0a821cc21dac0e3179d0c760ac8b18849f087401081a10b460c7412782b2868b1e0401b42b3894a2f52127c6150f8a0ed420182b302ee16c4237868f049e2ee2159c60105660f54a5842b3880635341a280ef0e0e07d440a8fe5108a218415943b5a966532c052431d976a0ed418e446f8aae183c2338545015a12ec229822309a2040428b43b58b624ad45d6431d843a2edc2f580a485df183c3c985f90b85008600b8b4d002e08742d18b4716a20fdc0108b4b049e2d4a116c68b23d908760478b7e818f031c258417b8bd619e4297926e811f023c10e817b002e2d04300822d05aa0e7c0b583b90bd62daca89861b11763fac33c8b8c845b005c0bd8b410bd608b41428269931a555a116c017011e05ec10e8b6b168218042f58799146e049c5c3822d2aae186c08187812a2508b61f485eb117222ec7f08feb2a921cf491e9293170108962d48102843b05ec2f582bd1705068614282da82f7023c5c782c527aa096a0a9c183062503ee16a8284811f2dfc00b80fb1562023c5a0815305aa08b20a9c1590bf2195c337932d1701023e047815905322b1c50f82691359023e5588153034208740028225050a05ec0478ff50afe2a0a047c8bd011628dc0478b5682a7068410e8153158d087610e8601063a16d41778a36863b287c57e8ae700ba2bfa10ecc03158e293c600848317d106865a0821d09520684112421d8c022ac410e861f0c3613fc685421d880e180445c8fe51fc240743d9949f0eae05c43628b8081f7005c16e85a301f605dc26d815915f22bf457f8af70bfa087207dc6150b461f1418e80e117062ac41da860107f203ec5c743b59b1e300c1da85fd0e162ff21dac5eb08dd0c762d184cf076a0fe418e822d96d62e341168b8e899f2fec5798c9b18be08b464e431d95fa2bfc18e8ae6876b300c5638c0117d217ac31c426f8bd20ab2071c5eb10f5005e00b80e304de2e0c8fe83ad9ca2096a137c0e3002e09bc6fa8b8284df005c5bf84cf002e09ba041cb8d16d6020c5c742ef89ce2e3a137c26f15620cdc11282ef02a74f2c1428153171d0bbe51b83370afe22e445d8fe110762dac2738b89254a2e3c9428b8101da) (q (ReplayFast.packedGroup 6 0x215410a9402828709645b7413785ea00749ea93910ea2007c00b839f27264c6c0a14125824a342a07dc81701f5049607a946e8103100c144946b030628ea00fc0810402007c59f83df024a00749ea82771689049625482bd16a5007e0408201003e0b4c5a3411796a62d4402e8a3081d32eac12c8bce8103007400f816b031a045c1fc812527aa0e6c7ac8081286621847f2862102e216140f0875701d217ac18c94f72a3a2f541c8865281d30074092839b003e05ac08b83f9031a4f54040943310c23f94310817103c2218c7f580e9048a1a3a040c1f116ee2d5404093c0824b045c1fc818d034e04dca19886110c63f947f58361024a17ac8dd91f5179904de08b818d16de0c4c5bb4117831a007400f82d30c020ac417493d50736103c32a8117026e187430d82050a420f24112923b120904de00e82b105d20e6c2078136822f195408b42b1831a007c1698255973e09645d841a78c2a069c00f418d803a007c300816b058a0ac41fc818d04aa17ac8dd82eb141e16c45df8e0529122f1a175c8c510d654041c88b6684ab0fe42ab943310ca21a43ed889304aa179ca6594f70ade2f541c894890d661cf43f6879084ab1804267861a831b3d641fc860103e206343108b7d05d62dec300861d02e2155cac0852f18de218c7f594b70e7a459412a42eb918a21ac63742b1803a007c16982c50caa155c0b58b71176e0f9c158890f11262ed416986550c02186cac084b1068a2eba158d54920ce19e439e916519d108961f390670cf211e46744205aaae33b20d3c2d327a506367f28f590ba62df20a9c7ef079104965d586791751045e1348c7681d30f7c87540338bfe069a00fc01d0066007c0b580ed27221d44a6e8a630659007e0748125006600740c68103238e007c2d881171535007e00e816b003e03a40c68103147a0e7c9cb873d0402054c5188d0b2a9210dc482418d8b5204920a9c01d01d2049400f803314de0fa41cf85a90b620bac081811714e103a600e816b024a007c01980e902a618040c683e9073e0bac9cb948d0e7a0f4c2d48103040a045c3474205803a17ac0939549121e224c30e85310fde045c5dc418d803a08948e381170961054e00e8125003e00cc1008b4707d20e7c17585a90b62040c08b8b4881d300740b58125003e00cc042818d02a60fa41cf840b01d20bac9cb948d079e0f4410285a90206155c11c81170c1e03ac3f9811100524c542e68e9301de16c40f8860118f614ac7c341f18bd62df20a9c01d0b5216c4081815318e90636092801f0066080400e8beb07d20e7c2d485b105d6040c08b8bec81d30074019861501d212046c84153a38e045e055823b0222045c6a680ea824b049400f8201146228f4524801d02d60e7c68586010c3622ec7f582451469049600e816b003e00cc100812507d20e7ca4683d305d206340f88bab2a9616f4a6581530fde040a0f8c601003a05ac1cf85eb0c3622ec7f581f1048b552439e939683e317ac00e816b07d20e7ca4682e916de0ffc144817103bd063610084a9006600740b5801f024a0fa41cf948d05d2541a092c01d02d6021432a8b470c022edc30d88bb117e3fac4438b7107ce049caa487a1175e2d7439e86d526d23d745d694970d6e14c425140e9873e0fa4174820f2919007e20b8033003a18540f881250562180417b816b0aae4d541da818d0bea1e0400f83250166067403a807303be24bc3df82451e1203a21dac3f91eb2107c4318feb0647292451a906714810ac60928d0b04020af452b412583e2105c30a87711eb2007409283f9083e21847f2862102e216a408183231eb2376cabb85310fde09564e58bb8824b07c420b861504021dc400e82b10fde04920f8cf5903e2342c87582010e7107c620b86150ee23d6400e8255020607c487583238fde532a0f8c2550206105c019801d03e217ec19185570fe617d43c0931501650c8e1008615024b03ac09287bf1d0d09567ac85fd03e243ac6c3897e83e3080425481a787f61292092c4731c922fba019c01d04aa0b1412a801d034e0e7c1b683230c0205ac0ee8171076a28f432a801d02d607740b886150ee21fbc3df80eb1c8600cc74380ef024a07c21dacf5903910c8e00e81a7073e08045a3801d0402069c1cf84a904aa18543b88f590fde1efc0758a311c863a1c092952884ab069c12a8a6301d90c4e8fa88132082413212ac01d034e0e7c04686150f7e16a479e424594b629742e88a68841f0ba411f812f02c1069e804801c82870b140b593910ea2076c1968253259904be0f6844881ff0c8c8cd401d803a0bd404482d105ea022400e861501fe0b3c3b890190f86363a07fc01d01470cac142405b9d1637b497a94910511007600e805b02b21c0c30a8ac1157610cc6ff805b003a05640d380a30b520bd404482d3041d028e0ac8177076a2ca42418aed166a18044ef405b80b6168a040c24510d1016e00e866f05ea0224169832b053101661958058803b0bd404480ff003a09546c883b70625007617a80890626032400e81430145007607f83130a96016c09780ed0039016e07f8e4306260bd4044854b08ee032408e84d31d46050402d80df089a050c78c84c3097600a46989375010224aa0a1c55b0285110e1ac84c30d7a19ac3349336874f25fc5ae40ff8c2a1f0c17a808905a60c4a064c27301fe) (ReplayFast.packedGroup 6 0x6345a3860116e2033451e8bb500ba2edc3c98535006603bc33f93390196033c7f28baf11721fbc9af861f011a169c5d640d9833e0572066c18d00f62d1c5b88033176a03bc99c8815108a042c0358b828193079c0c180cc813f1ad41d840818322058a03dc03301de063403d8081013e18041fc81f51fca21845088a3516ea17a436d409f813e28c203dc03301de007c03d860107f207d47f288611422032203dc18d003e2d0c040861500f5020601980810c0203bc1fc81f51fca218400f9517019352bc5b640818bfe06340198b3f0102042c5a040a1855a290a019c03305bd027e5a58b3f0dea2d4203dc7710fde557c046405f88060ab201bd4cb057a2f22019c05f006e00cc1d08b8280bf017c01b803300f60f540a9407b8a82036202fc03700be00cc00f8b9116e22ed45c185410c7a1edc48e8b9f1126187c2978bad015a113403d4037806600dc25885a908de2ec201bc033176a017c3008037175e2dc42f480a116b900de00f803317222dc41f18bb5006e113c5db4037819217d40198bb5013e14842978bad099202b4226935f05fe0d6401b84ba813f00cc00f85410489017e019818d168d00de06f86f3068a118c33e40338066027c01b805e81b302b4226935f05fe12ec06c808702ea0d1202fcb7b2a2e21847f286211fc210dc9768583179900de01b809f0066180400f805f16da2dac1ee863e80bf284443083df0c0216a431f8437171100de01b805f013e18040198b7b178e37e42f4861d0a462efc23785a9179900de02f80c9006616a45e68107006d017e04f803300be180400f810116ea2db414491ec820318045088869112647b42d48bc308de545203dc07b26bd017e04f8033003e017c0808b6d11f62df2080ca1110c2218c7f28fe11fd6188433c843725da160c5e7405f80661e4c02f83b70b522dda02fc7930192027c019801f07be284443088671fca3f8441a862102e204042a083b70b52017c96992ed2aee1c1c3ab914102ea14642ec8345090a2eec8178ba5074e0c1c19e82170d6a097a083c0ad089a152ca4484bb08da0612080c793076e2e5c2c192ec813f00cc0838101031a2d2c04f8b408203063459f951710c63fac08087930b521fbc5a64107831a2d440198107031a007c5a18b4b0bae47b42fe8b4d0b6211bc5a4410780660fec0c6801f16860f7420f886110c63f847f581010f2603242ff87b50e0e15041db81750a322d341a285a7169100ce0198277020e08bc10a85e9178d08be30083130bd208bc17942778066007c08382810bd22f1c5ca8b750512284430f886110ce0d547f28fe1106a188423781711786060c5d183a70706085c96992ed0e0e1c843ab8450842b085413b42818626041a12ac5e91695041e00f818d04aa2d0a019c01f0bea0bdc01983f9020e0c645c68b7b1736099c1ef943310c620ec1408217074d0c6617b8033020e0fe4300861b118a1a9c18c410787f2041c1ee8289083e187c430852f1fc24b545c282032abe2e22083c601003e2db4083821c8067063417b80330b762cfc0408b4085ef0bdc18983250bd62f543c9801f17360edcaaf8bcc864b0c9419c82890c3e14bc5b9846f2abe2dda19cc3251bf2187c02fc3f9286621847f2862102e214bc2908fe101924bb496987570e0e45044f881750a320d145dd805f06710d16a43846b03090ce69ef902f174101ee25d846b00f50c961fc801f0a2621844348fe51fc2224c310861f02e214bc5c989cb250a2e5a18cc01f17350c4e300861b118a21ac10a801f0a250bde0c6801f05ee2d0c5a4846f2abe2d3217bc18d003e11dc1ea82f70a5e301c1db955f18410bde0c6801f0c3e175c5a14033831a00ca175c6d505fd0b2e5d68d4d17610ac67f28fe109e6527a122cb71048a2e42144c3f90d5109de00f8b9b172a11745b64255831a2d445a585d7083909163d38b5c844b0f742ff83fb1ba908561ee90ea80af114c2b8924700ad08161d181de835b155c16581ac831b06341a441e1aabe2dc20e7c201146d065e5238a351482065c51b41c1aac228e20d3c01f067228e2066c3750ec203320c6c18d031e08049e48b8116de2e8c2028365175106360c794170242100400f818d16ee2f0c5c48365179906363278e09172e05c41ba82e306f9051e8bf84230d71050e5ea8535149104de0e78a48824b05ac1dc40e9a52655748db8b9f08e22ec2050c6e70a5210ec30c4081968e041c5a8401f85ea007c00b80a1010212a40108389011d028605085e927221b5404082f5003e008400b801d16964f3c5a48b510a5e1ac49348d350e59028617a801f004216a417a801f002e020400e93d5004217f40e0861a81030bd400f80210b520284040813705ea007c04780210caa07c4a8b954510c1028617a801f004217f430d88c510d6023c04081370142545c5db896f028d02865be927716e1020617a801f004216a417a801d073e0fa409b816b003e00842bb808f010217ac07482e9081223c409283b9098a5474a46905b25b20b0424b408185ea00741cf83e9003e023c201816b051205c404083b903ca13141ea80a701420f1c1e783d11a662b72040c2f5003e00840478403051205c400e83e90aee020491e86c50afa36b209bc2f5003a04dc9c886d527aa1d441f8801f011e100c0f3816b004215dc12a814304ce545c1ef85a510c2))))) (q (q (q (ReplayFast.packedGroup 6 0xcc5c88037168e18045da840700721954010804f175e47b445c8fe101d1013e0198b910072195403e402180422e4201cc033176a00c430a835d175e02e41688b82806f00cc01882d117062ed405c818f175d00ce019803700722d4402788fb17a9013e01b803916a200cc018804f0bd20b245e3404f87f218041ee838701be25945e685b108de2efa01cc03700664f24a0b8ba9028e2f3201bc033006e00e430083dd024e18fc2cf8b8e807300c430083dd024e0b2401c85d723d900e631f8b86806f013c01b84a9031e532a01bc04f0bd200cc0938039169600dc179404f824e013c01883fb00f2063c08493c9282e055408b80dd0a520d2c0834079968209ec5a9404f80660f741fd804f0a5254b2027c033024e00c41648b4b170e00de027863c806700dc01983f905662e6c01882c9178e17a40938021855a008201bc137006d00f62cf8b9c806f01e40198127043a00c41fc803727f21b5401e8b6907220dba03cc03300f204de09380b9043901e601882c9172a049c010825927aa2e8a019c03100662d445a18127004201e42fe83f7026e12a45a983e12b024f143028b4b0e7a14bc9bd8b48826f049c01085fd00620b245a591ed118a21ac095d3c11679049e1688030820f00c401983dd05ea0b4408b85e9020e2e945c48b6306e21ae40fe8860820f17f408385a70c3222e44628fe110d6110494f8b56822f00c40198bc3009e45fc5d14107828e2e8203ec031176a03841688b83172201f49af83c90149036e1cd820e802b063c00a40d782ee0c7206ac3e90581034e30884d8819305dc26d409f80120a4a04dc05704e101f62bb807c812707ac1f5408985ea0222010c2f50041023e06d819480f30bd4047407789a6074202ec0d70491015e0dd81588007035400180d2809f0f7448f886b29ca4f245d14039859200c2019c2d1002d00c6018803900ae06340198b3f080e013c02e807714e614c463d405da56a0ab45bb404f806200e40c68b3f0c02015c30e88b9086e26b45bb4033806600c401c8057009e017423782d304d201e4641405d809e1804018803900ae09a402e8c7d18f608b4640405d809e00c4019803900ae09a430085b10c3622e47f09305236e1d5c02e843705a601e664480b918c1017663894811905013e01980310072015c0c6804f17da11bc5f882d300b9013e2d885ff009d01765f78be903162fd2027c033006200e402b818d009e2fd202bc5e916e9013e3b982d317d100e6018818d003e2cfc5b68601007207c45be856725d62ddc48788930c3616c41018b72807300c40c68b3f0f262dec01c8a350a6a013a01cc03116f61e4c0c68b3f00722dcc297804f935a1fbc5bb4039815a026a018c0930f3200e43008033003e18543dd8031009e1c0c02b8a47024e2f1a02bc7990dca19e402e8fcf120a28e409b8fe1073a46dc3bf8f9e809f00e404980310bd61e6402b82030206013c0d3405d8c020172018c0930f3218543dd8057003e02b4018809b0e064c945cd8bc716ce01e4769409b8a961134221409380ae00e40f38033003e18540498bd50f76026c0a189ad256a040a04dcb9d00622da40a9839d05a604aa049c0570072026c04f8093148e1f1c95a89ad1799024e00f803900ae027c0648535256a26b45cb8bc30dee1b9c0498b62819300e402b809b013e03ac3008d0b1482065c294811112a6290c2ab822302d2109204fc09b00660fb402b8039003e11343a6820326be0bfc29e80cb0daa1bcc203809f179a0ab43ae85a9062a499c22d80ef0972427428c409f880e17dc300809f0a6a19fc81980ef0e0e05d4a36813d0ad5027e51c8a432aba245c41d894b1465026e01980570072007c04d846f013e0b4c0838b9b179a2e342d480c917520e74018818316cd041e2f484070a520d944a98b88813f00e42038033003e2e545e192850b5224644288e8917460e74018818316c1026e1f6816280af026c01c8601013e015c5df805d147d027e019801f00ae2e4c5af8bbf17820fb42fb86c3257205ea02bc09b0072007c30a8031020e1b0c04f8a3316ce14d43588057135a2d8a083c01f0c2a2e6c5ac852f0d6a1b0c7a38057135a00ea04fc2170d6e3b7a04dc09b013e5444083409f803e00c400f80330136027c361815c813f2e6c5ce8b59172614bc04f409b806600e400f83ed0bee4ae436185f707aa045c0ae8b672a222d7c358852f03222d8c3f78fbb1bfa2d841ab85e9033e026c5ad41918a5e1ac41f6955d09aa246c39e87dd1f79057610b817b177e1adc2d88f78822f2e6c5c986b10a5e0be438882148073057401c818d022d015e7948d7d032100e601c818d16a100e60c6801f0c2a00e4056815d0f762d0c02b8ee9042e2cf202bc22921da48fc02b415d8066063400f83ed0bee4ae45a18b3d042e057201cc18d0c2a1b0c10d87bb266a00e210dc01f031a00cc3618b4307da17dc95c817b16790856169821c807317fc5f3803917b9064611c855082f71acc0bd4183842e0e2c7b0417b842e4b947bd4163815a1d34226854b243905761358ee8822f17fc08b4153842e0e2c7b541078bfe041a095cbab0fae2e3a083cb6716d205ec5af40b58a56187c45f87dd1176223c41d80cf0dce115427192f70256086c95f80b48203101c97a858324cd037e2fe85a91ba903361c586d880f71504110403380f6) (ReplayFast.packedGroup 6 0xe601380570006000400b81e904722e242d58039171a0f2c5c1403980f228da013c003156200040138df50006010400283ac804f009c000811d03d2021c04680172abe00e4000800300820224118801680830634558403980060bcc2ff80030002005c5c183fb12f22e32013c003004e01ac5408a7b0b3e2a0a013c0030002005c01380790149009e0018001004e0084027810905de2be2013c003020e287a001c039004e04740018057037600040f485f5047201042d5803b02064b7c21a85368083009c00180411bce015c00081e9047200e420684050bfe005c30d861f0b8217ac29a8bd5179a2efc3c983ed05fe4d7ca1886fb0182245c5bd80dd07b101060018057000207a411c88b91fc218f4a188bcc80730004013811d0006015c00b81e9047202342d580570bfe00e46f3861b0c3e17ac29a8bd5176a2efc04482ff26be1a745bd4039917223147f0886b0c7a358c5da4027800600040138df51a16132c52340278006015c000801705ea07a411c8027011a038417340278002184c0018057080a005c17a85ab28620704156891902121504820870508b60c02001c001004e000c0f48ac100b218f429a8239123a261c55e40038002000c0188e51004e047414291fd0831009e0018405000207a46fa8d0b004e00e411c80a08073101402f4027800600046fa8d0b0081000e00180270002005c2ff83dd0191009e55b80038006009c0008017023a039a013c11d00620a1400080172abe00e401880890caa009c67940898c2a24e201cc11d00620a1400080172abe04740188285080a09bc5d740038bfe000400b81e9000602241f280b901d200e40648239163103a60018a168173013c50b4089800617fc0008017011202e41ee8a1708721c1c1c394828173005c5128b1f007204241778b1881131014027805f826e017c5214003880a008405c8030800300045a08003011217ac027807b01ed02260008003004202245a185ff000203a41ee863f16a103a6001804f000203a403d8b530592101407b85c1169a2d1c59f83ed04ce50c41c6816f0422245a07bc00107122d32074c00100060084555400180060004074804f00f650645c440e98002000c035c0211561000603580030042022400085eb1b5e013c03d8b970bd636bc074400180420224000402580f62af2000c5eb009e008407b800115822af401282030a5e2ae2000c04f09a6008408e8001158103de0108ab280d7000c027806b01ee2f3c03dc23903d60f5c03d824281ef000c010808901c31e4c02780e1048603dc11c40e1809e0b242648bcd172e2ddc31e871107c6245c48d883b0fba19045dd80e1070101ae03580fb275901aea1d85770806079c0108089009e2acc5608ac3156a18f438885410592245c48c891b123e519c55794c720822114435817104ce0b8403582af2a2e03bc1198ab708120dac2d482ad0aca1f2c18040f783d601ea073c1270061031e5a58b450a56055a05cc0c705090296aaf8a7a810f08e409b405f80ae09bc5144041880a017a001c04100062d4202fc031055a0a12020c05f050a01040018b41006214d431e891d12ba2aaa02fc04100060aac5a040419462000e0208b8d00060a140188041043a02e416d8b89156208e41c68d8f085e35ba001c9bd0005010604380b9000635fc40b891d282a03d4933875700be4b4c3838fe51172029429b855724ce1d5c02082390d2614246a340a58c3e14840208bcc810f000c6bf8817123a100c942405f806250c414240418c1e08e477280e703da046a001ca370172017c5238d0b0e22519c0b882851486009429080030bb24d0c93f80871b09000e11c8a42800317ac6d783e5080618040f3929f0e22068401280a5122e246448e8fe128ce285429785830b0215ec7f588c9030205fc08086dd0dae1c8c42c879f01ee131c41b87410fd21fc437788730d7e000c2228691054a08dc3e7800105fa0bec02040c79a160ab202fcd0b00bd02e60a38153018e04dc05c89ad193d02e609b80b91711054e09b80f508965054933875d19f9051e09b8a43028e031c4d641479a16100c09b80a0825f0fbc1cd812f01b60ba4478823f09dd04f61858ab2826f05dc0028030824f159c1424117a04a0032083c285006103a632e8b4c81c30bfc06592b681bf1e4c2fb835680e301c40d840dd85c2531a06bc37317010326560863f156100e617a8df50aee008401c407d8b5617f430d88c510d636bc6b18b4680f34f24195404f80fa0b4c0108079009e00840bb82690eba26b42d4831524ce148422d80ef001a159428c40b98bd209a203ec021009e015c203807d004200740bb805701722c14aaf8b288173013c2038021003a05dc02b85e9087a17a4027802102ee015c1ee80b907822cca05cc3dd0bd2013c203860101720ac42df40b98bd213f203ecb1704de035a027c07d05a600840278057159e17a40bb8ad1084e0ab203ec021009e015c00e8ac9159605dcaaf8ad080f305dc02b8af9166602e4064405995762ac405c8ac0809f00840bb80572792016201cc61527921f0c1d282c70eba3e8a01bc15501ba0dda010c03105aa0082019c05d067500860108033006e2d1c3008bb50062013c32a8bb70cca2ebc0708127170618f40528025123a00e429788171c460b2a027c031024e2e0c05c82c9175d00e62d381f88043)) (q (ReplayFast.packedGroup 6 0x69e00089cc8343000413e419780023b620cac00115410646000829e831f0004a7c418d800249f2003c001000d062e0008d0283070004713417d800235aa0bdc00126fd05de0008ad282eb0004577417380022a2a0b7c00114fd05a60008afa82cf0004655416380022a920afc0011a1105760008bd282b30004548415780022a720aac0010b71054e0008ba6828f000465841438002333209ec00119bd04ee0008c86826f00045e5412d8002341a093c001182d046e0008b4e822f00045294109800233c2083c00118d504060008a8481f7000458440f780022cc2079c001157d03c60008b3881d3000453a40e7800231ca070c001191903760008bf281af000463c40cd80022b8a065c001187d03260008c46818f000462d40c180022de205cc001176502d60008bbc814b00045e240a380022e62050c0011489026e0008b6481270004532408f8002312a044c0011459021e0008aa6810700045c5407d8002326203cc00117a101de0008cdc80db0004613406b8f0e3c22031c50309d1017e6ec877680b7181c2234025822e009202cc0bf025a536202bce990275013e03a8474808b00041a8404180022e2c5d38bd30a222e6201ec54721b500e62348573001900c693a801180020042013c027008a3e4c7cc877f1fad009e39e88ad1f263f2c3c28f9a804b3ce47a1877b001900862ce806d0042142c2488fae804312747d4401f8002161a00ec00108fd005e000815e802b00046e340058002518a001c2830003000410080170bd60af40128005003e007400082cf0042005400b85eb0006294460480591821009600b8005003a17ac01c40158002001400f826d003a0b3c1f78615002a1f046c78d910a19005e002801d0006008400f8001059e185400b8b53168e28c400a835d07f609540634017800a007c00e8001059e1854001943b002e0d743e093bb1755005e002801d000650ec0128ba3002e2ea2012c005003a000c2fe801f0002103c174839b002a48ec5ea85c7179100563c98093025d001600280251736009c5c880151bea2d0a00ac005002a0d3c01280211566013c6d7807b172d009e002803d002b00140128001002a0b4c5c84015800a0004012804f05a22db42fc879300422acc1fd943310c2042c00a8fe51fc22d0c4f98e1b0e0e27c45cb4025800a00942da85a900610096002802514722e6c29a80010546187c45f88bd0ff620d43ee808b0fb6009c559806316b100960028a39173614d45c8813d004a00145c883fb14722e6c29a861f008222e41ef8fe116da4bb43ae82848063000c559400580620014027802100f6059a018c00500ae00c40b382990b6a16c41018ab880b310043b185351bc5015e0128004806316a400240258b52000a002c001000a0b4c00280210c2a0ecc002804f0042009401080012abe0b4c55b4005800a00c42ff865900b22b0c5248bab02fa040c02b92a50cbe247439e889328e6379c5e040598006159c0018121175500c601885eb0bfe0cd2018c059000a00c403c8b7d158629245ea81430c3e22fc13f8b6880b3009c018c00505da020c01883fb044a01047d640318062020c2ff800505da2edc32a8ab7135e186c45d8feb0f3e1d143a0807d0206017c9808b4680630014001955f0061010629a82408063159c5db40058082001401880a30656016402b805b254e22e430f8de70a6a2efc1018bcc80b72ea45b785350c3e22fc13f8b5a80b32ad4952891d0a3a2b02018cd0b2a09001601880050eda0154001404180b6021c000807900b20104035807729e22f3203bc001054614d430f88bf117a1fec41a87dd01161f6c031800129e22d8a035c077010e016c03c8059008202241f685f70f264ae40478b7b179a2d9c2ab82171ad201aa047c5350c3e22f43ed808b117e1f7441a87fb11723f847f285ff00020a8c0318b63167a2d544aa8557080e07d4a4f91b725a603cc07881730d0a1d64384806b043235a2020c041011e50645a8408f8a6a187c21f88bf167e09fc59e405980ee021c02d8079011217dc0008ac10a6a187c45c88bf117a1f743ed8059157a53c47f08fe5155e0fb42ff8aab080e07d496992b9155a03bc383817b009a41dc77240598a6a0fb402c8aac8113015c55d8aaf016a2b0203cc2cf0001016e03b8001142e015c03c8a4300b653c4518405b800201dc0438a1700ae0b3c51a8a4707da1d3468585f7080e016c95c8a33222e05ea03cc5ff1a16186c45c88a11fc2000444f80790e0e42f408c861302e2515422d858c810f021c16f407d8002080403e408780ee022402b809b044a2ada041cd0b044a28f203bc00100620b3c03b40799a1609a451840778062022403b80032abe000c0008baf055222e47f0939d2aba2d1a03bc1c10005009e013800080d71324866405f8bfe186c45c8fe11fca06ec03b81e7080e4ce4a4f92d3236e082407881730d0a1b1c1cb40598eba0332020c201000100e61348002804f0b3c01840178a5226b2001c03100420a12000c001000607a4013805704722e2400086130bfe009c02b803900821034001801703d216ac06b8b8d0a6a187c45f87fb00b2020c5c783e509da1b5417f83d5170a418c3408699019603bc9e181fb011e082a02cc0270b5601040018001002e2e3429a861f117e035c02b820d16d609fc5ab4041800200e46fa8003146d) (q (ReplayFast.packedGroup 6 0x3040038b3f16da007c5bb86030eba010c5b7926b155e16bc5bd8009000e2cfc94f802c801303042f782e9000e2cfc1cc801f08ca2df45bb86032ae605c41f490130c1a245c48c8feb2082162c2a985bd00b600240d883d5065208ac2b485490e7a35046f08b7509be1e6a02dc1e926ae179415c86d10185010e00f812116ed007e0038b3f0182404c30681e9003e00d62f7855700c64112016c20116d5007e0038b3f01824c045b7860d08ca2df42a48b7516f61c0c3af86e31e960804883850e8033001c59f80c1071a0dd4557926b16dd001e5bd802d16ee007c5be80c10bde001c55790870a42155c3049255003223ac1ea87ef03462dd200fc557018218240038aaf003e1ee41628b7100be2db2016c407003e0304942891f10d600b45be87b9006a2dc2016cb7b0f3203042f793651a522dcc5ba87030b5a00b200fc0c1003e182492680c0803f2ddc00f8b7107f24a1448f886b006b4f045aa401f800e2abc00f80350e062dec5ba937116f900d65bd80c10f260fb404c92cb0be64b8433887010d5e2dbc32486c90d961dac3af8e211fba1c445b5840b223e182c96e8558803f3bf40604007800e101c060941900162dda003cb730b6e001c5b88b7b018250645bb8609003e4a8c29d8b7516fa1c0c016c6e31e69007e5bd8b730b6e1ac40dd8a35012202dc3618e668033101c060800b8a86016a003c393000e2db4a0c932d16ee2dbc5bd836f16d6103c5aa86b3265e21844338fe51fc220d4a4f91b702e21d5c3978247046602545b940078c0e0e141ee83f9018225d449381c916ee21840b88fe10b1d000e00181a70106000c005809b003e006401a8193000e10b43c9802d0716036c05140358032007c0c982cf0716099407d4019803e064c01682cf01d203cc0c980192ab600b40c986c3006a02ac6ab8e331cee0afc08f8e94806b001c361840b032610b43c98035022200a411d819b03c500d60f5895b250600d200cc19305a60b3caad9137000e1b0c16982cf01d617e43c9842d032600b42058077008603940f68273099a00643be84b509ee4c8c8e7401983c600646ab40438096010c0f24077805a064c15f80bf0665007e0c9802d059e007c03b837f01d1007e0c9802d059e001c00b801f0716041c135837f028d007e76a801f042e50b40a3401fa85a039a005c0830006064c01682cf0376002c04d817d0112005c76a810701ce4a2c00f40e9802e063c76a40898376026c0be80171daa085c0a3932d003f080400f400b8106000c0058007005a0b3c04d80a304d60302005c193059e0992001c08305a6024c005800301d20e5404440e980160b4c0c9802d012603fc1f6879301b60e2c08040038106002c16982cf01d2024c0b18193005a021c001842d022e120418483950202036c0444117812603fe1bf81728007064c20592c70005002e00580ff085a000a07fc2d3059e03a4049800b0202058c0ed8157032600b416982cf01d2024c0058101042e3d94205843101d2024c10b81630f464b948af86690d861af4a3986951ed200ea005c2d30126055c0b18193005a0fa4005808901fe23c4196873d022e1accab487a3032a07f48a58f4a822f064ca4a40ff85a6002c0b5808880170b3c016819302ae0fa408b800b01fd045e1e987930f2e3734a42832881ff064c01683e9065a1cf416988f102e6024c0b186b3250e0804303811680170fa4169809302ae002c1678193005a102c07f938b06520c341708173032a1004100811702f2431c8db40ff8126002c07f82750ea25214782415785a60b3c0748163005a1b540ab86e503f6021a06dc0db11e107f60b98195250e3e6c303876d277a045a0fdc3ed0f56024c0b1939102024b9417f86c283270b4c0c9402d85a600b40c9c42f000e0282016c2cf03f64b04923802d000e10b40c993e321c6062a0c9c2cf03f64b047b79239013638fc782825d1e7d00b616781fb248e4b04169802d0325076e1848086805b03a40b181570dca021c1f6802c832707ec169810101260b3c9238f6f247e48e4960800904a244b415b81931f3e3ae41818fda8327360421681930032076c04441fb85a60412086c1e90572509408641f98b5e129a0e2c63728c9055e53c92cb02ae03a4373816283630f4c0048326832710bc0c9408f82d212840ba40218d86008404741939e0a38fc0e28eb082c3027c0794127817204141c380a2820b005c050409f872602e204bc2dd00c21f1202ec7c11c8636ac774403782ba029403c938306b500160028011024a0b54019c0610f8a07d2002c06105aa00443e2839b05a207e402e812703ae07549618161006e094c04d8097020a00cc61a81eb03261f140028415013d0016a1780051efe3e3c1268e6e812f018416a87c500220fbc02e8141052a07d404b81fd0cda19ac25d832f00fe30d20b0c0610f8a15140fa4127802201740b08127027e536a0b0c10502660582093c01100ba049c484824e824f00441cd803700c20b543e281f900ba049c0fd81fd0cda06c425d41fd8d7a4274a3641fb824e13040d8c46b02c305840ee41278d8606447e28fcd1d9e39ac24d81b1024d07e603082d50f8a11bc0fac6c303223d1a0f8c29727f1079e03087c1012e026a0aac49310da40ec0aa41d18f260fc49ab86cd2721000600093948363000419f40618002018201fc001007d) (ReplayFast.packedGroup 6 0x2d40168b492ae605c40108bbb005e2ae49358933174100be00f8bad016a00b45a4957302e2008402f8bba805b00845dd802d28762e82016c0211776007c5d687992aba50643ae891d1572205c1ce949f001a05c40f181df06d205ac5c9802f0e863ce42c08f20804300840168a3f16922efc00f8bad282a2e143cc80b51a522ee437182cf01d61c0c04f8e80805b02d430492a3177200845a4802d120a419c0008b72805b02d4304927924a9008600f8bad016a404c0f486090069007e05a802d0c12007c1ea8063169207a40608ba10ba20dec2dd82c30e7a1d0c03e85ef0aae01940588ff101522e4c010806709a205940d480288043034c0608ba100c62d241fd802d003e28fc3cc9017016a104c97d8ab927e221847f087b109d642f408c870717720084468800681a703043af8ba08183018c5a4802d018253c45c240c1805a018c5a4901b03d20f541fd80b520d221847f080d30eae1ec438380c10bde1642069c0b500c62d2401681ab0a29018e00f8a3f12c625dc05a94070786034a016c3671775007e00f8bbb01b62ae43cc90170059007e00f8ba1016a4c045a4860901b62ae43cc90170726018c98640db816a007c5d0926b1692036c5df401f977e1e6480b80b5003e2d24a1d8ffd1776381c30492a31771036e1fc8799082e0eec2a68bb881a70c445dc40d1a4a20112045d58308b101163b6800d0eba49ea00bc0450142005c08d81530146022c0f99267017203d400140cf8aae1fbc4d99164818b0f841f380d6817f028c1ee80b881171d7c0a9404580820112043c39f002101ae3cc81a680630e6c01840538f7602ba028c63b12f900be15a915a803b00740178c3318a900be37286e3185900765e38c310dda317200cc109003204b4017806d07f20072017c15f001200ba00ece1b1fca048a00cc04100da04241c7815f00a2007404382d10032042407083df02be0e3c017800900da4c344308fe11c0604b430785410992014c08594530a35014e0af810900a30dbc0b3402f803a021a010c0210b26406c308826d005e0b32025c0a909b900860208257011602fc06094570a32150ca2586110a3e1044206841300fa00fc892806724e21ef4035805321364c5405480c50f46189c028804b0042355c73b8f63185503161d481b680a749c43de803f262a02a424b875100a60e940db40c1811607dc18740bf817e0104308851f09a213c205fc08b03ee06d42ae9536815325a40298ff0813f027c51f408b8116548c02080938a860f52045c041208a01047b881e90a0601962f7919080834c04032833701164e0c3cc809305460102045c1e901160574a0780a4813f033c003408b813e4c040548119017e005404540bf80fa134c01f8611081a054c9fd808307fa01e4654875f218a3f02054c08b0c224eac00a409f8126028a045c0930022022a049c105001201e2045c201260205bc0b980930b36291a03ec08b00f9025e5c28343177d022e30880d321b501f697e810f022a0614980807d033247f4102407d80fa066497e821f03b901f697e8085238e505c9de810f047647f417a8127002e06840cb815902de4f0435b8867106a09841198235035e05ca004cdf501720004008806527920024062815280130bd400440658402020a01bc5cb231900861de93cc800b3b1c0de8eae8003008409f8631004204cc09c813f010a001416882d504f204740308097000207bc9e48e0d03064dbc3e08171006e3a1c77c8f311d461084032817b017a218c43280f907c23fac04587f527ee07343f580d0806f4dbc03e80c928d2050a000c2d10136020c16a80b9012e027c000807b026d0006168800100c200da04fd32f10c23f949d6811a812f00140794021800a008402ec03f1a5203ca010d275004200c405482d105aa018404b831b0d86017404d40978d86027c04b81911f39008605581b7006202a416882d50042151c04b81f4804302a4060800505aa02fc36191751c620084061c60b00b503060f8949a817f0fbc054800505aa02fc2b186c322ea0cc40f340bf865e0ba41d440a98a8a02a431880108157070c05581bd038e3b12055ce3b037e38b2054c3ef0a8a001416882d505ca01843e28161015605040548e431e7a3c3405f8eb5038e03ca05fc31b1256026a055c00505aa058403087c5051a0a5478680610f8a0ea404d892b1b1e1dc43ba40a9a3ca555426040998ae20d6483884c2800b02642f7800481330cc400240958b9a1752044c3df27d501de1fd92f080bf0e3402f406390c2155c92a401f816a007c03183f727920d0c5d040639bea2eb202dc62f095618a200fd2d7249e4f2412d401980c21c0c3e0818b1e99001e00480c1000e2cfc306805b16e214ec5be83e52ae605c400f8aaf00321d0c02f8b7726022dbc200875f1f8234ec3d994e9109d017e301875d0b5e02a202dc009003e2abc1c283dd000e2cfc81f93eb10c22ddc980820116de06245b5404388020d0a00fc007167e007c8fe8b71277a2dac060926b16de10041a18b7a803f2ddc0048007167e03049358b6f05c60064a5581712ae60782004c007167e0804004801f16f900265b5800916e20fec5b680c1000e2cfc306879307e22dec1a18b6f08224d5c0e880c31fe5007e004801f0f321ef2016c39327d5007e060801f0c5a28d200fc11d0012001c9c28b3e8013)))) (q (q (ReplayFast.packedGroup 6 0x1acc42182eb01d101deab98aaa80d3009401f806901ee132456080770f2617e4301807b03d21034100861302d23fcca2f901f0e2203bc08780290642023a03dc0f70c0605c40bb8407278e557203bc06900db069c05040699a5200fa029c0f91c6900f60548e3c804b49d400040198a86119c25c400981d20022008c40f0049002604f872c80030044030800100f2002401e800300d200640b5803100c21f140fa8053089a152c04c401980f2026c3e2801903ea014c18f806d1e9a071445b933480db031403c86e501ae04ec0ba939901b901a6030803d00061f1403481611e1901a6008803d00060494030809b0f8a1b0c0c88f9d072202e201ec01100c20a8c03b83e9007a01a43dd923480d30a8c03b8011007a0e7c0b583b90d860184689809b0f760e7c346809d008e0c12029c18b292500f6151805300ee01e4004806900ee014c01e4069831a06cc034817d029901a60d9818d019605b40664067897e0242029c07700220184029403d800601e4004840500c2000401e806707ce001a033c0790e220024030807b0136062c9c18a150f424af406e403d818e04f403680bb01e100de2178076806300c4692802b806200ac0ec839f006e153c304839d007a374c3c390df1fe100f62ab8037806200ac01b842f0edd00de01586c30062075cab9839d09c2040c73a80e5006e1d747e5403781ca021c04f80a901c63102019c09f148d00ae01881d703b200f401591d50066020c9db402b807a00dc015803103ae07641b681bb010a0f540438d7d1d5e3ccc763806901ca2f840338c0c80d317bc1ab904480cf05149e0886710ca20d43ed807704c609841518069030e01a40a2880710162004416815b0f160cf411e403d8062030c01e405983da07ac11d403d806200f401b89dc807b00c425980cf251900de01881d703b21b0c05684af096a12dc01b8d17011a00e48a5857080570324045802b007a012401881d703b2182c69490e708b217bc05390db0c760cc403389c50072460ca25403d809200c403a9275016500ae04580c9006200f4048802b00ea467c6d1860b1a52025402c851a807b0324361402b8116032401881d70c1600f40488369001a023407a80ab0a1200ac2c180f91d7d00ae03a80b300560da400688fd1d8a3a7477880bf1cfa05fc0c080bd040e199c098409181f63c7c79980c11e29022e06486c300620764694808b01fa076401880c91a52022c36183d501ce3ccc78a809101fe3ca2073c1d900620324694808b0d860f5407f80ab8156039c07c8f2681573c4c0558f1081ff06ec0ec857701fe00c40eb862506ad03fe6a88d731afa05546bc40fd9e7a3c6407c8f468117012404540fb81f6034c07c8f0e81f73c740688f12818712b406140f59e66160c76340cf8be64d92064cd250061029e2f783cc810f02a404f8be4810707640eb80310c1a07fc1de83c7008e020c19792d10ea21ef2041c03124d60e8a019c60d03fe0f1c8ea80a7026a03f401b8150806300cc1ce8031015a005600a80a08063026c019839b073a00c40508087260202a41b68085019202e49e0886110ce1fec41a826304c208cc051811b014a085c0768007025203d4041840f04da5312064c0330736021c0ec80ce817f23f473881a4810f00cc1ce8031011a0e6c0728087019202a43ae8f33001a01447844087817e0db49f54031806200ce00b80a1010e005c05080ad0065005e08e8016800b125400240f989260012076c527000903ae2db800481d314cc00240e7891e0012072c5ad00090386245800481b7122400240d3890e0012068c47d0009030623d8004816b127c00240ab89320012054c6b70009027e3588004812f0f140d84091891a001200cc0f10032031a03bc2d700020b72033c03b011a4b7c081403980723462032c0910009018e0f281b7007d017e0a5814f0037077400d404d8a4a0012022c061020900d63098793081a07a42fc84c90bca154c69b402d87f600b2017c497000900b6301875d0b5e4b12012c113025d00862ab9168803f5054001401b815600fa002c0b500362f042f98793003e2d2401087b9175a2efc303800517260f74aaf82a7070e07cc14381c900ee520c5dd886117422e140b887570e0e182484392550b42177c361802d0a12009481787a522ed001600f8b49016a006c5e080210c0e1ee45d6800517420dec3af900325590016002839b005b02d400d8bc100422efc3dc8bad16be1b0c1c8955a800b007c5a480b500362f040108607177e1ee45d6879315720e4c996941906de2e845dd8b85005a21844338fe51fc220d49b0949f25a64ab407781710e0e1d5c817804d16be1b0c11986b304c23c0c6be800507560c5c8f9402d816a006c5e080210f722eb49e08b5e8043007c5a480b500362f040108bad005a4b8455c802f28322eea017d251016900b606880b48043008405a8b932abe49445dd4021803603b45e0401f816a006c5e08465175a007c9358ba106f60fd43068097277a104c5dd81ff083605c41d794aa803f02d400d8bc108ca2eb455c83fb224e2eec9808ba10402025a00dc0b5004200d40dd802d1692007c5d6802f17260fa4ab99013081a0f540228b8500362efa022c10d05724d5c40f401b806a00845dd8045080a006c5af4045872a2d7a01ac02d169202d40108ab924d60112017c01f175a) (ReplayFast.packedGroup 6 0xa43de80a080530094026803f148e027c07586c30f7a3f3200cc0250aae0134008803f0726105c5238793001e00a404f80eb00821b0c01d8fbb1bfa0e9406f83530061004601280111ca228ec5238043039d00460128417148e01345208a310c0e0044003806b0dce172451d8a3300321acc04680331085004601284171462181c01a8a47009a29041dd8a490f26004451c81c107ba0e1c0f9808d290628ec019c7070072007a008c025146201140088032808b00940458a47009a29045188a370e224b5448b8feb1c0e292403080710132148404f82f88067009451d837b0066400c8db4041813e03ac3618f90806300c4a1e403b810e01da01cc08101b100de0439314806b101c01283fb14a1000604c8000801b00940064033804a46aa018c0870a0a0272005c407001500ae3618f46804f006c01d4021810e0d5a00ec743206e49240fc401b817602b404086c3009a006c01080250a1201bc85180908037007401080250036015c081802701220da403a8d1d11fa013c21584d7004200c4012801b01664b8c0ef8253081246b41b182cd077e0a8416c40278042006c02484590c6e0144027944b014e074c01c401d804200c4283801d0d8602440248026803b00843be801d085a02e200ec02b0e061a6c0109111003600c4019840b05761db40288769245a0bc400e8d808067006c2b2402b80360b3c2b2401d84960072013c4590cee009a010c00f0116029400d8021005623f4043807100e6142421784d703ca078c0a4859900fe54d40dc86430c6e192c3aa80268057021c026802100ce022c00d8073085e079422b856900a2009a010c0bb01021b0a00dc035003610bc04b401b83c6067400b808f010e155c03d8212802f173c02080928027014c71e8f3301b63c7a007c08701310016045805a8007009405b4001817600040018703010a0b7a001c6c30056000c0338509053a1b0c022801700b2001408f80328007004c001802b2482018c36183d5085e298c147829b001e011c687400fa1ce003c920801b00c600dc02f83a3058a008201bc3470699004e001802b0402004c920803700c5004e03e8069200e1b0c03385090eda46fc26b87bd0f4615c40ea8026800700ac01f80830006026c00080650065000e0418003005601b41ea924121ce004c007801b03d2014c28485051205026e3618044810700fc01586c30105000e01f802b0d86000c041ce3d1e66071c00292411d5d000e01f802b0d8601a40298001006614040328d0f008a000c92090e70abe026c360801a805700041af806d07aa02d44c1802b0bbe02f40418291085502f61af86c3012100ae05a8983016e00ac1a0806d262902d605b802b06be1b0c0ef92e300ea0242002cf33000a3c52029c053016a038478e40b1811e021c05840bb810e024a05cc08b010e01ca057c08f0cc2165403dc1ed232d016674b8e9d01f23a7a01ac07b011e016404380950aae1fcc98a80af006a02ca03dc08f00b202543f990a28043023c043802080bf094c0dc805f014d01660008058800701ec00140a7814e000a057cb23000502b627080028097012c00140ab88ca000a005c00b0005016e02d8002815310a400140438086000a052c53b0005028e25e800281430de4001409d98d2000a04dcff1000502669b28002812f49440014095a08a000a049d0870005023e30480028117182c00140878bde000a042c7b9000502062a1800280f314fc00140738c56000a038c629000501b6312800280d3188c00140618be6000a02cd0db000500663ae8018809b34a400140418126000a014c08500522902017c09f005d00d60e98d6c805301340428a46803f007c0cf80810aae520467a90450bde13ec28083d50b2e07b40148185262a40aa00fc035008200c43078061003e049ca4087f31ade1d9c0d6401f80c2028403e801e808301640cf83d50aae13ec30781dd030a07b42688561008101660cf8557290213ec3b381e3073a1efc0d681dd03da0612023cd7d016a35e2017c38d00f1006630183fb1fbe4ab2006c76d2aca003200ac3e901420e64174802f002a0f6c045401581aa02840178019014202bc3dc82e907d20f5436180470e0629e40348d81002a417c8f240478d860b3c04891e5002900be174839907d200bc045806c805f00bc1cc80af00c60e641f488f1012e0ba4023948d05161c549ab81eb00b201c47708dac80db03540438090805f0ba41cc83e900da022c01740698e0629e4034402f810e1b0c01792e30aea01cc6d6408ba0c215e2043c8fd002901b605085ef26ca0282034c08700d201b40698fa4810f3ec47e380d11f6d021607480ed178d020e282953480f71894274407981d61d0c0e54077a7221d44921406d80d23eca000c547000101ae1ef800680a738ec0698e36808b38f40298e3a80833c6479e80051c85005e73e8e7901f239fa00acdad0b32192a001c001002a010400b803500060184050801f80f2007c08d40418002028201ac00100d9000e0018041026e180c72880f31bea028403c8711253e246448d90410fb61f74035815d008a0fb405181f90b5e1d7439e80350bee02943d6852d29a101ae6fa806b014101a607c80c11f7100ee012803b00d24ecc0508177003e2b0201dc03f1dfa009401d8069158200fc3ae807718da499c47580ef22421c1c50b8aad204e)) (q (ReplayFast.packedGroup 4 0x3ac00a8e3b0376003c001400996a2001600e8005001e03ac0104005803a008c005801b0012001404f802b00da1ef43618d7d0036002400b855701be00c428280af006e004a005c03f001601e4361801880470074007802700220394010c09f0d863cca00ec01d1582006c0108011176a557448f886b27822d9a010c0211752002c00f402180362ed41fc837b0c0e1d7c80187b2803b06ec010800b002a0072010d419179900765b380030d8600f2003c3f3000d006604f80191e51002604080a280030024000401981d2000200ac06500010046012808c801b2d440118b528003003c000800d01560062006c0250042290c000804d002200540064011804a0134000801b007e290400885ed003a28e2010c02507aa0134000801b007e291c075809f010e025436180b11bfa00842828012800300940008a3c8033009400c80ad14910066012804d003600fc5208a470bda28c420394190c0e290c00c8a39206e24147f080a9005d00660128a47009a1e6400d803f14625064521932d147629042f686e307d20e6417485391fd61e6c191873d0652089c005804a8023009452440018116021c03980250032290c0268011007e105c3de8029000e00041f993e30e7a0e4c0164029809a004401f83930111000602680870001006620b80190022) (q (ReplayFast.packedGroup 2 0x154008400580063944000c0050016000405d800301021d7c3ae8011003e2d12001c00300b90006000800b000a2d1a000c00500062aac002812b00160014004886110ce21947f087dd0fb64ac400880bb0102007c04f8b4506f61e2c39e807900022d2c36a86e7001a001c9f1400b8006006c02e4003801e) (ReplayFast.packedGroup 0 0x14000807d0005001600580050eda)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31851 : (runProg 6 (evenMask 217) (s31851,get4 s31851 0) p31851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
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
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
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
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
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
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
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
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s31851 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z774 u80 80),Z4518,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5231 u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2386 45),(R Z6638 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3647,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1116 u24 24),(R Z4822 u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1823,(R Z5469 u120 120),Z1823,Z1823⟩,⟨(R u49 Z2578 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3866,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1322,Z4979,Z1322,Z1322⟩,⟨(R u103 Z2004 103),(R Z5807 u120 120),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2783 u120 120),(R (R (R Z7437 u16 16) u80 80) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z530,(R (R Z4155 u14 14) u78 78),Z530,Z530⟩,⟨(R u60 Z1423 60),(R (R Z5103 u14 14) u78 78),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2198,(R (R Z6330 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u60 Z3066 60),Z7582,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z907,Z4738,Z907,Z907⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5299 u120 120),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6710 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z172,Z3716,Z172,Z172⟩,⟨Z1146,Z4874,Z1146,Z1146⟩,⟨Z1840,Z5554,Z1840,Z1840⟩,⟨(R u113 Z2615 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z357,(R (R Z3978 u14 14) u78 78),Z357,Z357⟩,⟨Z1351,Z5012,Z1351,Z1351⟩,⟨Z2030,Z6000,Z2030,Z2030⟩,⟨Z2846,(R (R Z7458 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z550,(R Z4192 u84 84),Z550,Z550⟩,⟨(R Z1460 u84 84),(R (R Z5128 u14 14) u78 78),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R Z2239 u108 108),Z6388,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7730,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z61,Z3536,Z61,Z61⟩,⟨(R Z983 u84 84),(R (R Z4759 u14 14) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5359 u84 84) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1181 88),(R (R (R Z4917 u14 14) u78 78) u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z1869 u108 108),Z5638,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7298 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4076,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1382,(R (R Z5059 u14 14) u78 78),Z1382,Z1382⟩,⟨(R u103 Z2060 103),(R Z6076 u108 108),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2953,(R (R Z7475 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z573,(R Z4274 u84 84),Z573,Z573⟩,⟨(R u93 Z1486 93),(R (R Z5155 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2301 45),Z6500,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3314 u120 120) u127 127),Z7803,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1014 u24 24),(R Z4790 u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1788 u39 39),Z5425,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2529 49),Z6842,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z289,Z3816,Z289,Z289⟩,⟨Z1254,(R Z4943 u84 84),Z1254,Z1254⟩,⟨Z1945,Z5711,Z1945,Z1945⟩,⟨Z2747,(R (R Z7406 u16 16) u80 80),Z2747,Z2747⟩⟩,⟨⟨Z488,(R (R Z4135 u14 14) u78 78),Z488,Z488⟩,⟨Z1407,(R (R (R Z5079 u14 14) u78 78) u84 84),Z1407,Z1407⟩,⟨(R u106 Z2171 106),Z6238,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u60 Z3009 60),(R Z7515 u108 108),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z615 u108 108),Z4364,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1504 29),(R Z5202 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2325 109),(R Z6544 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3427,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4584,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1580 93),Z5247,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2409 109),(R (R Z6652 u64 64) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z147,Z3665,Z147,Z147⟩,⟨(R Z1121 u24 24),Z4838,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1827,(R Z5495 u120 120),Z1827,Z1827⟩,⟨(R u49 Z2588 49),Z7011,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3875,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1329,Z4986,Z1329,Z1329⟩,⟨(R u103 Z2010 103),(R Z5864 u120 120),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u63 Z2789 63),(R (R Z7441 u16 16) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z535,(R (R Z4167 u14 14) u78 78),Z535,Z535⟩,⟨Z1427,(R (R Z5109 u14 14) u78 78),Z1427,Z1427⟩,⟨Z2211,(R (R Z6341 u16 16) u80 80),Z2211,Z2211⟩,⟨(R (R u60 Z3073 60) u64 64),Z7618,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z930 u84 84),Z4742,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u88 Z1643 88),(R Z5308 u120 120),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6733 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z180,Z3726,Z180,Z180⟩,⟨Z1166,(R Z4899 u120 120),Z1166,Z1166⟩,⟨Z1848,(R Z5577 u120 120),Z1848,Z1848⟩,⟨(R u60 Z2633 60),(R (R Z7191 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z3988 u84 84),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1355,Z5023,Z1355,Z1355⟩,⟨Z2044,Z6008,Z2044,Z2044⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7462 u16 16) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z556,Z4215,Z556,Z556⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R (R Z5134 u14 14) u78 78) u120 120),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u60 Z2248 60),Z6408,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3207,(R Z7741 u108 108),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3564,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z988,(R (R Z4766 u14 14) u78 78),Z988,Z988⟩,⟨Z1735,(R Z5376 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2515 113),Z6800,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z244,Z3767,Z244,Z244⟩,⟨Z1186,Z4924,Z1186,Z1186⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5653,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2708 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4100,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,(R (R Z5063 u14 14) u78 78),Z1390,Z1390⟩,⟨Z2067,(R (R Z6112 u16 16) u80 80),Z2067,Z2067⟩,⟨Z2979,(R (R Z7479 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z581,(R Z4296 u84 84),Z581,Z581⟩,⟨(R u93 Z1490 93),(R (R Z5163 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),Z6510,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3318,(R Z7820 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3618,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1050 29),(R Z4797 u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z1797 103),Z5434,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2549 113),Z6869,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z296,Z3823,Z296,Z296⟩,⟨(R u93 Z1281 93),Z4955,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1951,(R Z5721 u120 120),Z1951,Z1951⟩,⟨Z2751,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2751,Z2751⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4140 u14 14) u78 78),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1411,(R (R (R Z5086 u14 14) u78 78) u84 84),Z1411,Z1411⟩,⟨(R u106 Z2182 106),(R (R Z6294 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7520,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4408 u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z5208,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),(R Z6574 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4616,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5264 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),Z6666,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z159,Z3675,Z159,Z159⟩,⟨Z1131,Z4854,Z1131,Z1131⟩,⟨Z1831,Z5521,Z1831,Z1831⟩,⟨Z2600,(R (R Z7068 u16 16) u80 80),Z2600,Z2600⟩⟩,⟨⟨(R u103 Z342 103),Z3879,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1342,Z4996,Z1342,Z1342⟩,⟨(R u103 Z2021 103),(R (R Z5972 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u63 Z2796 63),(R (R Z7445 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z541,(R (R Z4172 u14 14) u78 78),Z541,Z541⟩,⟨(R u60 Z1431 60),(R (R Z5116 u14 14) u78 78),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2229,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2229,Z2229⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7712 u108 108),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3508,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z934,(R (R Z4751 u14 14) u78 78),Z934,Z934⟩,⟨(R Z1655 u80 80),(R (R Z5323 u84 84) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6780 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z189,Z3737,Z189,Z189⟩,⟨(R Z1171 u24 24),(R (R Z4907 u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1856,Z5593,Z1856,Z1856⟩,⟨(R u60 Z2645 60),(R (R Z7197 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z383,(R Z4036 u120 120),Z383,Z383⟩,⟨Z1359,Z5042,Z1359,Z1359⟩,⟨Z2048,Z6018,Z2048,Z2048⟩,⟨(R u49 Z2902 49),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z560,Z4236,Z560,Z560⟩,⟨(R u29 Z1470 29),(R (R Z5142 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2259 60),Z6428,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7749 u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z997,Z4773,Z997,Z997⟩,⟨(R u106 Z1752 106),(R Z5385 u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2519 113),Z6812,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z270,Z3774,Z270,Z270⟩,⟨(R u88 Z1230 88),Z4931,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5666,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2726 113),(R Z7391 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z455,(R (R Z4123 u14 14) u78 78),Z455,Z455⟩,⟨Z1395,(R (R (R Z5069 u14 14) u78 78) u120 120),Z1395,Z1395⟩,⟨(R Z2082 u120 120),(R (R Z6174 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u106 Z2991 106),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z591 u16 16),Z4322,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1494 93),(R (R (R Z5183 u14 14) u78 78) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),Z6520,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3325,(R Z7830 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),Z4803,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1809 103),Z5445,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2553 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z302,Z3830,Z302,Z302⟩,⟨(R u93 Z1293 93),Z4964,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1966,Z5745,Z1966,Z1966⟩,⟨Z2757,(R (R (R Z7416 u16 16) u80 80) u108 108),Z2757,Z2757⟩⟩,⟨⟨Z512,(R (R Z4146 u14 14) u78 78),Z512,Z512⟩,⟨Z1415,(R (R Z5091 u14 14) u78 78),Z1415,Z1415⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z6308 u16 16) u80 80),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7532 u108 108),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z746 u16 16),Z4434,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1533 93),Z5216,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2357 109),(R Z6602 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z900,Z4734,Z900,Z900⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5273 u120 120),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2456 u64 64),(R Z6688 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z164,Z3690,Z164,Z164⟩,⟨(R u88 Z1135 88),(R Z4864 u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1835,Z5537,Z1835,Z1835⟩,⟨(R u113 Z2605 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3883,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1346,Z5006,Z1346,Z1346⟩,⟨(R u103 Z2026 103),Z5986,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2832 103),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z545,(R (R Z4182 u14 14) u78 78),Z545,Z545⟩,⟨Z1440,(R (R Z5122 u14 14) u78 78),Z1440,Z1440⟩,⟨Z2235,Z6360,Z2235,Z2235⟩,⟨Z3158,Z7720,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3527,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z959,(R (R Z4755 u14 14) u78 78),Z959,Z959⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5341 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3758,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u88 Z1177 88),(R (R Z4911 u14 14) u78 78),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1865 u108 108),Z5612,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2651,(R Z7286 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u88 Z391 88),Z4056,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1370,Z5049,Z1370,Z1370⟩,⟨(R Z2053 u39 39),(R Z6028 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u113 Z2934 113),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z564,(R Z4258 u84 84),Z564,Z564⟩,⟨(R u29 Z1477 29),(R (R Z5148 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2264 u42 42),Z6444,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3306,Z7782,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z88,Z3593,Z88,Z88⟩,⟨Z1004,(R Z4785 u84 84),Z1004,Z1004⟩,⟨Z1761,(R (R Z5408 u84 84) u120 120),Z1761,Z1761⟩,⟨(R u49 Z2525 49),Z6834,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z277,Z3799,Z277,Z277⟩,⟨(R (R u88 (R Z1250 u84 84) 88) u120 120),(R Z4938 u84 84),(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R u88 (R Z1250 u84 84) 88) u120 120)⟩,⟨Z1936,Z5693,Z1936,Z1936⟩,⟨Z2737,(R (R Z7402 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨(R (R Z482 u14 14) u42 42),(R (R (R Z4128 u14 14) u78 78) u84 84),(R (R Z482 u14 14) u42 42),(R (R Z482 u14 14) u42 42)⟩,⟨Z1402,(R (R (R Z5075 u14 14) u78 78) u84 84),Z1402,Z1402⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6212,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7490,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z605,Z4336,Z605,Z605⟩,⟨(R u93 Z1499 93),(R Z5194 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2321 109),(R Z6532 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3331,(R Z7842 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,Z4811,Z1095,Z1095⟩,⟨Z1819,Z5459,Z1819,Z1819⟩,⟨(R u113 Z2557 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3859,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1315,Z4973,Z1315,Z1315⟩,⟨Z1972,(R Z5775 u120 120),Z1972,Z1972⟩,⟨Z2778,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z518,(R (R Z4150 u14 14) u78 78),Z518,Z518⟩,⟨Z1419,(R (R Z5097 u14 14) u78 78),Z1419,Z1419⟩,⟨Z2191,(R (R (R Z6322 u16 16) u80 80) u108 108),Z2191,Z2191⟩,⟨(R u60 Z3056 60),(R Z7546 u108 108),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z768,Z4496,Z768,Z768⟩,⟨(R u29 Z1556 29),Z5223,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2363 109),Z6620,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z776,Z4556,Z776,Z776⟩,⟨(R u29 Z1567 29),Z5233,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6640 u108 108),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z139,Z3649,Z139,Z139⟩,⟨(R Z1117 u24 24),Z4824,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1824,Z5475,Z1824,Z1824⟩,⟨(R u49 Z2579 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z331,Z3868,Z331,Z331⟩,⟨Z1323,Z4980,Z1323,Z1323⟩,⟨(R u103 Z2007 103),Z5809,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2784 u120 120),(R (R Z7438 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z531,(R (R Z4156 u14 14) u78 78),Z531,Z531⟩,⟨Z1424,(R (R Z5104 u14 14) u78 78),Z1424,Z1424⟩,⟨Z2199,(R (R Z6332 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u60 Z3067 60),Z7583,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z908,Z4739,Z908,Z908⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5301,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2469,(R Z6712 u64 64),Z2469,Z2469⟩⟩,⟨⟨Z174,Z3719,Z174,Z174⟩,⟨Z1148,Z4889,Z1148,Z1148⟩,⟨Z1844,(R Z5555 u120 120),Z1844,Z1844⟩,⟨(R u113 Z2616 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z360,(R (R Z3979 u14 14) u78 78),Z360,Z360⟩,⟨Z1352,Z5015,Z1352,Z1352⟩,⟨Z2041,(R Z6002 u108 108),Z2041,Z2041⟩,⟨Z2852,(R (R Z7459 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z551,Z4194,Z551,Z551⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5129 u14 14) u78 78),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R Z2240 u108 108),(R Z6398 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3195,(R Z7732 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3538,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z984 u84 84),(R (R Z4762 u14 14) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1712,(R Z5361 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2512 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1182 88),(R (R Z4919 u14 14) u78 78),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R Z1870 u108 108),(R Z5643 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z7299 u16 16) u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z406,Z4078,Z406,Z406⟩,⟨Z1383,(R (R Z5060 u14 14) u78 78),Z1383,Z1383⟩,⟨(R u103 Z2061 103),Z6078,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u60 Z2959 60),(R (R Z7476 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z574,(R Z4276 u84 84),Z574,Z574⟩,⟨(R u93 Z1487 93),(R (R Z5159 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2303 45),Z6504,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7806,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1015 u24 24),(R Z4793 u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1789,Z5426,Z1789,Z1789⟩,⟨(R u49 Z2530 49),(R Z6856 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z292,Z3818,Z292,Z292⟩,⟨(R u29 Z1255 29),(R Z4947 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1947,Z5712,Z1947,Z1947⟩,⟨Z2748,(R (R Z7407 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4136 u14 14) u78 78),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1408,(R (R (R Z5082 u14 14) u78 78) u84 84),Z1408,Z1408⟩,⟨(R u106 Z2179 106),Z6260,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3018 63),Z7516,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4374,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),(R Z5203 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),Z6546,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3428,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4606 u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1581 93),Z5253,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6658,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z148,Z3670,Z148,Z148⟩,⟨(R u88 Z1122 88),Z4844,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1828,(R Z5499 u120 120),Z1828,Z1828⟩,⟨(R u49 Z2589 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3876,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1330,(R Z4987 u120 120),Z1330,Z1330⟩,⟨(R u103 Z2013 103),Z5962,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2791,(R (R Z7442 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨Z536,(R (R Z4168 u14 14) u78 78),Z536,Z536⟩,⟨(R u60 Z1428 60),(R (R Z5110 u14 14) u78 78),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2212,(R (R Z6342 u16 16) u80 80),Z2212,Z2212⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7622 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3503,Z35,Z35⟩,⟨(R Z931 u84 84),Z4745,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1645,(R Z5317 u84 84),Z1645,Z1645⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6749 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z182,Z3729,Z182,Z182⟩,⟨Z1167,(R (R Z4904 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1850,Z5579,Z1850,Z1850⟩,⟨(R u60 Z2637 60),(R (R Z7194 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3996,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1356,Z5024,Z1356,Z1356⟩,⟨Z2045,Z6012,Z2045,Z2045⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7463 u16 16) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z557,Z4216,Z557,Z557⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5136 u14 14) u78 78),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2249,Z6416,Z2249,Z2249⟩,⟨Z3208,Z7742,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z991,(R Z4768 u84 84),Z991,Z991⟩,⟨(R Z1736 u42 42),(R Z5377 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2516 113),Z6801,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3769,Z247,Z247⟩,⟨Z1193,Z4926,Z1193,Z1193⟩,⟨(R u109 Z1905 109),Z5657,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4104,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1391,(R (R Z5064 u14 14) u78 78),Z1391,Z1391⟩,⟨Z2069,Z6114,Z2069,Z2069⟩,⟨(R u106 Z2982 106),(R (R Z7481 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z585,(R (R Z4298 u84 84) u120 120),Z585,Z585⟩,⟨(R u93 Z1491 93),(R (R Z5178 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),Z6512,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3319,(R Z7821 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1065,Z4799,Z1065,Z1065⟩,⟨(R u103 Z1798 103),Z5438,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2550 113),(R Z6873 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3826,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1286 93),Z4957,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1957,Z5738,Z1957,Z1957⟩,⟨Z2752,(R (R Z7412 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4142 u14 14) u78 78),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1412,(R (R Z5088 u14 14) u78 78),Z1412,Z1412⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z6298 u16 16) u80 80),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7521 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4422,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z5211,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2332 45),(R Z6576 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4714 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),Z5266,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6668,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z160,Z3677,Z160,Z160⟩,⟨(R u88 Z1132 88),Z4859,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1832,Z5526,Z1832,Z1832⟩,⟨(R u113 Z2602 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z343,Z3880,Z343,Z343⟩,⟨Z1343,Z4997,Z1343,Z1343⟩,⟨(R u103 Z2022 103),Z5974,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u63 Z2802 63),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z542,(R (R (R Z4174 u14 14) u78 78) u120 120),Z542,Z542⟩,⟨(R u60 Z1432 60),(R (R Z5117 u14 14) u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2230,Z6350,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7715 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3510,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z936,(R (R (R Z4752 u14 14) u78 78) u84 84),Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5325 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3739,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1172 u24 24),(R (R Z4908 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1857,Z5603,Z1857,Z1857⟩,⟨(R u60 Z2646 60),(R (R Z7200 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4050 u14 14) u78 78),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1360,(R Z5043 u120 120),Z1360,Z1360⟩,⟨Z2049,Z6020,Z2049,Z2049⟩,⟨(R u49 Z2907 49),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z561,(R Z4240 u120 120),Z561,Z561⟩,⟨(R u29 Z1471 29),(R (R Z5143 u14 14) u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2260,Z6432,Z2260,Z2260⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7754,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z998,Z4779,Z998,Z998⟩,⟨(R u106 Z1753 106),(R (R Z5386 u84 84) u120 120),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2521 113),Z6813,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3787,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u88 Z1235 88),Z4932,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1924,Z5667,Z1924,Z1924⟩,⟨Z2731,(R (R Z7398 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z459,(R (R Z4124 u14 14) u78 78),Z459,Z459⟩,⟨Z1396,(R (R Z5071 u14 14) u78 78),Z1396,Z1396⟩,⟨Z2083,Z6190,Z2083,Z2083⟩,⟨(R u106 Z2992 106),(R (R Z7486 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z593,Z4324,Z593,Z593⟩,⟨(R u93 Z1495 93),(R (R Z5185 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),Z6524,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3327,(R Z7836 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),Z4804,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1810 103),Z5449,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2554 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z305,Z3832,Z305,Z305⟩,⟨Z1304,Z4968,Z1304,Z1304⟩,⟨Z1968,(R Z5748 u120 120),Z1968,Z1968⟩,⟨Z2768,(R (R Z7417 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z513,(R (R Z4147 u14 14) u78 78),Z513,Z513⟩,⟨Z1416,(R (R Z5092 u14 14) u78 78),Z1416,Z1416⟩,⟨(R u106 Z2187 106),(R (R Z6310 u16 16) u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3051 u127 127),Z7533,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z747 u16 16),Z4470,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1535 93),Z5217,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2358 109),(R Z6604 u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z901,(R Z4735 u84 84),Z901,Z901⟩,⟨(R (R Z1628 u24 24) u64 64),Z5280,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6690,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z165,Z3691,Z165,Z165⟩,⟨(R u88 Z1136 88),Z4866,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1836,(R Z5538 u120 120),Z1836,Z1836⟩,⟨(R u113 Z2612 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z347,Z3884,Z347,Z347⟩,⟨Z1347,Z5007,Z1347,Z1347⟩,⟨(R u103 Z2027 103),Z5988,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7453 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z546,(R (R Z4183 u14 14) u78 78),Z546,Z546⟩,⟨Z1442,(R (R (R Z5123 u14 14) u78 78) u120 120),Z1442,Z1442⟩,⟨(R Z2236 u108 108),Z6378,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7721,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3528,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z960,(R (R Z4756 u14 14) u78 78),Z960,Z960⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5347 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3759,Z194,Z194⟩,⟨(R u88 Z1178 88),(R (R Z4912 u14 14) u78 78),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z1866 u108 108),Z5620,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7293 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z392,Z4068,Z392,Z392⟩,⟨Z1375,(R Z5052 u120 120),Z1375,Z1375⟩,⟨(R Z2055 u39 39),(R (R Z6042 u16 16) u80 80),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u113 Z2939 113),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z565,(R Z4260 u84 84),Z565,Z565⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5151 u14 14) u78 78),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2297 45),(R Z6446 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7797 u108 108),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3594,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1005,(R Z4787 u84 84),Z1005,Z1005⟩,⟨Z1765,(R Z5410 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2526 49),(R Z6838 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z283,Z3800,Z283,Z283⟩,⟨(R (R u88 Z1251 88) u120 120),(R Z4939 u84 84),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨Z1937,(R Z5694 u120 120),Z1937,Z1937⟩,⟨Z2742,(R (R Z7403 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4130 u14 14) u78 78),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1403,(R (R (R Z5076 u14 14) u78 78) u84 84),Z1403,Z1403⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6233 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7495,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4354 u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1500,(R Z5196 u84 84),Z1500,Z1500⟩,⟨(R u109 Z2322 109),Z6536,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3333,(R Z7847 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1102,Z4815,Z1102,Z1102⟩,⟨Z1820,Z5464,Z1820,Z1820⟩,⟨(R u113 Z2558 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3860,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1316,Z4974,Z1316,Z1316⟩,⟨Z1974,(R Z5779 u120 120),Z1974,Z1974⟩,⟨Z2780,(R (R Z7434 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z519,(R (R Z4151 u14 14) u78 78),Z519,Z519⟩,⟨(R u60 Z1420 60),(R (R (R Z5098 u14 14) u78 78) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2193,(R (R (R Z6324 u16 16) u80 80) u108 108),Z2193,Z2193⟩,⟨(R u60 Z3060 60),(R Z7556 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4498 u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5224,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2382,Z6624,Z2382,Z2382⟩,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3422,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4567,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5242,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2395 45),(R Z6644 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z141,Z3651,Z141,Z141⟩,⟨(R Z1118 u24 24),Z4833,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1825,Z5476,Z1825,Z1825⟩,⟨(R u49 Z2586 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3873,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1327,Z4982,Z1327,Z1327⟩,⟨(R u103 Z2008 103),(R Z5853 u120 120),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2786 u120 120),(R (R Z7439 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z533,(R (R Z4165 u14 14) u78 78),Z533,Z533⟩,⟨Z1425,(R (R Z5105 u14 14) u78 78),Z1425,Z1425⟩,⟨Z2209,(R (R Z6334 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u60 Z3068 60),(R Z7587 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,Z4740,Z926,Z926⟩,⟨(R u88 Z1637 88),(R Z5303 u120 120),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2475,(R (R Z6716 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z176,Z3722,Z176,Z176⟩,⟨Z1160,(R Z4894 u120 120),Z1160,Z1160⟩,⟨Z1845,Z5557,Z1845,Z1845⟩,⟨(R u113 Z2617 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z366,(R (R Z3980 u14 14) u78 78),Z366,Z366⟩,⟨Z1353,Z5016,Z1353,Z1353⟩,⟨Z2042,(R Z6004 u108 108),Z2042,Z2042⟩,⟨(R Z2861 u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z554,Z4198,Z554,Z554⟩,⟨(R Z1462 u124 124),(R (R Z5132 u14 14) u78 78),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2241,(R Z6400 u64 64),Z2241,Z2241⟩,⟨Z3197,Z7736,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3540,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z985 u84 84),(R (R Z4763 u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1733 u42 42),(R Z5363 u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2513 113),Z6793,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1183 88),Z4922,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1871,Z5645,Z1871,Z1871⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z7300 u16 16) u80 80) u108 108),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4083,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1388,(R (R Z5061 u14 14) u78 78),Z1388,Z1388⟩,⟨(R u103 Z2063 103),Z6084,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2964,(R (R Z7477 u16 16) u80 80),Z2964,Z2964⟩⟩,⟨⟨Z579,(R Z4280 u84 84),Z579,Z579⟩,⟨(R u93 Z1488 93),(R (R Z5160 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2305 45),(R Z6506 u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7807 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1042,(R Z4794 u84 84),Z1042,Z1042⟩,⟨(R Z1791 u39 39),(R Z5427 u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2531 49),Z6857,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3820,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 Z1260 29),(R (R Z4948 u84 84) u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1948,Z5719,Z1948,Z1948⟩,⟨Z2749,(R (R Z7408 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4138 u14 14) u78 78),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1409,(R (R (R Z5083 u14 14) u78 78) u84 84),Z1409,Z1409⟩,⟨(R u106 Z2180 106),(R Z6268 u108 108),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3041,Z7517,Z3041,Z3041⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4386,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1507 29),(R (R Z5204 u84 84) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),Z6548,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3434,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4608 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),Z5262,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2412 109),Z6660,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z152,Z3671,Z152,Z152⟩,⟨(R u88 Z1124 88),Z4849,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1829,Z5501,Z1829,Z1829⟩,⟨(R u49 Z2590 49),Z7057,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z340,Z3877,Z340,Z340⟩,⟨Z1335,Z4991,Z1335,Z1335⟩,⟨(R u103 Z2016 103),Z5966,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u63 Z2792 63),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z537,(R (R Z4170 u14 14) u78 78),Z537,Z537⟩,⟨(R u60 Z1429 60),(R (R (R Z5111 u14 14) u78 78) u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2214,(R (R Z6344 u16 16) u80 80),Z2214,Z2214⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7626 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z932 u84 84),Z4746,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u88 Z1647 88),(R Z5318 u84 84),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2485 u80 80),(R (R Z6764 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z185,Z3733,Z185,Z185⟩,⟨(R Z1169 u24 24),(R (R (R Z4905 u14 14) u78 78) u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1851,(R Z5582 u120 120),Z1851,Z1851⟩,⟨(R u60 Z2639 60),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z380,Z4012,Z380,Z380⟩,⟨Z1357,(R Z5025 u120 120),Z1357,Z1357⟩,⟨Z2046,Z6014,Z2046,Z2046⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7464 u16 16) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z558,Z4218,Z558,Z558⟩,⟨(R u29 Z1468 29),(R (R Z5138 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2250 60),(R Z6424 u108 108),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3209,Z7743,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z992,Z4769,Z992,Z992⟩,⟨(R u106 Z1749 106),(R (R Z5378 u84 84) u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2517 113),(R Z6805 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z260,Z3771,Z260,Z260⟩,⟨Z1200,Z4927,Z1200,Z1200⟩,⟨(R u109 Z1906 109),Z5658,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),(R Z7381 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4108 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,(R (R Z5067 u14 14) u78 78),Z1392,Z1392⟩,⟨Z2071,Z6126,Z2071,Z2071⟩,⟨(R u106 Z2989 106),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4300 u84 84) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1492 93),(R (R (R Z5179 u14 14) u78 78) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),Z6516,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3320,(R (R Z7822 u64 64) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),Z4801,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1800,(R Z5439 u120 120),Z1800,Z1800⟩,⟨(R u113 Z2551 113),(R Z6877 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3827,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1287 93),Z4960,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1962,Z5741,Z1962,Z1962⟩,⟨Z2754,(R (R Z7414 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4143 u14 14) u78 78),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1413,(R (R Z5089 u14 14) u78 78),Z1413,Z1413⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z6300 u16 16) u80 80),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7522,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4424,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1530 93),Z5212,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2337 45),Z6578,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3464,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,(R Z4716 u120 120),Z883,Z883⟩,⟨(R Z1604 u127 127),Z5271,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2435,(R Z6672 u64 64),Z2435,Z2435⟩⟩,⟨⟨Z161,Z3679,Z161,Z161⟩,⟨(R u88 Z1133 88),Z4862,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1833,Z5527,Z1833,Z1833⟩,⟨(R u113 Z2603 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3881,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1344,(R Z4998 u120 120),Z1344,Z1344⟩,⟨(R u103 Z2024 103),Z5978,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2810 u39 39),(R (R Z7447 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z543,(R (R (R Z4175 u14 14) u78 78) u120 120),Z543,Z543⟩,⟨(R u60 Z1433 60),(R (R Z5118 u14 14) u78 78),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2231,Z6352,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7716 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3512,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z941,(R (R Z4753 u14 14) u78 78),Z941,Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5330 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3741,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1173 u24 24),(R (R Z4909 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1860,Z5606,Z1860,Z1860⟩,⟨Z2647,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z386,(R (R Z4051 u14 14) u78 78),Z386,Z386⟩,⟨Z1368,Z5045,Z1368,Z1368⟩,⟨Z2050,Z6022,Z2050,Z2050⟩,⟨(R u113 Z2921 113),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z562,(R Z4254 u84 84),Z562,Z562⟩,⟨(R u29 Z1474 29),(R (R (R Z5144 u14 14) u78 78) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2261 60),Z6434,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7771,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z999,(R Z4780 u120 120),Z999,Z999⟩,⟨(R u106 Z1755 106),(R Z5388 u84 84),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2522,(R Z6817 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R Z273 u14 14),Z3793,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u88 Z1241 88),(R Z4933 u120 120),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1925,Z5675,Z1925,Z1925⟩,⟨Z2734,(R (R Z7400 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z480 u14 14),(R (R (R Z4125 u14 14) u78 78) u84 84),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1400,(R (R (R Z5073 u14 14) u78 78) u84 84),Z1400,Z1400⟩,⟨(R Z2107 u42 42),Z6192,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2994 u124 124),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z594,Z4332,Z594,Z594⟩,⟨(R u93 Z1496 93),(R (R (R Z5188 u14 14) u78 78) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),Z6526,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3328,(R Z7839 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),Z4808,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1815,Z5454,Z1815,Z1815⟩,⟨(R u113 Z2555 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z308,Z3854,Z308,Z308⟩,⟨Z1307,Z4969,Z1307,Z1307⟩,⟨Z1969,(R Z5757 u120 120),Z1969,Z1969⟩,⟨Z2769,(R (R Z7418 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z516,(R (R Z4148 u14 14) u78 78),Z516,Z516⟩,⟨(R u60 Z1417 60),(R (R Z5093 u14 14) u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z6316 u16 16) u80 80),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u60 Z3054 60),Z7536,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4490,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5218 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6606,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z904,Z4736,Z904,Z904⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5281 u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6694,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z166,Z3703,Z166,Z166⟩,⟨(R u88 Z1137 88),Z4871,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1837,Z5540,Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z353,Z3885,Z353,Z353⟩,⟨Z1348,(R Z5008 u120 120),Z1348,Z1348⟩,⟨(R u103 Z2028 103),Z5992,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2841,(R (R (R Z7454 u16 16) u80 80) u108 108),Z2841,Z2841⟩⟩,⟨⟨Z547,(R (R Z4184 u14 14) u78 78),Z547,Z547⟩,⟨Z1445,(R (R Z5125 u14 14) u78 78),Z1445,Z1445⟩,⟨(R Z2237 u108 108),Z6384,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7722 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z962,(R (R Z4757 u14 14) u78 78),Z962,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5353 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3760,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1179 88),(R (R Z4915 u14 14) u78 78),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1867,(R Z5621 u120 120),Z1867,Z1867⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7296 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u88 Z395 88),Z4070,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1380,(R (R (R Z5057 u14 14) u78 78) u84 84),Z1380,Z1380⟩,⟨(R u103 Z2057 103),(R (R Z6044 u16 16) u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2946,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z567,(R Z4266 u84 84),Z567,Z567⟩,⟨(R u93 Z1484 93),(R (R Z5152 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),(R Z6448 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7801 u108 108),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3596,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1009,(R Z4788 u84 84),Z1009,Z1009⟩,⟨(R Z1786 u39 39),(R (R Z5413 u84 84) u120 120),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2527 49),Z6840,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z285,Z3810,Z285,Z285⟩,⟨(R (R u88 (R Z1252 u84 84) 88) u120 120),(R Z4941 u84 84),(R (R u88 (R Z1252 u84 84) 88) u120 120),(R (R u88 (R Z1252 u84 84) 88) u120 120)⟩,⟨Z1940,(R Z5698 u120 120),Z1940,Z1940⟩,⟨Z2745,(R (R (R Z7404 u16 16) u80 80) u108 108),Z2745,Z2745⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),(R (R Z4132 u14 14) u78 78),(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨Z1404,(R (R (R Z5077 u14 14) u78 78) u84 84),Z1404,Z1404⟩,⟨(R u109 Z2122 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7496,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4356 u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),(R Z5198 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),Z6540,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3335,(R Z7851 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1113,Z4817,Z1113,Z1113⟩,⟨Z1821,Z5467,Z1821,Z1821⟩,⟨Z2575,(R (R (R Z6939 u16 16) u80 80) u108 108),Z2575,Z2575⟩⟩,⟨⟨Z328,Z3861,Z328,Z328⟩,⟨Z1317,(R Z4975 u120 120),Z1317,Z1317⟩,⟨Z1975,(R Z5803 u120 120),Z1975,Z1975⟩,⟨(R Z2781 u120 120),(R (R Z7435 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z522,(R (R Z4152 u14 14) u78 78),Z522,Z522⟩,⟨Z1421,(R (R Z5100 u14 14) u78 78),Z1421,Z1421⟩,⟨Z2194,(R (R Z6326 u16 16) u80 80),Z2194,Z2194⟩,⟨(R u60 Z3061 60),(R Z7560 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4500 u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1564 29),Z5229,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),(R Z6630 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3424,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4576 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5243 u120 120),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6648 u108 108),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z146,Z3656,Z146,Z146⟩,⟨(R Z1119 u24 24),(R Z4834 u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1826,Z5494,Z1826,Z1826⟩,⟨(R u49 Z2587 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z334,Z3874,Z334,Z334⟩,⟨Z1328,Z4985,Z1328,Z1328⟩,⟨(R u103 Z2009 103),Z5855,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2787,(R (R Z7440 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z534,(R (R Z4166 u14 14) u78 78),Z534,Z534⟩,⟨(R u60 Z1426 60),(R (R Z5106 u14 14) u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2210,(R (R Z6336 u16 16) u80 80),Z2210,Z2210⟩,⟨(R u60 Z3072 60),Z7607,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z927,Z4741,Z927,Z927⟩,⟨(R u88 Z1641 88),Z5305,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R Z2482 u108 108),Z6732,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z178,Z3724,Z178,Z178⟩,⟨Z1161,Z4896,Z1161,Z1161⟩,⟨Z1847,Z5572,Z1847,Z1847⟩,⟨Z2628,(R (R Z7188 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3984,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1354,(R Z5017 u120 120),Z1354,Z1354⟩,⟨Z2043,Z6006,Z2043,Z2043⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R Z7461 u16 16) u80 80) u108 108),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z555,Z4213,Z555,Z555⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5133 u14 14) u78 78),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2247,Z6406,Z2247,Z2247⟩,⟨Z3206,(R Z7740 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3559,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z986 u84 84),(R (R (R Z4764 u14 14) u78 78) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1734 u42 42),(R Z5368 u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2514 113),Z6795,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1184 88),Z4923,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1894 u39 39),(R Z5648 u120 120),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2682 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4084,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1389,(R (R Z5062 u14 14) u78 78),Z1389,Z1389⟩,⟨(R u103 Z2065 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u106 Z2978 106),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z580,(R Z4292 u84 84),Z580,Z580⟩,⟨(R u93 Z1489 93),(R (R (R Z5161 u14 14) u78 78) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6508 u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3317,(R Z7818 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3617,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),(R (R Z4795 u84 84) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1796 103),Z5432,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2532 49),(R Z6863 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3821,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1278,Z4952,Z1278,Z1278⟩,⟨Z1950,Z5720,Z1950,Z1950⟩,⟨Z2750,(R (R Z7409 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z499,(R (R Z4139 u14 14) u78 78),Z499,Z499⟩,⟨Z1410,(R (R (R (R Z5084 u14 14) u78 78) u84 84) u120 120),Z1410,Z1410⟩,⟨(R u106 Z2181 106),Z6270,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3045,Z7519,Z3045,Z3045⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4406 u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1509 29),(R Z5206 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,Z6572,Z2329,Z2329⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4614,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z5263,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6664,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z158,Z3672,Z158,Z158⟩,⟨(R u88 Z1125 88),Z4853,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1830,Z5516,Z1830,Z1830⟩,⟨(R u49 Z2591 49),Z7062,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3878,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1341,Z4993,Z1341,Z1341⟩,⟨(R u103 Z2019 103),(R (R Z5970 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2794,(R (R Z7444 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨Z539,(R (R Z4171 u14 14) u78 78),Z539,Z539⟩,⟨Z1430,(R (R Z5113 u14 14) u78 78),Z1430,Z1430⟩,⟨Z2215,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2215,Z2215⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7632 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z933 u84 84),(R Z4747 u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u88 Z1650 88),(R Z5322 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6779 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R Z188 u84 84),Z3735,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1170 u24 24),(R (R Z4906 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1854,Z5587,Z1854,Z1854⟩,⟨(R u60 Z2642 60),(R (R Z7196 u16 16) u80 80),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u88 Z382 88),Z4016,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1358,Z5027,Z1358,Z1358⟩,⟨Z2047,Z6016,Z2047,Z2047⟩,⟨(R u49 Z2895 49),(R (R Z7466 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z559,Z4232,Z559,Z559⟩,⟨(R u29 Z1469 29),(R (R Z5139 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2252 60),Z6426,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7748 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3574,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z993,Z4770,Z993,Z993⟩,⟨Z1751,(R Z5380 u84 84),Z1751,Z1751⟩,⟨(R u113 Z2518 113),Z6807,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z263,Z3773,Z263,Z263⟩,⟨(R u88 Z1229 88),Z4928,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5659 u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2719 113),(R Z7387 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4122 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R (R Z5068 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2074,Z6146,Z2074,Z2074⟩,⟨Z2990,(R (R Z7484 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R Z590 u16 16),(R Z4308 u84 84),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5181 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z6518,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3321,(R (R Z7826 u64 64) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),Z4802,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1808 103),Z5441,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2552 113),(R Z6883 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3829,Z300,Z300⟩,⟨(R u93 Z1292 93),Z4961,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1963,(R Z5743 u120 120),Z1963,Z1963⟩,⟨Z2755,(R (R Z7415 u16 16) u80 80),Z2755,Z2755⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4145 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1414,(R (R Z5090 u14 14) u78 78),Z1414,Z1414⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z6306 u16 16) u80 80),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R Z3049 u124 124),(R Z7524 u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z724,Z4426,Z724,Z724⟩,⟨(R u93 Z1531 93),Z5213,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6580,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,(R (R Z4733 u14 14) u78 78),Z894,Z894⟩,⟨Z1606,Z5272,Z1606,Z1606⟩,⟨Z2446,Z6676,Z2446,Z2446⟩⟩,⟨⟨Z163,Z3689,Z163,Z163⟩,⟨(R u88 Z1134 88),Z4863,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1834,Z5533,Z1834,Z1834⟩,⟨(R u113 Z2604 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3882,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1345,Z5003,Z1345,Z1345⟩,⟨(R u103 Z2025 103),Z5980,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2829 103),(R (R Z7451 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z544,(R (R (R Z4176 u14 14) u78 78) u120 120),Z544,Z544⟩,⟨Z1434,(R (R Z5121 u14 14) u78 78),Z1434,Z1434⟩,⟨Z2232,Z6358,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7718,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,(R (R Z4754 u14 14) u78 78),Z943,Z943⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5335 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3756,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u88 Z1175 88),(R (R Z4910 u14 14) u78 78),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1863,Z5611,Z1863,Z1863⟩,⟨(R u60 Z2648 60),Z7246,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u88 Z389 88),(R (R Z4052 u14 14) u78 78),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1369,(R Z5047 u120 120),Z1369,Z1369⟩,⟨(R Z2052 u39 39),Z6024,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u113 Z2933 113),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z563,(R Z4256 u84 84),Z563,Z563⟩,⟨(R u29 Z1475 29),(R (R Z5146 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 Z2262 60),Z6436,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7777 u108 108),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨Z87,Z3591,Z87,Z87⟩,⟨Z1003,Z4782,Z1003,Z1003⟩,⟨(R u106 Z1756 106),(R Z5403 u84 84),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2523 49),Z6833,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z276,Z3794,Z276,Z276⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),Z4935,(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1935,(R Z5676 u120 120),Z1935,Z1935⟩,⟨Z2736,(R (R Z7401 u16 16) u80 80),Z2736,Z2736⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),(R (R (R Z4126 u14 14) u78 78) u84 84),(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨Z1401,(R (R (R Z5074 u14 14) u78 78) u84 84),Z1401,Z1401⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6208 u108 108),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2999,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z599,Z4334,Z599,Z599⟩,⟨(R u93 Z1498 93),(R Z5193 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2320 109),Z6528,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3329,Z7840,Z3329,Z3329⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1091,(R Z4809 u120 120),Z1091,Z1091⟩,⟨Z1818,Z5458,Z1818,Z1818⟩,⟨(R u113 Z2556 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z314,Z3858,Z314,Z314⟩,⟨Z1309,Z4970,Z1309,Z1309⟩,⟨Z1971,Z5774,Z1971,Z1971⟩,⟨Z2777,(R (R Z7421 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z517,(R (R Z4149 u14 14) u78 78),Z517,Z517⟩,⟨Z1418,(R (R Z5096 u14 14) u78 78),Z1418,Z1418⟩,⟨Z2189,(R (R Z6318 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u60 Z3055 60),Z7537,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z767,Z4492,Z767,Z767⟩,⟨(R u29 Z1555 29),Z5220,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6608,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z906,Z4737,Z906,Z906⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5298,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6696,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z167,Z3706,Z167,Z167⟩,⟨Z1140,(R Z4872 u120 120),Z1140,Z1140⟩,⟨Z1838,Z5553,Z1838,Z1838⟩,⟨(R u113 Z2614 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z354,Z3886,Z354,Z354⟩,⟨Z1349,Z5010,Z1349,Z1349⟩,⟨(R u103 Z2029 103),Z5996,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2843,(R (R Z7455 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z548,(R Z4190 u84 84),Z548,Z548⟩,⟨Z1451,(R (R Z5127 u14 14) u78 78),Z1451,Z1451⟩,⟨(R Z2238 u108 108),Z6386,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7726 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3534,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z979,(R (R Z4758 u14 14) u78 78),Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5358 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3761,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1180 88),(R (R Z4916 u14 14) u78 78),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1868 u108 108),Z5623,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7297 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u88 Z398 88),Z4074,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1381,(R (R Z5058 u14 14) u78 78),Z1381,Z1381⟩,⟨(R u103 Z2058 103),Z6058,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u60 Z2947 60),(R (R Z7474 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z569,(R Z4268 u84 84),Z569,Z569⟩,⟨(R u93 Z1485 93),(R (R (R Z5153 u14 14) u78 78) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2299 45),Z6494,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7802 u64 64) u108 108),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1011 u24 24),(R Z4789 u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1787 u39 39),Z5420,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2528 49),(R Z6841 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z286,Z3813,Z286,Z286⟩,⟨(R (R u88 (R Z1253 u84 84) 88) u120 120),(R Z4942 u84 84),(R (R u88 (R Z1253 u84 84) 88) u120 120),(R (R u88 (R Z1253 u84 84) 88) u120 120)⟩,⟨Z1943,Z5700,Z1943,Z1943⟩,⟨Z2746,(R (R Z7405 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),(R (R Z4134 u14 14) u78 78),(R (R Z485 u14 14) u42 42),(R (R Z485 u14 14) u42 42)⟩,⟨Z1406,(R (R (R Z5078 u14 14) u78 78) u84 84),Z1406,Z1406⟩,⟨(R u106 Z2170 106),Z6237,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7500 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4362,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),(R Z5199 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2324 109),(R Z6542 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1114,Z4821,Z1114,Z1114⟩,⟨Z1822,Z5468,Z1822,Z1822⟩,⟨(R u49 Z2576 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z329,Z3864,Z329,Z329⟩,⟨Z1321,Z4977,Z1321,Z1321⟩,⟨Z1976,Z5805,Z1976,Z1976⟩,⟨(R Z2782 u120 120),(R (R Z7436 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z525,(R (R Z4154 u14 14) u78 78),Z525,Z525⟩,⟨(R u60 Z1422 60),(R (R Z5102 u14 14) u78 78),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2197,(R (R Z6328 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u60 Z3062 60),(R Z7566 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z773 u80 80),Z4506,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1565 29),Z5230,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6632 u108 108),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31851 ok31851)
