import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s28064 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 57349) (lf 57349)) (node (lf 1286173) (lf 6420178589958019465240) (lf 1286173) (lf 1286173)) (node (lf 4362575917) (lf 17180983304) (lf 4362575917) (lf 4362575917)) (node (lf 53332287234073) (lf 8707800059272789360708) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 9740205138888510980100) (lf 810737552788455440) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879620745) (lf 8264961085922410414108) (lf 11879620745) (lf 11879620745)) (node (lf 5167947781) (lf 114358739402766) (lf 5167947781) (lf 5167947781)) (lf 7047258181)) (node (node (lf 87420906365063) (lf 10603749406) (lf 87420906365063) (lf 87420906365063)) (node (lf 7010555477762724118670) (lf 117659287601196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560262138234951729288) (lf 114360215797796) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1958119)) (node (node (lf 47832447000599) (lf 1008923977362178134) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407757334) (lf 123159664394326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101206729) (lf 135254426697816) (lf 15101206729) (lf 15101206729)) (lf 3293449))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 86441664369572064459407374) (lf 95667712540696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 7674737322161552801800) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 1153035867104346182) (lf 1810635) (lf 1810635))) (node (node (lf 13490069641) (lf 783709902542848024) (lf 13490069641) (lf 13490069641)) (node (lf 3154485291) (lf 6641611579735509680158) (lf 3154485291) (lf 3154485291)) (node (lf 13490512007) (lf 114359142055956) (lf 13490512007) (lf 13490512007)) (lf 7449944167)) (node (node (lf 44531361898505) (lf 11543273516) (lf 44531361898505) (lf 44531361898505)) (node (lf 864788446912544912) (lf 109962840309806) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 59928820162629) (lf 135251071254566) (lf 59928820162629) (lf 59928820162629)) (lf 16443539636)) (node (node (lf 118208171532435) (lf 6641530507245635469328) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 13154607172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973254165) (lf 1107982276363206692) (lf 5973254165) (lf 5973254165)) (lf 3408159))) (node (node (node (lf 10000375941) (lf 3309923) (lf 10000375941) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 8265105198911463276568) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564831) (lf 1153049057083326472) (lf 1564831) (lf 1564831)) (node (lf 193520556818520) (lf 1099008065410007120) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 42333143965709) (lf 711654507528044572) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577771) (lf 7527136360068471586846) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874309) (lf 7674737328758622568468) (lf 57729796874309) (lf 57729796874309)) (lf 15503777959)) (node (node (lf 936845489248239752) (lf 1008905279020490804) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11363464596172608782372) (lf 8265060178308352278580) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 121509793800333) (lf 127555697705016) (lf 121509793800333) (lf 121509793800333)) (lf 7047159865)) (node (node (lf 31337759301641) (lf 8264916043329066860560) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639157) (lf 140751448268880) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748167) (lf 134153707585606) (lf 119311441748167) (lf 119311441748167)) (lf 3457325))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (node (lf 12282355879) (lf 8264916049926136627228) (lf 12282355879) (lf 12282355879)) (node (lf 1153027620231151800) (lf 135249326424076) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1925349)) (node (node (lf 95118293049477) (lf 10469531676) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 7084360466799689891884) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 127553416003606) (lf 114912455614601) (lf 114912455614601)) (lf 59930162339885)) (node (node (lf 86321931657363) (lf 12885426211) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 123157516910646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16040681615) (lf 118760544075846) (lf 16040681615) (lf 16040681615)) (lf 17181819070)) (node (node (lf 101715094446217) (lf 8265006115321614434320) (lf 101715094446217) (lf 101715094446217)) (node (lf 516123) (lf 82472499068936) (lf 516123) (lf 516123)) (node (lf 6510288983) (lf 1098992670636376120) (lf 6510288983) (lf 6510288983)) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 1204357) (lf 1204357)) (node (lf 1279055281468424204) (lf 7379409281792660979736) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4094074909) (lf 134152230862856) (lf 4094074909) (lf 4094074909)) (node (lf 119311441666201) (lf 8707836088069808390212) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 84122371432583) (lf 918813493921603600) (lf 84122371432583) (lf 84122371432583)) (node (lf 15637717129) (lf 105563585773596) (lf 15637717129) (lf 15637717129)) (node (lf 125907840311429) (lf 16375726094) (lf 125907840311429) (lf 125907840311429)) (lf 6778560549)) (node (node (lf 11745239183) (lf 810742495423397932) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959783715618958) (lf 7379508373079091216430) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7181279307) (lf 16375906340) (lf 7181279307) (lf 7181279307)) (lf 1666396741031313458)) (node (node (lf 84022336846697872777953286) (lf 15033720928) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802102669491) (lf 10403037198) (lf 135802102669491) (lf 135802102669491)) (node (lf 114912724066449) (lf 135255500439656) (lf 114912724066449) (lf 114912724066449)) (lf 3457297))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 104464276209806) (lf 8264952076524132401176) (lf 104464276209806) (lf 104464276209806)) (node (lf 4228309039) (lf 1098987169856929800) (lf 4228309039) (lf 4228309039)) (node (lf 1663131) (lf 1153040265150922822) (lf 1663131) (lf 1663131))) (node (node (lf 5033287691) (lf 864780748853870616) (lf 5033287691) (lf 5033287691)) (node (lf 15772000427) (lf 7895990176750040891422) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 16375775252) (lf 1646665) (lf 1646665)) (lf 7449927719)) (node (node (lf 1225023080250851336) (lf 864786796906020910) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12282405043) (lf 7084369478396991160372) (lf 12282405043) (lf 12282405043)) (node (lf 12248998395249496195084) (lf 13960085584) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 7986798679)) (node (node (lf 118209782210711) (lf 7526974222785304559632) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 14496235547) (lf 1515577) (lf 1515577)) (node (lf 186922480205844) (lf 1062946280223637542) (lf 186922480205844) (lf 186922480205844)) (lf 3522847))) (node (node (node (lf 13221666949) (lf 3342697) (lf 13221666949) (lf 13221666949)) (node (lf 15369347237) (lf 6420178592157042720796) (lf 15369347237) (lf 15369347237)) (node (lf 1441187619047702584) (lf 78074720927756) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345474265) (lf 1099008065946878040) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 86321394720907) (lf 819744752848519196) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304007577765) (lf 8265042151815214858270) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 1153035863748902932) (lf 57729259970569) (lf 57729259970569)) (lf 15638241481)) (node (node (lf 14161191059) (lf 864791194952532022) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573477) (lf 123157382692916) (lf 134702322573477) (lf 134702322573477)) (node (lf 8117504253868195217548) (lf 135252279214136) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 206715166064696)) (node (node (lf 48929945329673) (lf 7084333429808762830864) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639129) (lf 6789032397843495747592) (lf 12416639129) (lf 12416639129)) (node (lf 119311441649815) (lf 140751985311832) (lf 119311441649815) (lf 119311441649815)) (lf 3457327))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 7084333436405832597532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565315) (lf 7674737324360576057356) (lf 565315) (lf 565315)) (lf 1925351)) (node (node (lf 6346382602072256233604) (lf 810737553727979550) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11142328850567594852390) (lf 98967589650476) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311039013061) (lf 792724803948953622) (lf 119311039013061) (lf 119311039013061)) (lf 130307833233612)) (node (node (lf 99516339658901) (lf 13423108168) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772796967) (lf 7896125303430559924288) (lf 31339772796967) (lf 31339772796967)) (node (lf 130855844003982) (lf 135253218738246) (lf 130855844003982) (lf 130855844003982)) (lf 3162371)) (node (node (lf 828746454143238280) (lf 109960827043856) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548467) (lf 91268592222216) (lf 1548467) (lf 1548467)) (node (lf 53332287348809) (lf 1099005864776106040) (lf 53332287348809) (lf 53332287348809)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 1204359) (lf 1204359)) (node (lf 990895282651873428) (lf 7084324427007554584600) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499741) (lf 8707691939896383438856) (lf 499741) (lf 499741)) (node (lf 119311374549144) (lf 1099005865581412420) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 110511187370119) (lf 10939924496) (lf 110511187370119) (lf 110511187370119)) (node (lf 15637880969) (lf 112160655638556) (lf 15637880969) (lf 15637880969)) (node (lf 1026930679425286276) (lf 1098986070747938830) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15638241445)) (node (node (lf 96217938911367) (lf 900814494413422636) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524526737) (lf 7527091332868290822190) (lf 97318524526737) (lf 97318524526737)) (node (lf 15772262603) (lf 101166210285606) (lf 15772262603) (lf 15772262603)) (lf 16577880275)) (node (node (lf 118207768879251) (lf 6346364587667236257808) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669463) (lf 10403102742) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728595) (lf 17181802604) (lf 1728595) (lf 1728595)) (lf 3424537))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 1351843) (lf 100065759117336) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 8707800026287440527368) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 1153056757825585222) (lf 14832738461) (lf 14832738461))) (node (node (lf 11476787339) (lf 918817891968114712) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 7379508364282998194206) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 891809493175287828) (lf 40136939708425) (lf 40136939708425)) (lf 16577798375)) (node (node (lf 114908697059465) (lf 11678277678) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308953267) (lf 100067638165556) (lf 16308953267) (lf 16308953267)) (node (lf 130305886871749) (lf 15973351534) (lf 130305886871749) (lf 130305886871749)) (lf 16577880247)) (node (node (lf 7896026205551489900690) (lf 6641539514444890226704) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953558553) (lf 15838961772) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106488855) (lf 134152768061496) (lf 48934106488855) (lf 48934106488855)) (lf 3309861))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1006706695) (lf 1006706695)) (node (lf 99517413499013) (lf 7379409283991684235292) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691389105) (lf 91268860657676) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709823844560) (lf 1099008067020619880) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 112710479093899) (lf 900805692213452828) (lf 112710479093899) (lf 112710479093899)) (node (lf 130303739076749) (lf 112160789856286) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745161) (lf 1099008061383475220) (lf 57730333745161) (lf 57730333745161)) (lf 16040960235)) (node (node (lf 7748434236364146507923) (lf 900825489529700416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859493557) (lf 8265006136212335362102) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027415751) (lf 118760409858116) (lf 14027415751) (lf 14027415751)) (lf 25502253116)) (node (node (lf 10330573028832560988168) (lf 7084360451406527102992) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953526425) (lf 78074452492296) (lf 12953526425) (lf 12953526425)) (node (lf 135804116164759) (lf 140753327489132) (lf 135804116164759) (lf 135804116164759)) (lf 3506485))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (node (lf 15637733541) (lf 7084360458003596869660) (lf 15637733541) (lf 15637733541)) (node (lf 1614019) (lf 1153051256375050252) (lf 1614019) (lf 1614019)) (lf 1990891)) (node (node (lf 7527046286980775231620) (lf 864780749256523806) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318524510351) (lf 100067101294636) (lf 97318524510351) (lf 97318524510351)) (node (lf 119310502109321) (lf 1153030366324899862) (lf 119310502109321) (lf 119310502109321)) (lf 1067481769849749676)) (node (node (lf 702645114753925252) (lf 963882476215304259) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 65424767508503) (lf 117660629778496) (lf 65424767508503) (lf 65424767508503)) (node (lf 53331750395977) (lf 129756331606096) (lf 53331750395977) (lf 53331750395977)) (lf 3293443)) (node (node (lf 972878684850667656) (lf 5829873772398985314328) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564843) (lf 108860778528776) (lf 1564843) (lf 1564843)) (node (lf 5973401625) (lf 7674737355146901635140) (lf 5973401625) (lf 5973401625)) (lf 3506497)))) (node (node (node (node (lf 1335435) (lf 3424597) (lf 1335435) (lf 1335435)) (node (lf 10551816850382935736334) (lf 94568200896536) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12685058221) (lf 8560172030501967134728) (lf 12685058221) (lf 12685058221)) (node (lf 778267) (lf 7969930297422576746566) (lf 778267) (lf 778267))) (node (node (lf 10268778629) (lf 711652308504789016) (lf 10268778629) (lf 10268778629)) (node (lf 1044936279761125512) (lf 7084324430306089467934) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12027664485213765386246) (lf 82473304375316) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16443547845)) (node (node (lf 6420178585566483398790) (lf 1008900880973979692) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12953460909) (lf 7527136368864564609070) (lf 12953460909) (lf 12953460909)) (node (lf 1679437) (lf 118758396592166) (lf 1679437) (lf 1679437)) (lf 16443654372)) (node (node (lf 100615582834823) (lf 7379382255796850196496) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802505322663) (lf 11141341222) (lf 135802505322663) (lf 135802505322663)) (node (lf 16309215443) (lf 2097396) (lf 16309215443) (lf 16309215443)) (lf 3473693))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 7896107267041817853976) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 8707836055084459556872) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 1153040265822011472) (lf 6376054815) (lf 6376054815))) (node (node (lf 42333143932939) (lf 10939990040) (lf 42333143932939) (lf 42333143932939)) (node (lf 11068316684945203691532) (lf 7084369466302363254814) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333745223) (lf 134152230961172) (lf 57730333745223) (lf 57730333745223)) (lf 16040911047)) (node (node (lf 792713258540826760) (lf 918833290969448500) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 31339638579237) (lf 105565196386356) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306155323589) (lf 107764488110136) (lf 130306155323589) (lf 130306155323589)) (lf 1112522164304265398)) (node (node (lf 1253401) (lf 8264852992934283558928) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 16510050422) (lf 4362543157) (lf 4362543157)) (node (lf 103366625961301253300994070) (lf 1062957276011003972) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3260711))) (node (node (node (lf 2617368583) (lf 3408249) (lf 2617368583) (lf 2617368583)) (node (lf 10846928735012479320070) (lf 86871887822876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 141300197728433) (lf 114358605185036) (lf 141300197728433) (lf 141300197728433)) (node (lf 843877) (lf 140753999134838) (lf 843877) (lf 843877))) (node (node (lf 112709673787525) (lf 963856087936163868) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707655931444491223180) (lf 6641611587432091074604) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595147973) (lf 101165136543766) (lf 128106595147973) (lf 128106595147973)) (lf 1941613)) (node (node (lf 29139004497941) (lf 963875879145463872) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322458773) (lf 7896125297933001785398) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027382927) (lf 16376168516) (lf 14027382927) (lf 14027382927)) (lf 17248936127)) (node (node (lf 119307280507029) (lf 7084369458605781860368) (lf 119307280507029) (lf 119307280507029)) (node (lf 499755) (lf 7674512142180183867400) (lf 499755) (lf 499755)) (node (lf 1108004270019068054) (lf 7674737348549831868472) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3424567))) (node (node (node (lf 40133852209159) (lf 734173610343907344) (lf 40133852209159) (lf 40133852209159)) (node (lf 12416508041) (lf 8264952078723155656732) (lf 12416508041) (lf 12416508041)) (node (lf 1613893) (lf 11812323342) (lf 1613893) (lf 1613893)) (lf 1990819)) (node (node (lf 25840603750411) (lf 918841536971112478) (lf 25840603750411) (lf 25840603750411)) (node (lf 96218744414351) (lf 109962706092076) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035209) (lf 1153049058022850582) (lf 128107132035209) (lf 128107132035209)) (lf 1648378493627318318)) (node (node (lf 810733705035423876) (lf 13691543628) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 93694038668630720082395158) (lf 117661166649416) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1513262256791060552) (lf 127557845188696) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 3547567)) (node (node (lf 1286299) (lf 7084252369413516525592) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 129751499767816) (lf 1400987) (lf 1400987)) (node (lf 729161) (lf 1098987173883461700) (lf 729161) (lf 729161)) (lf 3293509))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10478020865789331144716) (lf 6641539518842936737816) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575901) (lf 1098969577670623240) (lf 4362575901) (lf 4362575901)) (node (lf 6510288921) (lf 1098992671441682500) (lf 6510288921) (lf 6510288921))) (node (node (lf 9740205143286557491204) (lf 819744752043212816) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637815461) (lf 100066027552796) (lf 15637815461) (lf 15637815461)) (node (lf 97926681079912863791333380) (lf 118756785979406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047258149)) (node (node (lf 9731956871) (lf 13087522846) (lf 9731956871) (lf 9731956871)) (node (lf 8781505959783715651750) (lf 123156845821996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262142083443769480) (lf 118758262374436) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040911023)) (node (node (lf 30238650327047) (lf 14362001475) (lf 30238650327047) (lf 30238650327047)) (node (lf 93696104730988573316399126) (lf 10402988040) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14027399313) (lf 17181638744) (lf 14027399313) (lf 14027399313)) (lf 3326217))) (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 855771350710796430) (lf 6715425574329711493144) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592311) (lf 7969885227341442498568) (lf 4362592311) (lf 4362592311)) (node (lf 1810587) (lf 8560262136579375169606) (lf 1810587) (lf 1810587))) (node (node (lf 13490135177) (lf 810737553325326360) (lf 13490135177) (lf 13490135177)) (node (lf 3154468875) (lf 6715398556030482104350) (lf 3154468875) (lf 3154468875)) (node (lf 15503909063) (lf 118757188632596) (lf 15503909063) (lf 15503909063)) (lf 7047274567)) (node (node (lf 44531361882121) (lf 13087637548) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 112161863598126) (lf 1466419) (lf 1466419)) (node (lf 44535388872717) (lf 12349472824) (lf 44535388872717) (lf 44535388872717)) (lf 2023543)) (node (node (lf 118209782145171) (lf 6715317483540607893520) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 13288128539) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 186922882973764) (lf 1153040262869221412) (lf 186922882973764) (lf 186922882973764)) (lf 3440927))) (node (node (node (lf 11074117765) (lf 3178857) (lf 11074117765) (lf 11074117765)) (node (lf 88255274414894044026257412) (lf 117657945423896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 1099008060578168840) (lf 1581121) (lf 1581121)) (node (lf 193520556818512) (lf 8707908156658962727000) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 42334217707533) (lf 774708756574732316) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125901) (lf 7896071241543333707806) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120437257) (lf 8560181044298291658772) (lf 44535120437257) (lf 44535120437257)) (lf 1908841)) (node (node (lf 1543675923) (lf 1008913530995081268) (lf 1543675923) (lf 1543675923)) (node (lf 11363464596172608782356) (lf 112162266251316) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 130305886822541) (lf 129754720993336) (lf 130305886822541) (lf 130305886822541)) (lf 206716105719896)) (node (node (lf 48929945346057) (lf 94567664025616) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107974297) (lf 140751984590875) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804250415315) (lf 140750777352262) (lf 135804250415315) (lf 135804250415315)) (lf 3506477))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 15503581351) (lf 94568469331996) (lf 15503581351) (lf 15503581351)) (node (lf 1153027620231151792) (lf 17181016076) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1990885)) (node (node (lf 112710479093893) (lf 13087506460) (lf 112710479093893) (lf 112710479093893)) (node (lf 34637770711055) (lf 7527082324569524437036) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107668906183) (lf 129752439291926) (lf 128107668906183) (lf 128107668906183)) (lf 7315497005)) (node (node (lf 99516071190675) (lf 12886237248) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 7896107289032050409536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16040648847) (lf 127556637229126) (lf 16040648847) (lf 16040648847)) (lf 16510730430)) (node (node (lf 119307280490633) (lf 105562780467216) (lf 119307280490633) (lf 119307280490633)) (node (lf 417835) (lf 7674521149379438624776) (lf 417835) (lf 417835)) (node (lf 5973401673) (lf 1153035866164822072) (lf 5973401673) (lf 5973401673)) (lf 3440955)))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1335429) (lf 1335429)) (node (lf 103914386137229) (lf 7526983234382605828120) (lf 103914386137229) (lf 103914386137229)) (node (lf 499765) (lf 7305739390291907379208) (lf 499765) (lf 499765)) (node (lf 123709622395033) (lf 1098997069488259140) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 9731907719) (lf 963849490866397200) (lf 9731907719) (lf 9731907719)) (node (lf 12416589961) (lf 7527172387765978988572) (lf 12416589961) (lf 12416589961)) (node (lf 1026932878649893058) (lf 135249460641806) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 15906709733)) (node (node (lf 96217938911371) (lf 819749701120606252) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 7527082325669036064814) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5167996939) (lf 135250937036836) (lf 5167996939) (lf 5167996939)) (lf 16577896691)) (node (node (lf 84023517546404981246148614) (lf 15033172035) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091751) (lf 10403086356) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556881) (lf 17181769832) (lf 123709085556881) (lf 123709085556881)) (lf 3522833))) (node (node (node (lf 4630585349) (lf 3440987) (lf 4630585349) (lf 4630585349)) (node (lf 1335331) (lf 98966247473176) (lf 1335331) (lf 1335331)) (node (lf 4228309023) (lf 1153030365385375752) (lf 4228309023) (lf 4228309023)) (node (lf 120960373571738) (lf 8707908146763358076998) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 9597722763) (lf 864774695835664408) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 8264925058224903012382) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453701) (lf 135249863294996) (lf 44535120453701) (lf 44535120453701)) (lf 7986798663)) (node (node (lf 1225023080250834952) (lf 918829992434565166) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12148170899) (lf 7379517383576880857140) (lf 12148170899) (lf 12148170899)) (node (lf 12249124497688531386380) (lf 14496956504) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7986798647)) (node (node (lf 118209782145159) (lf 85771570872336) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558581) (lf 14496784472) (lf 35737953558581) (lf 35737953558581)) (node (lf 186922882859028) (lf 134152231108646) (lf 186922882859028) (lf 186922882859028)) (lf 3178789))) (node (node (node (lf 13221798021) (lf 3244399) (lf 13221798021) (lf 13221798021)) (node (lf 12148056197) (lf 6641539521041959993372) (lf 12148056197) (lf 12148056197)) (node (lf 175926223028284) (lf 7674521151578461880332) (lf 175926223028284) (lf 175926223028284)) (node (lf 141302345474257) (lf 1108019663248212056) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 95117487743115) (lf 819740898585133084) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915728511117) (lf 109961766567966) (lf 103915728511117) (lf 103915728511117)) (node (lf 57730333810761) (lf 8560262109091584475156) (lf 57730333810761) (lf 57730333810761)) (lf 128108541542600)) (node (node (lf 12013723795) (lf 963870381587324982) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573461) (lf 7379562420672666271798) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707800064226900869260) (lf 17181376568) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3113068)) (node (node (lf 48932092846101) (lf 7895990169053459496976) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953526453) (lf 7305541231908302716936) (lf 12953526453) (lf 12953526453)) (node (lf 135804250415255) (lf 1062977067220303976) (lf 135804250415255) (lf 135804250415255)) (lf 3375413))) (node (node (node (lf 10134610055) (lf 3441021) (lf 10134610055) (lf 10134610055)) (node (lf 11879637157) (lf 7895990175650529263644) (lf 11879637157) (lf 11879637157)) (node (lf 581699) (lf 8560226075896518934540) (lf 581699) (lf 581699)) (lf 1990887)) (node (node (lf 7526974222789667537028) (lf 810734798842003486) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11142328842320922066958) (lf 7084369473998944649260) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035269) (lf 828759098526203926) (lf 128107132035269) (lf 128107132035269)) (lf 130307833233580)) (node (node (lf 99516071190661) (lf 13422362691) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638441930791) (lf 8265060184905422045248) (lf 34638441930791) (lf 34638441930791)) (node (lf 130855843971214) (lf 17181491270) (lf 130855843971214) (lf 130855843971214)) (lf 3187075)) (node (node (lf 972861642219094152) (lf 112159850332176) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548459) (lf 11812274184) (lf 1548459) (lf 1548459)) (node (lf 6510288983) (lf 1099008063799394360) (lf 6510288983) (lf 6510288983)) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (node (lf 990895282651873420) (lf 7379472332187444281368) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559221) (lf 7305793433487435923464) (lf 12953559221) (lf 12953559221)) (node (lf 123159866572952) (lf 1153049061109858372) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 13490004103) (lf 9664225296) (lf 13490004103) (lf 13490004103)) (node (lf 828759099600830600) (lf 117658213859356) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1026932878448541828) (lf 1098997065864380430) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16443613413)) (node (node (lf 10671480967) (lf 963864889196724268) (lf 10671480967) (lf 10671480967)) (node (lf 12953460911) (lf 7896026214343152943150) (lf 12953460911) (lf 12953460911)) (node (lf 13758980235) (lf 107763280150566) (lf 13758980235) (lf 13758980235)) (lf 16577880243)) (node (node (lf 87421443301511) (lf 6641512492847125954576) (lf 87421443301511) (lf 87421443301511)) (node (lf 100617327796375) (lf 936833944711200790) (lf 100617327796375) (lf 100617327796375)) (node (lf 712787) (lf 16376512622) (lf 712787) (lf 712787)) (lf 3375389))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (node (lf 1368227) (lf 7896071238244798824472) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 1098992667415150600) (lf 12953575583) (lf 12953575583)) (node (lf 123160135041180) (lf 8560262142076933308496) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 7453250302387237781643) (lf 918841536568459288) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 7527082316872943042590) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933703852103) (lf 936845489449074708) (lf 48933703852103) (lf 48933703852103)) (lf 15638257863)) (node (node (lf 97316510998665) (lf 819754099167117364) (lf 97316510998665) (lf 97316510998665)) (node (lf 16308920467) (lf 7527136372163099492404) (lf 16308920467) (lf 16308920467)) (node (lf 112713566560397) (lf 1999024) (lf 112713566560397) (lf 112713566560397)) (lf 16577781975)) (node (node (lf 7896026202252887867526) (lf 6715326490739862650896) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543159) (lf 1998875) (lf 4362543159) (lf 4362543159)) (node (lf 65426915254295) (lf 1107986675215024184) (lf 65426915254295) (lf 65426915254295)) (lf 3162407))) (node (node (node (lf 1543577607) (lf 3539315) (lf 1543577607) (lf 1543577607)) (node (lf 125906229502117) (lf 7526983236581629083676) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744817) (lf 11812306956) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589652184) (lf 1153051262549065832) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 112711552835723) (lf 918823944650850332) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812884109) (lf 8265105202209998159902) (lf 130304812884109) (lf 130304812884109)) (node (lf 99135164195684672269221896) (lf 140753864130580) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15906726059)) (node (node (lf 1220629) (lf 918839888039215168) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 105565330604086) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040730827) (lf 127556503011396) (lf 16040730827) (lf 16040730827)) (lf 25502253116)) (node (node (lf 10330573028832560971784) (lf 7527082309176361648144) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 864792845495992472) (lf 1098956383530893320) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804116066455) (lf 17181868208) (lf 135804116066455) (lf 135804116066455)) (lf 3522869))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (node (lf 12416589991) (lf 7379508363183486566428) (lf 12416589991) (lf 12416589991)) (node (lf 1630403) (lf 82472901722126) (lf 1630403) (lf 1630403)) (lf 1925315)) (node (node (lf 7527046286980976582788) (lf 864777994370547742) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 97318524477583) (lf 7896071249239915102252) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595131529) (lf 8707800033984021921814) (lf 128106595131529) (lf 128106595131529)) (lf 130307430383788)) (node (node (lf 810733705035423890) (lf 963882483530252364) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 30239992635415) (lf 123158187999296) (lf 30239992635415) (lf 30239992635415)) (node (lf 44535388905489) (lf 16376266832) (lf 44535388905489) (lf 44535388905489)) (lf 3326211)) (node (node (lf 972878684850651272) (lf 6346382606463792283672) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564827) (lf 114358336749576) (lf 1564827) (lf 1564827)) (node (lf 6510288969) (lf 7969885260326791331908) (lf 6510288969) (lf 6510288969)) (lf 3522881)))) (node (node (node (node (lf 1597579) (lf 3473749) (lf 1597579) (lf 1597579)) (node (lf 10551960965571011592206) (lf 6641611576436974796824) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058205) (lf 8707745983091911983112) (lf 12685058205) (lf 12685058205)) (node (lf 679963) (lf 8560226107782356140102) (lf 679963) (lf 679963))) (node (node (lf 110511187370117) (lf 774708756306296856) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044936280432230536) (lf 7527046288075924013086) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12027736542807803314182) (lf 7674521155976508391444) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16443547813)) (node (node (lf 1187857) (lf 1008913530458210348) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 7896071250339426730030) (lf 11879686289) (lf 11879686289)) (node (lf 44535388921869) (lf 129753513033766) (lf 44535388921869) (lf 44535388921869)) (lf 134706416615604)) (node (node (lf 118207768879239) (lf 83572547584016) (lf 118207768879239) (lf 118207768879239)) (node (lf 135801968320663) (lf 1441947) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134419) (lf 17181884534) (lf 14430134419) (lf 14430134419)) (lf 3490077))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (node (lf 10773132750418740527108) (lf 8265042148516679974936) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1564855) (lf 1098997065461727240) (lf 1564855) (lf 1564855)) (node (lf 1843297) (lf 8707908152260916215888) (lf 1843297) (lf 1843297))) (node (node (lf 15944059559941) (lf 10201096216) (lf 15944059559941) (lf 15944059559941)) (node (lf 11068532865973856059404) (lf 7527091324072197799966) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933166964745) (lf 7674674278363839266836) (lf 48933166964745) (lf 48933166964745)) (lf 16040911015)) (node (node (lf 936828446616682632) (lf 918841538447507508) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 29140480991253) (lf 8265042163909842763828) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724033677) (lf 108863999754296) (lf 114912724033677) (lf 114912724033677)) (lf 7986815065)) (node (node (lf 13745439023113) (lf 86871082516496) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639449) (lf 2097179) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151126) (lf 134153573367876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309863))) (node (node (node (lf 4764852231) (lf 3424633) (lf 4764852231) (lf 4764852231)) (node (lf 10847144912193109418018) (lf 6641602571436743295004) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 141300197695665) (lf 118756651761676) (lf 141300197695665) (lf 141300197695665)) (lf 843843)) (node (node (lf 95118293082253) (lf 1008892084880957468) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 7084333445201925619756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 110514274869385) (lf 108861718052886) (lf 110514274869385) (lf 110514274869385)) (lf 7315742797)) (node (node (lf 1946361877) (lf 1008911880586788928) (lf 1946361877) (lf 1946361877)) (node (lf 6936804533563976614036) (lf 8265060179407863906358) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16040730767) (lf 135253084520516) (lf 16040730767) (lf 16040730767)) (lf 16577847487)) (node (node (lf 101715094462601) (lf 7379517363785671557136) (lf 101715094462601) (lf 101715094462601)) (node (lf 499739) (lf 8559955857719852957704) (lf 499739) (lf 499739)) (node (lf 1108004270018969750) (lf 8560181064089500958776) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3506487))) (node (node (node (lf 40133852274697) (lf 711647910458277904) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637880999) (lf 98966515908636) (lf 15637880999) (lf 15637880999)) (node (lf 5167980613) (lf 101164599672846) (lf 5167980613) (lf 5167980613)) (lf 8929278100447367282850)) (node (node (lf 87420906365067) (lf 963857187447791646) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384971431) (lf 8265060173910305767468) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443769540) (lf 140753864146966) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1648378493627318318)) (node (node (lf 1237015) (lf 13690830915) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 123158724870216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027432137) (lf 129756868477016) (lf 14027432137) (lf 14027432137)) (lf 3383707)) (node (node (lf 1302683) (lf 7379400274593406222360) (lf 1302683) (lf 1302683)) (node (lf 855787295240175770) (lf 130851011411976) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 5973286937) (lf 1153030369411907652) (lf 5973286937) (lf 5973286937)) (lf 3342661))))) (node (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (node (lf 1279038238836817932) (lf 6715326495137909162008) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 532541) (lf 1044931879700856840) (lf 532541) (lf 532541)) (node (lf 123709622509769) (lf 1153035866970128452) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 9740205143287027277830) (lf 864780748316999696) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416491657) (lf 7379562406379015110684) (lf 12416491657) (lf 12416491657)) (node (lf 125907840344261) (lf 127552879132686) (lf 125907840344261) (lf 125907840344261)) (lf 7315693637)) (node (node (lf 96217938927759) (lf 783720904101576748) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781442908838841073806) (lf 6715425586424339398702) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560262142083443753096) (lf 127554355527716) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1958063)) (node (node (lf 47830836371463) (lf 14362894422) (lf 47830836371463) (lf 47830836371463)) (node (lf 101717107957927) (lf 140747891343368) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101206673) (lf 129757942218856) (lf 15101206673) (lf 15101206673)) (lf 3244301))) (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 87421510402190) (lf 7084360455804573614104) (lf 87421510402190) (lf 87421510402190)) (node (lf 4362592303) (lf 8560181037701221892104) (lf 4362592303) (lf 4362592303)) (node (lf 1728715) (lf 8707836089169320017990) (lf 1728715) (lf 1728715))) (node (node (lf 7379382255801213173892) (lf 810731500307120152) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745468587) (lf 7084333437505344225310) (lf 11745468587) (lf 11745468587)) (node (lf 14430036103) (lf 127553281785876) (lf 14430036103) (lf 14430036103)) (lf 7047274535)) (node (node (lf 1224988445433233416) (lf 810743601377476654) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3691421747) (lf 117659421818926) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162573) (lf 13154779204) (lf 59928820162573) (lf 59928820162573)) (lf 7986896983)) (node (node (lf 100615985488007) (lf 7084252365015470014480) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 13288824902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1531272257321074708) (lf 1099008062457217060) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 3473695))) (node (node (node (lf 13221601413) (lf 3211625) (lf 13221601413) (lf 13221601413)) (node (lf 12148121765) (lf 123155503644696) (lf 12148121765) (lf 12148121765)) (node (lf 1441187619047702584) (lf 1153051256106614792) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556769360) (lf 1099005866923589720) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 42334217805837) (lf 783715955829489692) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511141) (lf 8265006123018195828766) (lf 103915728511141) (lf 103915728511141)) (node (lf 57730333745221) (lf 1153030366190682132) (lf 57730333745221) (lf 57730333745221)) (lf 1621353597059760200)) (node (node (lf 10134659219) (lf 12080930868) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 8265105214304626065460) (lf 101716973740197) (lf 101716973740197)) (node (lf 130306960629901) (lf 130854232637496) (lf 130306960629901) (lf 130306960629901)) (lf 206716105719864)) (node (node (lf 48932092846103) (lf 6641611572038928285712) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953526455) (lf 140753058881640) (lf 12953526455) (lf 12953526455)) (node (lf 119311441748119) (lf 140751448440912) (lf 119311441748119) (lf 119311441748119)) (lf 3359023))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 12282290311) (lf 6641611578635998052380) (lf 12282290311) (lf 12282290311)) (node (lf 1153027620231119024) (lf 8560117989505461846028) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1876163)) (node (node (lf 112711552835717) (lf 774708756708950046) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049777679) (lf 7896017206044386557996) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502125705) (lf 135249997512726) (lf 119310502125705) (lf 119310502125705)) (lf 130307900154029)) (node (node (lf 99516339626131) (lf 12885450816) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 8265042170506912530496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 130855844004038) (lf 130855172161606) (lf 130855844004038) (lf 130855844004038)) (lf 17248821441)) (node (node (lf 119309428007061) (lf 7527172381168909221904) (lf 119309428007061) (lf 119309428007061)) (node (lf 11584834534455200006170) (lf 8707538817509052563464) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 729175) (lf 1098997068682952760) (lf 729175) (lf 729175)) (lf 3473723)))) (node (node (node (node (lf 1597573) (lf 3440973) (lf 1597573) (lf 1597573)) (node (lf 846763051944411276) (lf 86871619387416) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094009373) (lf 7674674271766769500168) (lf 4094009373) (lf 4094009373)) (node (lf 123159866687688) (lf 1153040265016705092) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 110510650499207) (lf 1008885487811190800) (lf 110510650499207) (lf 110510650499207)) (node (lf 15637881009) (lf 109961632350236) (lf 15637881009) (lf 15637881009)) (node (lf 918844288368394372) (lf 17181032462) (lf 918844288368394372) (lf 918844288368394372)) (lf 16443580645)) (node (node (lf 10671480971) (lf 864785697394393132) (lf 10671480971) (lf 10671480971)) (node (lf 11879702701) (lf 8264952088618760306734) (lf 11879702701) (lf 11879702701)) (node (lf 12175328511995280900106) (lf 17181212708) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 16443662547)) (node (node (lf 87421443301523) (lf 15033983072) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107859607) (lf 936833944576983060) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085524113) (lf 16376496236) (lf 123709085524113) (lf 123709085524113)) (lf 3162391))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 7084369463003828371480) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 7969930263337716285448) (lf 4228243487) (lf 4228243487)) (node (lf 15101305037) (lf 1153049061244076102) (lf 15101305037) (lf 15101305037))) (node (node (lf 11476770955) (lf 900803493190197272) (lf 11476770955) (lf 11476770955)) (node (lf 15772016811) (lf 95668115193886) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964805) (lf 17181081620) (lf 48933166964805) (lf 48933166964805)) (lf 6912794663)) (node (node (lf 79724190736521) (lf 1008901980485607470) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308936883) (lf 7896026217641687826484) (lf 16308936883) (lf 16308936883)) (node (lf 12249124496039062568972) (lf 15570698344) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7986667575)) (node (node (lf 6715326495144419672198) (lf 6346391609265000529936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772813337) (lf 15570526312) (lf 31339772813337) (lf 31339772813337)) (node (lf 1761367) (lf 1107982276497424422) (lf 1761367) (lf 1761367)) (lf 3195173))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369412773) (lf 6715326497336932417564) (lf 15369412773) (lf 15369412773)) (node (lf 175926223028280) (lf 8707538819708075819020) (lf 175926223028280) (lf 175926223028280)) (node (lf 141302345441489) (lf 140753864687704) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 112709673787531) (lf 864780749122306076) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304812916909) (lf 7896125284738862252062) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933703852041) (lf 1099005862360186900) (lf 48933703852041) (lf 48933703852041)) (lf 7449976939)) (node (node (lf 14161207443) (lf 1008913531129298998) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 7527136373262611120182) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707854109071898132620) (lf 108864805060676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 25502253116)) (node (node (lf 48932092846089) (lf 8264925050528321617936) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115288703129) (lf 8559919828922833928200) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804116164807) (lf 140753059053672) (lf 135804116164807) (lf 135804116164807)) (lf 3391797))) (node (node (node (lf 11208351879) (lf 3473789) (lf 11208351879) (lf 11208351879)) (node (lf 12416508069) (lf 8264925057125391384604) (lf 12416508069) (lf 12416508069)) (node (lf 614467) (lf 1153040261258608652) (lf 614467) (lf 614467)) (lf 1892547)) (node (node (lf 7527046280383705464964) (lf 819744752982736926) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142328850567594852366) (lf 7379517379178834346028) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912455598217) (lf 1107982275423682582) (lf 114912455598217) (lf 114912455598217)) (lf 1067481769849749676)) (node (node (lf 99516339626117) (lf 13423370312) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772698647) (lf 112163071557696) (lf 31339772698647) (lf 31339772698647)) (node (lf 130855441318030) (lf 118761215164496) (lf 130855441318030) (lf 130855441318030)) (lf 3195139)) (node (node (lf 972878684850667668) (lf 117657408552976) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548443) (lf 101164197019656) (lf 1548443) (lf 1548443)) (node (lf 53332287348761) (lf 1108019661100728376) (lf 53332287348761) (lf 53332287348761)) (lf 3408193)))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (node (lf 8117414155484147122316) (lf 7895981166252251250712) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 7674728314962298044424) (lf 12953559213) (lf 12953559213)) (node (lf 778323) (lf 1099008064604700740) (lf 778323) (lf 778323))) (node (node (lf 9731907717) (lf 702645109250031640) (lf 9731907717) (lf 9731907717)) (node (lf 1044936280432230564) (lf 123155772080156) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1630279) (lf 1153040261392826382) (lf 1630279) (lf 1630279)) (lf 15906676933)) (node (node (lf 11745222791) (lf 1008900880973791267) (lf 11745222791) (lf 11745222791)) (node (lf 11879702673) (lf 8264961095818015064110) (lf 11879702673) (lf 11879702673)) (node (lf 1925323) (lf 108862791794726) (lf 1925323) (lf 1925323)) (lf 16309182643)) (node (node (lf 100615985504407) (lf 6715299469142098378768) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968418983) (lf 1044920335768289302) (lf 135801968418983) (lf 135801968418983)) (node (lf 942163) (lf 135255903092846) (lf 942163) (lf 942163)) (lf 3391773))) (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (node (lf 1400995) (lf 8265006119719660945432) (lf 1400995) (lf 1400995)) (node (lf 1581247) (lf 1153035862943596552) (lf 1581247) (lf 1581247)) (node (lf 6510338135) (lf 8707836094666878156880) (lf 6510338135) (lf 6510338135))) (node (node (lf 1155085) (lf 963853888912908312) (lf 1155085) (lf 1155085)) (node (lf 59927477723173) (lf 8264952079822667284510) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874311) (lf 972874286468104212) (lf 57729796874311) (lf 57729796874311)) (lf 15638257831)) (node (node (lf 114910844559501) (lf 864790095440904244) (lf 114910844559501) (lf 114910844559501)) (node (lf 8929043885775664726162) (lf 7896071253637961613364) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886871693) (lf 16510222454) (lf 130305886871693) (lf 130305886871693)) (lf 16577781943)) (node (node (lf 7896026205551489900678) (lf 7084261372214724771856) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655833) (lf 1999003) (lf 3825655833) (lf 3825655833)) (node (lf 65426780905495) (lf 140749837828152) (lf 65426780905495) (lf 65426780905495)) (lf 3211559))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 7895918118056491204636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171377) (lf 101164465455116) (lf 106115557171377) (lf 106115557171377)) (node (lf 140752589652176) (lf 1108019664321953896) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 86321394720901) (lf 918820090991370268) (lf 86321394720901) (lf 86321394720901)) (node (lf 6936768500368374268044) (lf 117658348077086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614661) (lf 91269531746326) (lf 114912455614661) (lf 114912455614661)) (lf 16040943787)) (node (node (lf 15944596496403) (lf 918839882200670272) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702591025317) (lf 8265042165009354391606) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027415695) (lf 129755526299716) (lf 14027415695) (lf 14027415695)) (lf 17249001711)) (node (node (lf 84122774184073) (lf 8264952072126085890064) (lf 84122774184073) (lf 84122774184073)) (node (lf 516157) (lf 81372987424776) (lf 516157) (lf 516157)) (node (lf 1108004270019068102) (lf 7969876246530466807864) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3359031))) (node (node (node (lf 13356032135) (lf 684626312694005776) (lf 13356032135) (lf 13356032135)) (node (lf 11879637129) (lf 7527082315773431414812) (lf 11879637129) (lf 11879637129)) (node (lf 1663171) (lf 90169483231246) (lf 1663171) (lf 1663171)) (lf 1925283)) (node (node (lf 1171471) (lf 918823944785068062) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 8265006130714777223212) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668971721) (lf 1153035863883120662) (lf 128107668971721) (lf 128107668971721)) (lf 1957999)) (node (node (lf 810731505810817156) (lf 1008918473160097859) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424633258023) (lf 112163608428616) (lf 65424633258023) (lf 65424633258023)) (node (lf 53331750395921) (lf 135253889826896) (lf 53331750395921) (lf 53331750395921)) (lf 3449251)) (node (node (lf 237595) (lf 6420169582758764707864) (lf 237595) (lf 237595)) (node (lf 1466539) (lf 118756383326216) (lf 1466539) (lf 1466539)) (node (lf 794713) (lf 8560181070686570725444) (lf 794713) (lf 794713)) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (node (lf 10551960982613777399830) (lf 7084333434206809341976) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12684992669) (lf 1098986070345285640) (lf 12684992669) (lf 12684992669)) (node (lf 1558297153620230170) (lf 8707800060372300988486) (lf 1558297153620230170) (lf 1558297153620230170))) (node (node (lf 10268844169) (lf 774702703288090648) (lf 10268844169) (lf 10268844169)) (node (lf 1044936280432214152) (lf 8264916051025648255006) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 98531217821732469624815622) (lf 11812372500) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15369543845)) (node (node (lf 9346855575561) (lf 11543085091) (lf 9346855575561) (lf 9346855575561)) (node (lf 106114751766673) (lf 8265006131814288850990) (lf 106114751766673) (lf 106114751766673)) (node (lf 59928551710789) (lf 130853024677926) (lf 59928551710789) (lf 59928551710789)) (lf 16443654324)) (node (node (lf 118209782161559) (lf 5829873768000938803216) (lf 118209782161559) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 12349300792) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309182611) (lf 828759099465728036) (lf 16309182611) (lf 16309182611)) (lf 3522845))) (node (node (node (lf 11074084997) (lf 3162467) (lf 11074084997) (lf 11074084997)) (node (lf 10773348927599370608674) (lf 109961363914776) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819226783) (lf 1153040260990173192) (lf 12819226783) (lf 12819226783)) (node (lf 53332690018385) (lf 1099005866386718800) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 24740152582149) (lf 13087473688) (lf 24740152582149) (lf 24740152582149)) (node (lf 97318390292645) (lf 100066161770526) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259986953) (lf 7305793440084505690132) (lf 57729259986953) (lf 57729259986953)) (lf 16577781959)) (node (node (lf 936845489248256140) (lf 963869287243235380) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 33538930286629) (lf 109963242962996) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510062301325) (lf 114361557975096) (lf 121510062301325) (lf 121510062301325)) (lf 7986815033)) (node (node (lf 31337759301653) (lf 6641602564839673528336) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543129) (lf 2097307) (lf 4362543129) (lf 4362543129)) (node (lf 103367511405016791359471638) (lf 972886382975057990) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326247))) (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (node (lf 10847144907794593103878) (lf 6715389547731715719196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 869299194305118384) (lf 129751768203276) (lf 869299194305118384) (lf 869299194305118384)) (lf 106994141370981130044981282)) (node (node (lf 112710479126669) (lf 10469269532) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709974640019669132) (lf 8264925065921484406828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013063) (lf 114359276273686) (lf 119311039013063) (lf 119311039013063)) (lf 59930564993069)) (node (node (lf 3556974613) (lf 1008911876090257472) (lf 3556974613) (lf 3556974613)) (node (lf 9002857885867424759972) (lf 112162400469046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16040681671) (lf 17181474884) (lf 16040681671) (lf 16040681671)) (lf 17181884654)) (node (node (lf 119307280507017) (lf 8264961079325340647440) (lf 119307280507017) (lf 119307280507017)) (node (lf 516147) (lf 1098959682065825800) (lf 516147) (lf 516147)) (node (lf 1108003719927611542) (lf 8560226100085774745656) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3522871))) (node (node (node (lf 9739988966106397196292) (lf 774708755769425936) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637733513) (lf 7084369465202851627036) (lf 15637733513) (lf 15637733513)) (node (lf 6778593349) (lf 107761669537806) (lf 6778593349) (lf 6778593349)) (lf 1876069)) (node (node (lf 96216999387275) (lf 1008893184392585246) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971407) (lf 112161729380396) (lf 131403384971407) (lf 131403384971407)) (node (lf 7969930299079227113608) (lf 11812503588) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1958123)) (node (node (lf 30238650343447) (lf 13691805772) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407855638) (lf 117661435084876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206733) (lf 130856380121176) (lf 15101206733) (lf 15101206733)) (lf 3178761)) (node (node (lf 1269907) (lf 8264843990133075312664) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 16375676936) (lf 1548349) (lf 1548349)) (node (lf 729113) (lf 7969930296323065118788) (lf 729113) (lf 729113)) (lf 3162439))))) (node (node (node (node (node (lf 1138821) (lf 3457353) (lf 1138821) (lf 1138821)) (node (lf 1279055281468424212) (lf 7084261376612771282968) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4094074925) (lf 1062946278210371592) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509721) (lf 8560262135479863541828) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 9740205143287027277828) (lf 864770297789153296) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15637880997) (lf 7896071240443822080028) (lf 15637880997) (lf 15637880997)) (node (lf 112713432342661) (lf 129751902421006) (lf 112713432342661) (lf 112713432342661)) (lf 7315693605)) (node (node (lf 10671497359) (lf 810742501865848876) (lf 10671497359) (lf 10671497359)) (node (lf 8781505959783715651726) (lf 7084360467899201519662) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663051) (lf 129753378816036) (lf 1663051) (lf 1663051)) (lf 1990771)) (node (node (lf 47832447049751) (lf 15033172003) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957911) (lf 10403020812) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556937) (lf 16376463464) (lf 123709085556937) (lf 123709085556937)) (lf 3408145))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1409359877) (lf 1409359877)) (node (lf 104464276209814) (lf 7379508360984463310872) (lf 104464276209814) (lf 104464276209814)) (node (lf 4362592287) (lf 8707754990291166740488) (lf 4362592287) (lf 4362592287)) (node (lf 1728667) (lf 1098997069622476870) (lf 1728667) (lf 1728667))) (node (node (lf 1006739467) (lf 819738699561877528) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 7527055295275178770462) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 129752305074196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449927751)) (node (node (lf 1225023080250851340) (lf 819750800632234030) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 7717953587) (lf 123156980039726) (lf 7717953587) (lf 7717953587)) (node (lf 59928551661581) (lf 13288996934) (lf 59928551661581) (lf 59928551661581)) (lf 7986896951)) (node (node (lf 118208171532423) (lf 7379400270195359711248) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 13959913552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 186922882973716) (lf 828759099599945766) (lf 186922882973716) (lf 186922882973716)) (lf 3490079))) (node (node (node (lf 11074183301) (lf 3309929) (lf 11074183301) (lf 11074183301)) (node (lf 11611185285) (lf 6346391615862070296604) (lf 11611185285) (lf 11611185285)) (node (lf 1441187619047702584) (lf 1099009160089813000) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709890961617) (lf 1153049062452035672) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 81000834017446539126980612) (lf 810733699330375708) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 105563719991326) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166948361) (lf 8560226080294565445652) (lf 48933166948361) (lf 48933166948361)) (lf 15638257865)) (node (node (lf 12013707411) (lf 13087703092) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 117659824472116) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854109071898132676) (lf 16376070200) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 206716105588792)) (node (node (lf 31337759285257) (lf 6715398548333900709904) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719513) (lf 76974940848136) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804250415303) (lf 134154915545176) (lf 135804250415303) (lf 135804250415303)) (lf 3408175))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 100617059360903) (lf 6715398554930970476572) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620096901296) (lf 8707691942095406694412) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1876131)) (node (node (lf 112711552966797) (lf 774706001822973982) (lf 112711552966797) (lf 112711552966797)) (node (lf 11142112669538808283150) (lf 8264952087519248678956) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595147913) (lf 17181098006) (lf 128106595147913) (lf 128106595147913)) (lf 130307497500845)) (node (node (lf 86321931657349) (lf 918844280247222339) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 109964048269376) (lf 1499191) (lf 1499191)) (node (lf 114362766901390) (lf 16376184902) (lf 114362766901390) (lf 114362766901390)) (lf 17248813248)) (node (node (lf 119309428007049) (lf 8265042144118633463824) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564861) (lf 90169080578056) (lf 1564861) (lf 1564861)) (node (lf 5973401625) (lf 8707908139066776682552) (lf 5973401625) (lf 5973401625)) (lf 3522875)))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1138823) (lf 1138823)) (node (lf 990878240020267148) (lf 6641602569237720039448) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499757) (lf 8560117987306438590472) (lf 499757) (lf 499757)) (node (lf 123159866687640) (lf 8707908145663846449220) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 10268778631) (lf 1008913528579162128) (lf 10268778631) (lf 10268778631)) (node (lf 15637815433) (lf 7896125283639350624284) (lf 15637815433) (lf 15637815433)) (node (lf 8412634141899923931268) (lf 134152230912014) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638241477)) (node (node (lf 11745222795) (lf 864785690951942188) (lf 11745222795) (lf 11745222795)) (node (lf 106114751783085) (lf 98967723868206) (lf 106114751783085) (lf 106114751783085)) (node (lf 1679563) (lf 11812519974) (lf 1679563) (lf 1679563)) (lf 16443662515)) (node (node (lf 100615582834835) (lf 5829855753602429288464) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669479) (lf 1044920335634071572) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008921229187940496) (lf 135255768875116) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3277079))) (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (node (lf 319523) (lf 7527091320773662916632) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 8560226073697495678984) (lf 12953575607) (lf 12953575607)) (node (lf 15101304989) (lf 1153051260267364422) (lf 15101304989) (lf 15101304989))) (node (node (lf 13624254603) (lf 918823944382414872) (lf 13624254603) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 7084360459103108497438) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259987013) (lf 882802293920530452) (lf 57729259987013) (lf 57729259987013)) (lf 16040927463)) (node (node (lf 97316511015053) (lf 1008913530592428078) (lf 97316511015053) (lf 97316511015053)) (node (lf 12282388627) (lf 8264961099116549947444) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082885) (lf 15839133804) (lf 114912724082885) (lf 114912724082885)) (lf 16577880279)) (node (node (lf 7895918115861830975622) (lf 6420178585559972954128) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655861) (lf 15838576667) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254343) (lf 1099008062591434790) (lf 65426915254343) (lf 65426915254343)) (lf 3227941))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (node (lf 15369281669) (lf 7084261378811794538524) (lf 15369281669) (lf 15369281669)) (node (lf 175926223011896) (lf 90169349013516) (lf 175926223011896) (lf 175926223011896)) (node (lf 1153045214430691536) (lf 1153056759033544792) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 95118293049483) (lf 864776894858919964) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304007577741) (lf 8265060166213724373022) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874249) (lf 1153049057888632852) (lf 57729796874249) (lf 57729796874249)) (lf 7449960523)) (node (node (lf 14161436819) (lf 12215148598) (lf 14161436819) (lf 14161436819)) (node (lf 103916265447573) (lf 7896071254737473241142) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707854109071898083468) (lf 114362363281476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3113020)) (node (node (lf 10330573028832560988180) (lf 95667175669776) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416622745) (lf 8707493781512778776584) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 134156257722476) (lf 118211661586583) (lf 118211661586583)) (lf 3424565))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (node (lf 11208532105) (lf 95667980976156) (lf 11208532105) (lf 11208532105)) (node (lf 680003) (lf 1099008060846604300) (lf 680003) (lf 680003)) (lf 1892515)) (node (node (lf 7527046286980976582794) (lf 819741998096760862) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11142328850567594819598) (lf 8264961094718503436332) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107668906181) (lf 7674674279463350894614) (lf 128107668906181) (lf 128107668906181)) (lf 130307833036972)) (node (node (lf 6641530511650192507012) (lf 963882481382768716) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424767508519) (lf 8265105220901695832128) (lf 65424767508519) (lf 65424767508519)) (node (lf 1712209) (lf 127557308317776) (lf 1712209) (lf 1712209)) (lf 3219847)) (node (node (lf 7969822186296669536392) (lf 123154966773776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564851) (lf 107761266884616) (lf 1564851) (lf 1564851)) (node (lf 5973401673) (lf 140753864425528) (lf 5973401673) (lf 5973401673)) (lf 3440961)))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 1204363) (lf 1204363)) (node (lf 1302559) (lf 8264916047727113371672) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 7969876220142187741192) (lf 12953559197) (lf 12953559197)) (node (lf 778315) (lf 1153051260133146692) (lf 778315) (lf 778315))) (node (node (lf 110510650499205) (lf 734173610880778264) (lf 110510650499205) (lf 110510650499205)) (node (lf 1044931881714614408) (lf 6715389548831227346974) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12027736550504451858498) (lf 1099008060980822030) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 15906676901)) (node (node (lf 11745353871) (lf 1008900885470511148) (lf 11745353871) (lf 11745353871)) (node (lf 106114751783057) (lf 100067235512366) (lf 106114751783057) (lf 106114751783057)) (node (lf 1663115) (lf 114360350015526) (lf 1663115) (lf 1663115)) (lf 1108019665060905138)) (node (node (lf 118208171548823) (lf 7084234350616960499728) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015642742935) (lf 11007123492) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839151123) (lf 16510779510) (lf 5839151123) (lf 5839151123)) (lf 3440925))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 1466531) (lf 105563317338136) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 8560262102494514708488) (lf 12819292335) (lf 12819292335)) (node (lf 6510338079) (lf 1098997070293565520) (lf 6510338079) (lf 6510338079))) (node (node (lf 24740152582155) (lf 1008913529116033048) (lf 24740152582155) (lf 24740152582155)) (node (lf 59926403915789) (lf 98966650126366) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 1044931880506163220) (lf 44535120453641) (lf 44535120453641)) (lf 16577847527)) (node (node (lf 114910844559497) (lf 864790088998453300) (lf 114910844559497) (lf 114910844559497)) (node (lf 1482805) (lf 8265006135112823734324) (lf 1482805) (lf 1482805)) (node (lf 121510062301381) (lf 2097328) (lf 121510062301381) (lf 121510062301381)) (lf 16577650871)) (node (node (lf 7896026205551422750854) (lf 7526983229984559317008) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953542169) (lf 16509747227) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038939215151174) (lf 1044942877501489220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227943))) (node (node (node (lf 4764803079) (lf 3375481) (lf 4764803079) (lf 4764803079)) (node (lf 1368103) (lf 8264852999531353325596) (lf 1368103) (lf 1368103)) (node (lf 141300197728441) (lf 107761535320076) (lf 141300197728441) (lf 141300197728441)) (node (lf 140752589619408) (lf 140753864818792) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 95117487743109) (lf 963859940924637212) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709976289488486564) (lf 123155906297886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119310502125765) (lf 11812388886) (lf 119310502125765) (lf 119310502125765)) (lf 1071986469458493610)) (node (node (lf 3556941843) (lf 963875884313002048) (lf 3556941843) (lf 3556941843)) (node (lf 134702859460757) (lf 109963377180726) (lf 134702859460757) (lf 134702859460757)) (node (lf 16040730823) (lf 130855037943876) (lf 16040730823) (lf 16040730823)) (lf 17249001663)) (node (node (lf 101715094462613) (lf 98965710602256) (lf 101715094462613) (lf 101715094462613)) (node (lf 499763) (lf 7305577260705321746440) (lf 499763) (lf 499763)) (node (lf 972895731106496662) (lf 8707746009480191049784) (lf 972895731106496662) (lf 972895731106496662)) (lf 3408183))) (node (node (node (lf 1122313) (lf 702640711203520528) (lf 1122313) (lf 1122313)) (node (lf 15637815463) (lf 7896017197248293535772) (lf 15637815463) (lf 15637815463)) (node (lf 1728707) (lf 91268994875406) (lf 1728707) (lf 1728707)) (lf 1990851)) (node (node (lf 25840603766799) (lf 918821190502998046) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403519221903) (lf 105564659515436) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311039013001) (lf 1153040261929697302) (lf 119311039013001) (lf 119311039013001)) (lf 201218077835366)) (node (node (lf 810733704834072708) (lf 1008918479804039244) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424633159703) (lf 8265105225299742343240) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750363153) (lf 17181573200) (lf 53331750363153) (lf 53331750363153)) (lf 3514795)) (node (node (lf 253979) (lf 6641530511643681980440) (lf 253979) (lf 253979)) (node (lf 1466523) (lf 127552476479496) (lf 1466523) (lf 1466523)) (node (lf 6510288921) (lf 8707755023276515573828) (lf 6510288921) (lf 6510288921)) (lf 3195205)))) (node (node (node (node (lf 1597587) (lf 3539285) (lf 1597587) (lf 1597587)) (node (lf 10551960982613777399822) (lf 7895990173451506008088) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 864795044384964764) (lf 1153029265873731592) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1810643) (lf 1098992671575900230) (lf 1810643) (lf 1810643))) (node (node (lf 110511187435657) (lf 783715955561054232) (lf 110511187435657) (lf 110511187435657)) (node (lf 1400875) (lf 94568603549726) (lf 1400875) (lf 1400875)) (node (lf 14430052551) (lf 101165002326036) (lf 14430052551) (lf 14430052551)) (lf 9003074085041038983332)) (node (node (lf 44531361898509) (lf 11544059948) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953460881) (lf 105564793733166) (lf 12953460881) (lf 12953460881)) (node (lf 42336231399437) (lf 16375922726) (lf 42336231399437) (lf 42336231399437)) (lf 134706416615604)) (node (node (lf 100615985488019) (lf 6346382602065745772560) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 13153894427) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1089988771729391762) (lf 134152231092260) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3359007))) (node (node (node (lf 13221568645) (lf 3228003) (lf 13221568645) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 112160387203096) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564847) (lf 8707908112678497615880) (lf 1564847) (lf 1564847)) (node (lf 1585320401457315920) (lf 1153049061915164752) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 24740957921293) (lf 734173611149213724) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292621) (lf 7379562407478526738462) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933703852101) (lf 8560172037099036901396) (lf 48933703852101) (lf 48933703852101)) (lf 16577781927)) (node (node (lf 936845489248256136) (lf 1008905283517022260) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 31339638464533) (lf 7896125296833490157620) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306960629957) (lf 118759604551736) (lf 130306960629957) (lf 130306960629957)) (lf 7986683961)) (node (node (lf 48929945346069) (lf 7084324422609508073488) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719541) (lf 134153573195844) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038939215052822) (lf 1062958375522631750) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3375405))) (node (node (node (lf 4764917767) (lf 3539321) (lf 4764917767) (lf 4764917767)) (node (lf 10847144912192639614982) (lf 7084324429206577840156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9445602264933595545776) (lf 16375709708) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1892581)) (node (node (lf 112711552868493) (lf 10940022812) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 95669054717996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035271) (lf 118757322850326) (lf 128107132035271) (lf 128107132035271)) (lf 7315693645)) (node (node (lf 3557007381) (lf 1008913531800387648) (lf 3557007381) (lf 3557007381)) (node (lf 9002857885867424759956) (lf 117659958689846) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 13624729743) (lf 114362497499206) (lf 13624729743) (lf 13624729743)) (lf 17181884606)) (node (node (lf 119309428007063) (lf 100065222246416) (lf 119309428007063) (lf 119309428007063)) (node (lf 516139) (lf 1153002877594271752) (lf 516139) (lf 516139)) (node (lf 1777753) (lf 8707800052675719594040) (lf 1777753) (lf 1777753)) (lf 3359035))) (node (node (node (lf 79791760533807327459983364) (lf 774698305241579536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416589989) (lf 7379517370382741323804) (lf 12416589989) (lf 12416589989)) (node (lf 6778626117) (lf 108861181181966) (lf 6778626117) (lf 6778626117)) (lf 7315726437)) (node (node (lf 9731956875) (lf 10940039198) (lf 9731956875) (lf 9731956875)) (node (lf 131403384938639) (lf 8265105209906579554348) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560226109437932765320) (lf 101166076067876) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040943791)) (node (node (lf 47830836387863) (lf 1008923975214694486) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104703966975552176150) (lf 123158993305676) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14027432081) (lf 16376332376) (lf 14027432081) (lf 14027432081)) (lf 3211529)) (node (node (lf 1269899) (lf 85772107743256) (lf 1269899) (lf 1269899)) (node (lf 4362575925) (lf 135249057988616) (lf 4362575925) (lf 4362575925)) (node (lf 6510288969) (lf 8560226106682844512324) (lf 6510288969) (lf 6510288969)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p28064 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x71c0e68ca2836306d400881b09f23109c31b8f249f1f143c2b34721828a05ba38ec7210cc61c72379c01701a23a12377c6f30cc21bba7c6c65309ee19527c5c0c31e561b8c15d886d0f8321443e04f8985420bb27c3c69d04a93e1605580e884530fb41f382289f0704340104269887210f41344f81886e0e727bfc145035d21263f488489efb1a54763423f845a00bc15b823e9ef707ec2198e69044e3de60a281749eef02ac08c4f75815603b27a2c3e51e8a219274ec1fb1d3a18aa7b9c2331ee31afc1344f6f8c5a1942790c4311e413db63288f6b8c4215927b4c4710c5a124a3f3c3e50fea1f9a3ecc85d0fb13d9e238869909253d9616b82df054e03aa772c43d1dc9084e0fc82129ec702ac0754f618ac218aa7afc235054e008240cc05710313d76218845c8ed71df43b587fd09353d6e009867a9c971ab424dc46b0935122e238848a9bdb37b43a08e4a9eb311ac030849c9eaf11c401f84929eab0ca41fd4f53809205c27a8c2330d7619ea7a7c7b30ef93d360a685c50b3d3d2e0318f349e7f02043d6c7ad10c7218c3bf4f398f66210a40cc46b09360204409c7fd10c21df23b7c2a5060118a62d1853590d60fe642e881886ab11c4278803f09210b3633d87110c550b2631d876685831a4c37482c10a7e150c37582b10a320b343aa8f390ca21c8438c866b06aa0b241fc85348af308b40178683048514d619b863b174e2ee45c38b97045a00bc11d87ad175a1dbc39e8813173a15e414584cf17050fe627786ca86ab0fe474f42cd8a863ce41fc8767082a10d434987211dd210541aa845b05a90b0634986e90dd61d6429a86291e7e0b3416083fb0e1f1c3c38c4f49877a0ed45a94f4787ca1fac7a2c8730fbd3cfe34986e90a6a1d642878f3e9e8720c43204f4190d6216e3a387758eea216a79fc5490c5a3cfc3b3448388d2120a24bc46b092d1c3643087fc8c53188c31485488a8b08b411f45358d261ba437582cf0a6a15145cd870c9e7f39a439047af88d21a0426084828f0b1e143d74f3d9a5634b439d8d349e77143c2a44f398d2614c429f870d8e321c343154f37867e1a0c01982409e6b0a9405881189e6705140b840f388821d82077c0ef000e03ca798c575024d39fe21c8e7e9e4b3c943204f2f8e6e1d7a796c1f7085605f410e4f13884a3c4a795c40f1e531b8c3a84f278c863c9622587f1906e20e43f84f2383f6089a790c2a5061e0c1a78fc7651e3b10d43b04f1b8c7207dc0bf821b08cf16ec0bcc8250f4505ce0b9800902f1119623383e708c93c66024848c8edb000c3b7876c9e170c3c759479190ba1e4268bc43f0ec53456347848a85e7014c02a805700a2013c68b8c7f19b6349c68a82f304ee358c78586bf1ad21cf41398d3a9e1709dc6b1823304e609a469d839b0e7a35a277fc683047d345e091805300a2345c66e855918e5345e091805500a2013c77f8d291902345c17982771dc209cc6b7839b1a7a1cf46ba4eff8246015402b8051009e3b9c78586c11dfe09cc2ac8277190a320c3a08c7a9dff11cc77f4f1786620fea78ac329073d3c4e202844a9e2301240ba4f0f802e06ba786c14503653c2e2ac8c769e1314dc3154f078d2a14fc2494f058aa2173c3154f038d3a012c2474f0190c61eb277fc5c909ba129a059c1ff01651ea6316850f0afa15223bcc7a90c861de441d4eef802e06da3cfceef0f3d3bf617c83fa9df709a435d86bf0ec53be611982689def052c0d64ef5828a06b2779c5870ca139863178e609de30a9418683069ddf21cc4174eed8ab6158c6af4eeb87a21054774c31908b93b9e6948c790ab2349a772c1fb022e08a2768c1f91da13b8e38287609dc308cc36082688f0b21543c24edf96fe1d945b64ecf83f23b3a76ec70b0e313b6e31685488fa71de43e94ed990c61fda410c87310413b5e3ca88309dab219c4184ed3904221cc43248258eea2092768c6311d9f105c1094ecd8626117a3fcc7f9105a1ec2731c6311cc53b2e3fb886310893b26205874e9d8f1b443754ec586263aba761c2a506053b0635886ca9d7f0a94373824905ad3af6346871b0cd61b2a75dcd471afe1d046c34eb98eee21ba75bc0b50db20b6a75ac8671d613ace20a845c9d6310243a74eaf87a21172756c3cd1ccd3aae1fa830a9d53038c1094ea7846a08dc1fd42db854a0b6a3bdc77b0faa0df2752c4231d053a8e3f6879590d21e52750ce89088d3a7e122841905a93a760a682268f9b21a43e64e9b88ea11dc3154e998bca3a5e2c985a69d2b164c2dd4e9381ca094416e4e9186523a3e152841907f5081e0fa82069d1b054c0e74e8b888e1d363a68e8990ce1fb2743c41b02d20842742c213041e106c0ba4e83864a0df2740c3c903e139fe0fd8195044d39f634c84909cf71eac3d9c8610f6539e607b8c788fe71de43f9483d8ed620f432e4e778792023c0cc81f08f9321443e447c590e61f1273ac145004139ce0fd82289ce3092c14c486790d2219a737c1f7084e112c10f8e6d8fd639ae439879e8f4f20e43d34e698796399e209845c9ccb197442188611079398e0fc80e71cc310741094e5f884a1e6e20181f5089602fc3f882090eef1ddc3cd4787824e1e544348786889f19c433481fb044e065c0ca8738842307e4108444d889e0f542264e5d814607ca1d8c3b10846113272dc5150ac9) (ReplayFast.packedGroup 6 0x135c246469d8d3a012c249505f885e3ab236ac6d5055d41760158082a0b705141a98174a0b313a47e050578b92135c4284849804a1a8409188490101415634e804b1f81414e2a890518b8218aa814c0452051413e1728fce9f4f1a847d3482d8d1e13ac416504d809239f2416c0451059412e26c8fc0a093157c31550478d1a1b2a822c68909053fb63448fec8d4f1a9c01281231031144628886d6a0870ca41d050418d5209727a7c6a900aa048417280811e9e097281fc4831d961b1281ec035067e090281dc05d06da097a81cc41905b540de0c88150a06b403c3d550338d5e1b2a01ec03d05b140c601f848ca05f3c041d78240a05b3c04120502b82d2106c3188210a05314ec2465027806e1a0c36288451db23c0424185450a320ac47cd50258a76163a7f1c0371fc609027e7c6a504b90cee3bf877d1e021ecc120854504ba097c203833b054210a43b487d706f9153e02a8fce8a97152c310854e85ff0bfc35d8ef8869705141a58f7ea04700840cf81189f673ecc75f4189828606f40c446d3878e1172161c2c30da6405a810c6410fc620c280fc32906b54076156867aa03719a437450198daa405e05682aea02b180c2f58a42a02710cc73947af8a421eba808c43b07f50e1e1c381b29f7f01747df4fa79f4e126a807c70d1c9540360a287bd06ce06ca75fc0311d7d402e01f90098d1e123a803c417042140161958150a0070cbc0a850018c62083a7ffc6951fbd3bee01f80691df53ff6034876c9ff71a3c7e04ff98872088a289c51301653fc63b887ba9fdb148c2414fb39d963e2e34086c49dff1ae42534efb894e197c7e04ebf8a461eba754c6250acd3a96064802090a705144298f7e9d0b18bc20d821290e718bc10748699fda1942430c4411ce521760d78853836610e473948518d82129a3b6c6b3094d03e607c876c908301847d9483f83f23a1241cc40f1f150b0636882c0906f08cc77d482d88e23fc2415c22d1dfd08660fb8218843f07dc10f48298c623aa211ec22d0479090e1168242847708b411d4241845a0902104c1f50411080e0fa8202840b07d4102482787563a92110c1f7044108760fb821c843707dc10d4259845e096224ec46b09390976117825c84b708bc12d47f5861a3afa3eec7f50fb91e763fa879c8f171fd43c5481d907220da408c83910391fa641c88108ee71fa43b947838fd21e0a286c82d0a191dc64168770900320b4400480f90a2203a403c851100d1e2642887888f9f21743e747e390d21f8a3b4c8690ed1202e434880a8fcb21cc3f247d590e61f52001c86100051c2642987088cbb210432e4809907e197230ec82b0c391f96413861c8fc720a430e450d901214321f2c7e307c91f863f283e48ed31f841f240038ed2000a3b8c77100051dce3b980029f4b1a4c7d24ff78ce21baa7fac62f0ca13e660398f989f6f01847db43a588e60e92134c23304d13e1e1188f86847f1a1c11f4f4d88ee3d32725c0611c953c662388f189e1710c47854f0788e23c1a68ac4711a2939860fc8e6082a307f40a842af846a0aba106c1f90419083e0fc820e842b07e410a425584620952246c4710919124e2388492894f11cc2534335846e0cd22cfc4770b3d08960fd8224844707ec1114ff388221d3a247c471091d3f2635e8fc89e5f10ec7974ee180ea3b82781c4711e053fc629d848e9fdf0634010434b81f6008216fc34b07f50b6616c83eb05bd3fb631085689fd70b4c1fd4fe989ca11cc2e383a49fcf1b443744fe58c42159a7d4c6951f513a4621b8e909fc70cdc0ba4fe1870a0fea7efc50f0a993ce679c86c49fbb1b4472d4fa79f4e1b127edc50f0ac91bce31886f2902f21a440b4fd99d4611127ebc1490c553f5611782e504b9097e117825e9f7f08bc3528fbe8ed71a8c3b54f7180e208cc1cd8f709fa71a4c76e4fd18d46126a7e7c0270392020a087c10f004121263c188490d893f363828d169f9718b442a4f9780e63e5a7e4c47300e6174c253478f80ba1e3a42ac50f0c55212e42a884a9f6b1a3c7da449188e2011424847df90e61f7c1f247fd8d661ff27e3c68b0109126623584989f8b078c01d80a49f5f10d473447bd80c23edc7d787bc9f87105416a4fc188e212423c6c8610f193efe1b6825e9f7b18942ea4fa988e201147d4434f869e0d1c1fd4fb180ae3ec40414227844e3dda7cbc6b308e6138c7cb4fbb8cda19bc0104fa98a86123a3fec68f1f750e662e6862a872b3ea43fe4087872a0e641fd40858da21bb2000c0850002021a7ddc4d90d953c360eb8f0c9f6b11c47da48639f461ba23fbc8630fed3ee610581769f6b01247da4fb7845e1ab412f4fb589de12427d9c46b045e1ab412f849d06ce16b439c4fb18f063ebe3f488031c953eb623586ab0b5e12727d5c4411e453ea6430877d01050b2e16582bf07f5213e167854301d917162e2862a8df31ef436687e9109e1be27d3c70d10853e963758fa38ce21c627d0c613093e183a7cfc69906a939f62388e7c9f3b020c3c0c82d0f010e9635e8069094d0e8e1d183ef07493e6e01c812d1ee93cde1168f369f3319dc3358f978b92129a426c009000a06b23dcc005035d1e3e1178143037a0db412f818b0f7221343c743658b0a19421b0c36507d20d827cac49f0ba93b8e21f8ee29f2710ec3af41b5836a327c0e48d3e836b)) (q (ReplayFast.packedGroup 6 0x143c2be8568a39310f408b8222a38f1af42e684a69fff3ffc2a450c3883a430a8e2c0db2121470e3b38ee2a3831d9c07951bf8c6a19028dec3bd08993fe60d48ff8a1a30ca420c90d088cf119c10e51bb8c7205fc10e51b9820e39ca83dc43720f546de220875ea36b065421c839ca3670fd41f4824505ad46c6202874ea35f143c2be854ca35b08243ce88710e9d46ae20882090ea71e744388752a34346842b451a9809243228d3c631042546963bc821ea347030410451a19eee01bc2b2425580860b4412a453f8a1e18ac29b8568893b14c429f862a870300ac35185fd01061df438685e509390dfe1c083dd06fd3f3e02a8fce9fc73c047f1519f8092124a431c69310c546765c3811d171145ae0398fc922d545d634a9174a33701847d3516b8b9245aa79ccf3904b946662bd8f8ea32f2e845d584ad17491fe634487f89f3b02940f382948ff300dc3fc4f5b806e1a242a24015802a3d6a3fcc4830ff215123c6c78d038e3e743d8503d8dd20394375478d8d1240f20c5c7ab0f1a062a8c9c695008a464a8cac15d0481464e2a18492a2e31a0424144d589aa45c28bbc04922ed0e9e39b83a6a30b1a5424549d383fa07fc8c247ad8f5a3cda4dec9bd018a274a8c0c699230139ee73d8544893712c424d4f3f9e7e1512000c1c1000146460248176a31f19fc362518d88063e428c5c4110ea1462673684489093133c34188488d4f12dc35351878a3e1f92839c1c30b6241ca8c2c6650cce00828c1c73707414606274848a8ddb1a2c37687858cd21b2a063c785018d45fe2bd86caa25b011c896517d8d2a45f28bac4e922e945f629c8084893b015c24e517b86b205da7a8c6d11ea145e62c18140a2ef07f40fc8170a2e31a548b851758a72122a8b9c1fd03f617240d751718a72123a8b7c1cd01053eee0fe81ff1f7545b63578564a2d707f41f983f703f606bc0db81df073d41a6834823ea2d3014c0dd807ca2cf39ec11f50698f621e04834516589061fdc04051638c6e44fa8b0c4270891457e26d84d9052d45763518818a2b705fc10d5159818a08228abc44922ab1f643f751538342069c01051518c26176a896c3592259453e1558306a29b11c423a85469ccb1c9c3a346e18dc21b74732514b887206a47915149832e3c8a8a3c439034a088a8a2d13d1dae19028a1d13d1dae190a093c645024e45063c5883aa27f087c3cfc79f0c8144f620680bf041144ee6ff8c2f0962386a732ce650d8944e68288566a26f170c31551358b26179c2d3513382d20d82898c40121d544be2bf8f3aa25b1a6c12a512b894a15b2184c705060b0c241f88304a123106c8485129a14e3caa893c60706c9449613083a2a20b1cdc882512387721d1a843d08721c9448685c87eca23f219c7f9511d8c5e3a1a88dc0dd041d446618382730615442621a87652211445e05a820ca22b0bfc09f5113854220e2888c59b02a13b162188ec4a21f12947c7510d8afa1942885c61f0bb143063178417042210d43b290c108c1442620983cd08c1441e7e48851073d437e86f886aa20b06741d051038a2e02ca880c431062e1172848c16904193ca620690910f3a21c479450ff8c5e0d9287ec1490e22167a844c62f211243da836c71320d943ee2098460a1f33d047f950f78eca195287ac62f2159080e7948eb9040543ce1f583e707d209841818755073d0d0619283af068143c620b8460a1df1f0c3bb8202a1db17d431f481181ba3b423e8c5fd0e8d1f2e0a985a68c370d0c3e587d10fbe204430d85a6a1d70a8415d50e98a1e151a873c09d079e07ca872c5e50e8d438e2c985e50b75438685087eca1bf0fe42d350dd82f616ea866c5172199436e1338f808da710bc36950d990e23fca86bc3c508b9435619283af2169433e2c58f6e81af035c86750d3854a0c440848705087e0c1a868c24506b5433e0658020a19b03fc05950cb8636091414950c98d2a3f02750cea10e9d1f4e3e9881ea18f09941ce50c58e8e421c3a750c38c5e39841088041019e058401050c183ca194a85fc325216b102c85a50bd8c5e084285bc41d216d42ee3ce881ea173219c3a750b78c5e420a85ac3430f9e21ac3a750b3848a0d7284bc415061e425a858c4a30cf542be2c28656a15b161432a50ab8c0e194a854c6070ca1429e437881d0c7d423621e908ca14b17ac32250a382b2081a850c8671d91427e1b183f505ad42761f882d688c710d43b28462a1370fe42d15099862e425e2188462a12b18bc8035093864a1f7a848c407018a423e0af8202a11b0414739508b87a20c7c23250898eca10d43178417042604d423150878eea21aa842c86b0eea1d22295c86d101e14aa841c0db0425420616a907f85521ba2733c42f077e399a83eca9f018a296283dc261060141e63178ecea0ef18bc1094f31818603dc10f8f3120eb1e243d2507380aa12ec3568083102612727fec4e71ff941c6346868f1c2939d60358e74a0df1ab412e506d828e0cd217fc06d05fd41ae34180290efe1df478087b3105609047e7840705423ee2834c08305e600027dcc6a500aa3f3c12f832508521f8617687c90fc1196e2778fc0831301047dc81771d4e3a9207cc77d0f1a1ecc3bf822f20760db40a1865b04b203e40c4502589d240927f1c6891fc53ee60208fb8a0cf208c2db50658a82418e022848ca0c3) (ReplayFast.packedGroup 6 0x1d8a562c49f0ac9257e92492d10832257c7f7826508ba2c7408d8e790832492422e914b16de39fc51a860f0be234aa4afc2451fde106422e8b1d12be0a7435a8ef900da01c411192e092bf106422e8b51048a3fbc58e895b12be046c0338c85146a485c562921f01ee05f463992ad0359485e79192b7048a106495692cf242e39ca95bc245083200ec01c92b6a42f454c7af9216990b3fbc03392c704fa3b8420c845d16a22c7408d809901462d9496f8ac5243e03dc63f8c8b190a31ec1b884b918e6077464152e198f203dc5624fef883211744ad895f048a0a4c14a92e116a20ca41cf839d21660d6c35892ad00ca1c2c346803b004219ec0ff8feea5c3106422e92e1146a0ed469152e380720292970c41908ba2c7412282930236026404792df1cf32b1490f8e78a5bf256c4af923898ef03dc63b52dd800e046296dc8651fe54b662cf862aa5af0cac1fd52d59fe621bc3bb91d0a4733c8c91c8e72a5a71064128816d06b54b46924831916e54b3e03281b2a59b10d42304f3580d63cd2965c00903654b2618c8e68a58f019c7b9524988864922863c1a5218d4b161de8d228f0b1a2c3c286e8a587101475052c1887a3a3a95fc0e105a93a562f38e94a57b06a41d052bb82fa0df295cc3c11a454ade74f83f506b54ad62928750a567039c3188fdea5633aa42eb52afa55a06ca91fc441247d4ab6195814506b54aae39b876295f7468c89e8afaa3b310648ec835aa47306347c142ad855a48e2917d22f0bad1b5e28a86fd0dad4aa624f84fca54f03dc1b952a58f4249a2951d25523454a86200929f8c7239ba86ec72321b94a7605f8c52a537092c1ad529984960d8294bc153040d4a563918fcca52703dc737529184c246d2947c16b06b54a3620191a2925f0f3c497528b83be3c8a941c7671a6d24be8e1892ea4cb127c2b5524d857208e41b0521b846e48da8e4c1972391470621f91c105ee39ca8ebc17b074140e64338795233e1d4405a86d92071045e38281169fdf0aa41fd437383ee39ac3e283730fbd3bc60c98fee925f24bc2028e7f249924be49791d720563bc28ebc4052436112c3f6892f0f2a475c93252439f0639ca8ebc11b064236d63b383b31b6924be921892f15564a22497c43b065210640fd91b5032a4a0c75383fb04ae089437a82a701ea044c122835b23ae058c0b5892f004149169228b26a467039c9194a5794ae03dc5365289880a4902943d255040d475e21282ef23ae3c4a8f5c44123d54a1688f87ed08954a0e20c843b065207ec8fb81951d4e1cc4112824521660d6c0b1816b1f06199438c5281953a44f452b527f95ba44f45365265a4ca2bba93ec2251f07044c7c1527b9cda087293cc245052949de19187dea4eb49245b95273885a087a5b5d02b16d5043e08a810ea4e307f41958e8ea4df104486c820687070b9c1f1838282231d9c8db410b8222042a936c25102d60d82862c5fd218949ae3078d3ea4d303dc21691eea4cf1f043cc5265a27a2a02931cf77000a3dd2930c71906b9497e3f98f12a4bb1c641af525b82ca05b4010525983f2143c318922d0ac9495e1fa8302a4ab3a8c22552539cda112a928c427077a46248dd524f9cda087a924d1c3249149369208aab884a109c555524ba2a63c8a924cb27248f47f4789524581ee2b5a921c405243649068fe844aa47f20dc0368e72a47b167c42a51ed8c6247b291dc3f507d60d72085c10b004126364c4898d0cf53bc65bf91e71605045e21f81171de148e628a86d6a46f0cac010437385ce0dcc10c5235a27a43663ce90d88ea7103c3a9913ca46718c410a51f58e6a47d2918c165004148be3128564a45b345c31586bd0e22173439c522b808a141280ecea7203a0fea914c0431f09486e212921aa44f084c10880411ee9489689e8ea30899488e1228296a443314c694811f18f1487e79a8f771d3d487643887f30899486e2118b14a433048c629521781563a7a90ac32d07f5484e0c38218a423198c32f8738a41f47641b1520d87f63a9c154867aa41701c441b520984a60b62903c0170365481638c8d98a4070c8469b520181620aba8ffc44d23fb1fb48fdc86723610d161a283faa3f31bd48fbc4410ec50d4e1a982d88e071c0c33d51f58e6219ea3f4c6e30fd114461548510a3e715ec2a551f18fe611228f7c639043d47b62bd8fdea3d703d473951e982fa08628f3c4051e5620e443883df0fe6112a8f2c43907f5478e3e09130a3c305ec0f651df830e477631c821ca37b1fcc8de51db8dea0ba28ecc3f505b91fa606182ba8f871fa43e151d78f8a1faa8eac41b042146be122829c81f3127c2ed405d80ba03e2798c42d1e610e062578380a33712d48cd518f8d4a463a745c4051d1545be02a916ea0d300bc8344fa7896a3e9a7d9c4c11f651bce00386f29fff143c7ff449b80ae126a882c43b2209456e31c915aa2d3009c8b450a38812428a859c4192165153e268854ea09f01548274fed805e3fb21c3c14b070d213e022884e8a1b11b42865159881a45628cfc411041145ce31691aea08b00dc822506f80c241ba841c07322e541c63459070a0af10748414ded80e6415a6f2cded0e7a1cec6f2482983f220a212ac69704a9402e34c919e90a313cc805407580ea21427c3c04b1f0d474e2199148a3a3056c8e7c411040d47361308f80a397))) (q (q (ReplayFast.packedGroup 6 0x4cc62198f2286870ffc1a1532f81c6083a996c2cf06414b9e7c192e700414cae35e82cca6531c746cc532782ba44d295dc325075a4aea033c65f0d2e019a34dc69b00cd4a969528568a64b0eb41a14d919b2249fe93f8b02a64707e475386311052143c74e8f84a2ab1c14985437b864a108c933915506f54c461239310a5e7102497953218912152a413c3ab104d4c7e20492c723454c760ac816f19394c6e00c80130231439639690e4a6330eb41be53178e3a34ca98ac6d905b1424e2149092a62719ec8fa87010ec54c4607282d4a61f1c542cd8334a61b0cc41cf530b861a098421b8ec289c31384052459d8b3a1c5a984c33307f54c1e00b80eaa60b057485a53038806112a86bc42f21ad4c0624f8502a547100c95152ffa5de3ae476452f1846208cc14a43e387c60c8c97852fd807203aa757c4331d5d4bee39b8fcca5f303cc17b8860a5ef056464e52ab88764aaa97ac42f078a117a7f8c15f06850bee130907b060a0fd417d406180c23fc48375257843605ec89291cd0eaa495a4bbc9770f2d4bce75a87ed0772112236ac32f23990bf617e86d4a5e30e7c12b82e885df109c22542eb85de0f7c17552c78f3a21c47585157a58e3ac2413d157104d4bbe204815f040d4bb60af90b49d6f10443ca88671d6d477e21591de9d6f467c75b8750a5971e5410352c790de1ddc85152c58032002c07552bd808601041ad52a7a51e4b2c07652a58ada127c2c7529b88020aea901c3cf24054a660028170a52f0d7c023835ca51f003c00280eca503092c94740bba50202ea948c5fd0bf228ea940c3cb250202ee3b38ee301754a0605d843f08260c4c22e52598e0a496293fc6e316fd49de1418360a4cf108c222524d8d221a341b05245893e4ac2334c6710cd21ce23eec7dd10bd1afe35f873885f71d5417d839e8e071bfc38152438cd21baa918c1a5033e0082881c0ef2205480e1949290a3cb0104021836092bf0c8494140bb92be046c05d8321250602ee1e580ba8dab02c436a51838f2a44f251aca350be22dba863c59b0c5542c620d907582da4a6a7c2ce9b24852456200844a8177245405d87669d471e8c4bbc791039d02ee05d81f9083610d4753891508862c9c7c282a110723a8c4bb8fef1dbe397e20d81f90c6240ac41486f31cbd3a8e7c28b270542103c21a8ad7248a3a8c6824f8592be2c0a330c6610e313a8e21681f71cd64a9c3ef926904322d841918b8102f6460a72fd23123a936860a991349b3b15a42b58515216125de0fc8e9b0c6225da683c37505cd3416432874e95ff183c66f491592be245457f4b6b86b61a6c1af4aff8236480a57dc439073d298621c90c6942f0ca48f2492f90722daa48ac0bb08364b323dfc40f0e9d019e14a829d00ce3be23ccc6e31b21049683a8124817702ec54a42b982d64a6205dc0bb24fe397c05d8443122902ee5b9927f082602ec3cc80bf05420ae4194892e8f33104c05d87bf06521e623dfc95f0f7e285c05d8b61076a351a52bc06b03591e66536835e85730a8405f840d03ea44f43c987990f820ae411c8b6106ba10a493b491b8d6a3be248bc0451f091efe4af87bf246a2bd23dfc1f50176104c5938917081a0a8453087bf06460ca41508b6108521f7a48bc95f086a104c22e8b270176246c48b8a6d06c20d7c11c824b05020ca40f4923915de10a40bd8ad714ae086488f87a094db054c93747bf817e10343c987bf252e4932530c0bf125f10341ae835f0472499c94b40bb81762a523a6c74d0895245608d895f06422bd449792c5142d0e0e2258ea325bd02ee05d895f14da48d457a840307051fee744844a8ee73ddc0028f848707109494243699d123fca1a4c32925790a8e290904481772a5405d923512be4b5450b41838e5a164c2f281870b7502ee6d0895f082602ec2198a6d23a6298457f84111fe607d4432886b10de21c43e287d50eea1ddc94b919f15f602d473f8f231ce62bbc0bd80f50e5a10a41c181830fce0da4872418392be245c48d81fb053e0fec1a49239013201340f984870c1902ee4af8a6d1b3a36844af8a61153a02ec1949105250102ee4af8a9d085a03dc208891512320cdc5778ff310ca21ac436886f1cd60dcc1fc87890eee086410f82a3040e4a5c8cf817b0306050c30a80bb0ee6000c3fd87ab047607a40f68fa500ee0a0414785df1a0e04a468287af0b4536764af8a6d082610d456b8d9d065244146d0928192be298457f911f254936764af8a6d15ae36746d0d2351529367621680f712be0cdc5308919122a2bbc2088ff310ca21bc73583730eee086414f82a3040e467c0c181430176000c5cd87ab07f608ec1a4870f1b3a1a341b8829d052a4b1c6d05267a4ce0ae293fc95f14db29b486c927e94af295c07b9281153a10443cc80bf05421f0415c46b18d5e1ac242dc85b0fdd4bae2c78d76a5d31cb4233c5930c72119a973c19304494b9624f85d6a5c3100c96fc15b040d436e0cc90daa5a310cc23052cf87de118295bc0cf016549d620891a292bf257c21a9274a43f14742d1495fa43e470c4af52ad8e0a0c2a90fc3cb243d49262578c20a073104481c521f9e16257a90bc3290739257e9688d370ece0f2c4af4fef9e4601ac7394e79883205b4070820c990b1ffc780824298e7343c63c82e51a612d4629a874a963b143c2b646b18d62) (ReplayFast.packedGroup 6 0x3400f88b70c7922ce23984770c8a190c85286030c6e25cc459936f11f122de7f9874390de20742fa8644803f007c91584710c962e8474d463d801a25b400d8583003f199433b84710e32380a006c00d003d09c63248e9a803f199433b871908e23562006d1ab12da447c41888590cca19dc38c863d001a4b5400f86091179007e937815325fe00342ef856f08e611c445b801f1286260427f86c30e921d0c1d487230e5a0d844a6827108763c5245bd4130c8118f6006856f0c16453496a88b2803f4bfc96a888f013e22da006c63d0ade11c423984fb09fa028c14880a10512003400dd2ff111d00362b782010ce6199400f800d0cee006c0b8871906c2453437480eb282e4bfc49d514d8c5a4532a0bd1ab282d223e44780bb1285505e2389417283314946aa541788e2315a31ec63d282b4e94a08463da82618f42b7847708e6175423a8ac50eaa360aa09c635130950462fa8640a81f1044a06c79510ce4ad48cf51ab8a4614848d5540b8c9a2ef43238e9aa29b11d4238914d0a921b6405a91aaa8131684937522b88e235727f0c03924550e2e1c58fe0a80f047403e540580a2048426780808d0b014c3424f3f80ae00a479f54038d061b12342c0290382020a018c68500614ffe9ff8d791ada12d46b04cdba806336c2d98d68a80716c42d78ce4a80332a42d08d58a7ff4ffc6b784b91abd4ffe26584b31ac54ff606f869c8907015479c405b80b63f42018c03109054fee351849aa7f3015c01381c701054fde02981c120b94fd601587aea0b7011c82d53f380860b1c995c12f1ee945ee239932a8097012c8bd53f1804a048c04044838a4e120a82ec4c920b94fbe3ce9274a7db191c82853eb8dc627aa9f4c41704193ce63528f38a7cf056c4bb92de9e4f109c31b8f26a34b18dc8d252678766499a9f2c15b239e3b5c90953e380c602929f0c02901013d663568f58a76b00dc1214b7596ea27a42b889ea96eb15dc2ba8b7488bf104c9da845ea533004494c53df8c061912925c43324954f760be842b26f543b62c086508a3b17d42c9863521da20bc418881710ce168c3a7874b07b614743f253db887a2184791818d02154f6622487f10c894f5e3808564a7ab4ec485252138c6a17ac32050dfa1be3b220c1c63903050e0602b83808de707e437946ff8856484a36ac3c90da90ae61e782b88b3b0ccc2ce42ad8dfe0ab219dc03306750d2e035834aa04701ac811510780e6441a9e2c40327894c260fe9308a7a717249dd53d1a79a03c260bcc17098230da9e7c35d209a0d6a9e6c01702e14f2e2b4851701e14f26007800501e14f1e8ac8aeaa78b3f64104503782c640da9e1c0f726b14f0675c8f2aa77f109c8dd49cb9e5626fa4d7c9cb135d49ce07b9272a77b402c91d53bb80e6129a9dcc00f000a03a2907d20f09194e7e9ce8c17273e30da9dbc65f094d4ed61f783e706b94ece32293b18fe211329d7c017001203b262cc52718b14eb60a48170a74308c49d0448589fe11c4242867a9ebb104c7ae4a8b8aea15dc54553ab80f607429d4c4c91bf9285e0fd8a16a74f496c10853a5a23e20c29d1c40304114e769ce8e070962388a9d0c23505ad4e7e2578c22a73b12f42648df2a3cb47947ba4ecb9f163b2c8b850378b3640da7d1c19d242d3c0e781848b1e321a641b046f18d263e8c378539b849601241b053998bee178451952d9881e4dca907c04b241d0cae195832d25b10d7e20d921b06be0d74118925aa72f10148b053959ee217529c9c17b26f54e46216937aa71f08c41198298a6ff08c49bf538d8182291a06cc0d900414e2e194843b073940de1959036a71317ac52a479f8c6e1e7c10d49cb938e477c4e55387800e001408c5385a3ee11047e48f22a41b106490653838b321cbc2ec538187ce1d8a9bfc23305254df670c8e33097a30b284fc419213d4c361f783e706c5320621d8731261931266248c8118b204745f94c81823e04845e34c49990231240918bd0a6f718dc3cf821ca6f3030c05f8a52869b109c9274345869a0d12808c32920214dde9088edca6eb05ac0b18f82a41f10640228049241d4dce85c8830a43334a490c8beaa6e3129c335859ea27f44fc4ec536f832e18242eb536d81ee24a242dc85b08994dae20d81f9246f3a9c91b83faa6d317243065279879e49e29b3c637084e10147935365880a3e429b1c66b0cbe1c629b0c231046e4d828d3c0dd234d4d8633c866724c14d7e4338f2aa6bb18dc21391a4a6b7106c0fc8671240248529acc42d22c544fe31b913e8f1f1aa43c7513f885644fa9abc637084e44fa9aac35f0e162daa92ec6351e4926561d9899496d72dac92e45b78c6a16da9a9c3b513b12b6e2078adaa40f003c9035351887246e29a7c10710c14d361f3875ea62b10443ca8867233e1d4405a9314a69710cc8dc506da0da0fea9a4c0bb26514cf621a90fa8f1b00ac3c652cd882e4b322a3c50f0af6151a00ad31b002a19ea96ec06325ba029252bd33d14ad4d1e3458294a57f091c95f534581c24d0e0b3820ca6830f4c6a548278846209a99fcc5317d6047463c533d802e004408c42cd9d360b3200ac0150036046299dc5571e394ce614a829301461b2a99bc3cf0496026414953358e260cd2847c409211d4cbe3188167265d1b560c786d4a1f70f2c87d5233883a48ca999c0711ded)) (q (ReplayFast.packedGroup 6 0x28c420b894f0bee51a45ae88290de6492c8df8b5ea8d3519451885f72696277c2ba8644a8cb474c5af94650bc218d47a15467a696277aa32c8670866253c7648b31205642445ae8e731e463cac0558af11cf23bc2a31c7330e5e19eaa30c5ed237d517e99894472025517631b92728e9b10143a6541b88664c8a16dc2a505b51a5e152941b06220b6e18082db0d2e0b52a2dc55b01e551662fe83bd27cd515e3b284350ebd1fa64a7876516a6101476483b910d621b443883f90f821fcc9cb8abd08823c8c7398fef229206345af8e9902a6057c54190c310e62bc475280ab13be008499792c316ba0f7c3f454559ce6003479154538b02195a751c4271d460872a28c3bd080a39b2a27c09d03e50e0e20183829fb33f6496f544d8772216a4c2c15f1309512e38086fd0cf539ee26187f69b5b00a402a8e7b04bd33a61b8836d1b590dbe676836f19d1512604d80910041459601584c300aa4592a23c0ab00820032a22ce7307ce084a816c0330d8a21140ae902ca86706eca1954439aea322c0908bfea883121c0718548a87f10143a78e89076150f62c986350b7150ee316858b0ca950e60c7819901994f6e28a86fd0ad139d68088738801b003473a53a7801a4f6a925c00d24954dd600693a686bf00341af520d801a483290dc00d24354dae0069374a46f003491b5313801a4daa92dc00d24b548c60069230a5cf00349734ef1801a3bc293ec00d262548e6006927c8e0700343814e5f801a397a6cec00d1b3947d60069238821f00340874f83801a3e0a085c00d02154076006901ca2a700348fa50c3801a430a817c00d22a50626006818881af003406b434b801a0d2a811c00d20453d7e0068f5e8cf7003433d4021801a0082151c4c305451eee352805500521eec12f902f076a020a817c683205e1dfa3ddc0550d0600a43da87bb1e021e0412083bb01054cae167932aa86f015483593e09033048440c518183be13a48c086110a6e14bc2e254358b26437aa19c02900a6020aa18cae90dc62d0aa17c68b0dd13fb601f8fc08fef3fb43fb93f0a7c301549f0542d8a763dd279cc2e500b23ce2a15c6a32805019601d806503aa0292a14c1491d3a0f9c10847358afa143c3828d1724b2472c2b287350e6e509e08a84a6a73307ec3178ff50b8a3c8a92ac42708064954104420582b608128d4c54d23523cea101c411018a080a06cc3f507d60d6a066c00d019a0362752c00d01aa3a927a8ccd917da06ec64f4a35a73228d234bc00d0d2e3d423dcc0090f7150962c18504a84716d46b054218806499a406c3f91019507e3f59160a83b0ef49d893dea8370a941888306a82f0ffc1db8448a82710ec3b0540b905e484a9b7c42f26dd50261df8f14a7ff10d43b14ec388620c3c76153c19a4236541728c8aa73b036c16a536f877e410a8c1d183106144ce1e69132a4df17ac8a252498c061902915c4170da53b362188ecca40b12d42678c12a3e7164c0ae90de917b22f485151f18a46148462e4e9b9bde396439e8e56803f0c7c1e890e080370c64870400d801a07e474d801b003d46ce18e914ca357100c8505197863246ba8a6c41508c531666a78c591ae1446e04f813ea21b219c3a54665861e1992870c41708b93c9e21393029cdb4efc736916091c7100c793400d801a238a859c4bd1829429640788348fe31fc422450a1884a112a7d7c3b3089934b63078d82974b0efc230498d8d861d224c2d2ef2176169a4c0c3b9080a3b2485a887107ba47c24bec71b1a6525ce1dc896da1c211324a6c4430ecd251e18f8fae92873a248b0493b863e0f2c232492388824522481c631223523e68d990b2917b3b5c322435d86c607941ae476fa14220c233bc5750c8519ce316910c8cdb336c66f466588621dba23bc62f0ca50bee21d82fa88eb4e7425d84d1098e37d2239c4ad09723062238c4c51849006e23985df00360034339866d0cca19dc238898d11c618c4374897d0ece1c6421a8d591b1a14843718645124620c44338ec92592251a239c01b0ce619b43328677131a17d438c8d7e84e317dc9ac401b801a006c31788e28037006c74d401f8cca19dc902401b8cca19dc38c8bb4801b11cc238800d0036007c1389197174a12ac45e427184e211d423b890311f2192431548f988e623e49ff490388ea11dc447c64b0c5509c600f84731ad6240c25688bd1b05007e00f847308e235746a68ba1096609c46a8401b801a11cc238893b11f2006c6a68d530972223c9d28644911f006c23884731a9a003449d88f91aa612f45f78d4f25fe223c09b8d24803700344a1893b095a253488f88310c8a006a4a6c00d127623e44a184af09622fdc6b781371a59250e33286770e3211cc6b3493b801a24ec23984711286353425a8d52928712ac2608d62927723e4006490388e611c46ae84ab1ad523e6254866d0cca1b2a459c4c9249118f69e09158801b003431e86650cee1c646b9463d916618f497f888f0b0625b231ec00d0c7a22f6a058ba704e235da31ec63d001a22f4a048d6d0c96360a45ec63d28122eac74d48b38c7a003445994090c8922ce45e88b312da11c4418879510ce467c8c580b50db247ca45ec63d117a20c43ca8867233e149c8c548bd801a25b432286430c6e18d42398477130a22f49b78902917b180c45e48b3801a25b49d288b28c7b) (ReplayFast.packedGroup 6 0x31e208cc861087602d41198013003a08dc1cf839d18f61cdc08e80f7035e2fb445f900111e902f633a866704624c6421d801300320464791866704620f141c891f706423b1ca2640b7823607ec98d8b9b173a46741458b8280c310dc12d821b046608d438292fb06160c0c07a83131f9a1c8c77280bf018602d400e867900c202dc17580bd117e08ac47a40bd817a18dc31c897f11ae25bc179c7350c1619ca175c01d0cf223344a9822b83f218c491e40bd869a113205bcee5112e0bac95088a880c33b9417080bd017e02dc06180b5046608ac009801d037206bc17582f322b605fc3d18cd5104a17c40bf86391e3611bc2cb80610b7d0bce77282ef917e234c47a42eb91ae234c4b7425b8436096c1e083c9078a241c44d890d07fe0bac77288e5283e39ac9df92fb12250bae10d825b078a243421d83c1120e0ffc1e4889b06ce241421284450fd61fbc3e2879105de452c48985f110c23c8c07a817b07224eac0e8876302461bd477687bd05d50bbe482811b11ca4c6c07b8c7884b7086c08d825b120a0bbc21c88e5263603dc63d42ef84b6086c5ce811b1d4e348c19084591a95096e118821b19fe08cc68886750cce08dc1b382e1086e47341cf825b0f6a3c0411f8cee84b73edc12d82591a761a941798fc91a82139c5f6421b8cea199c37583a9046608dc10d843b073d086e27c83a9046608dc38f91b511ca06e405a8231115e244c31c821b0952028c149843b073a05ec1778313121a109c1dc821d120e39ac84887eb1e4e230a177c8e5023608c4482931b01ee321c63a906917a1086e27c83a9046608dc38f91b511ca22bc48986390236086c1778905263631da177c23317320ea411b91b511ca19bc3338679086e473480e8b9702f60ff421392530439086e009866f075213e438f88af094e08cc11b91b5046a0d9c4b48437043603d4956421b875208dc27c836704661c7c8da80130cde22bc2538969239a05ec48888e5122618e4391821b0f4639ac41287eb05de3edc2f785be85df10dc333800b0f6a3c045cb82ef047e3d6c7e08d54972f0ea43338233046a243418992f120660c0a177c231172e10dc75383fd05dd25a6472811b0462241498d80f7190e31fc63a91671f6d22be11b91048e3f13e444d83a90cce19e411b82310e3e0eec483841324c11c7e44d83bd121913e61d4871f09f24fac118811b0016004c45780a528ce0adc5f388b900f625a2a33c3a90cde3634823938e915f08d411b8231127222bc1fd544d9a5e47b615b8cfc92732e5c15b8bb0915f02fc06180b5115e47b446f48d380160074a2648af91a622bc20d841712720edc4a9544d8c6220fa9f5c6750cce1baa910cb9b1d4d13e605a811b0466002c0098231085e10e421b931b06420a4c978922109f2029263cc32118f11c7e38f80bf11bd400611982370c62400410981d507ce0e7238fc0b52122199c33c871f0cea08c468482b70dd636329a6c42f082e3a9a98cccff056e33be3758d42860f0c9498c42db886e0a9418381f9083a0fec197833105b6033c0708020997737ac39f8e4899374fac4e14be399762f8c67781c7193532ee9a68bd9038232ea9a6c1bd03763032609c473182503ae007800501d54ba624f91989d07061c1d7872d08563a0a958c5e525d149ce8c4821ca37b352469f873b1a811fa632091bd10750b361668b530fd2491c58b50998afe3f7a3f4c2cd0fd2470a7f2c17f0bda4dea798c1070449088e21e810504451d36371874c9e431fcc48a4f1d8aee4f7a72fc43d28a91fa678e84771cbe28c488e87e9166108660bd82189e3b0b345a991b110d60fe42ef862f1cbe28c488e860716622d7ca268e990e46054c10887e92699397e1668b5306a746c48de8870859b0b3472f8abd21822d8431b85f506a6190496c8af0859b28c472f8abd059a18bc3188b6116ba18dc2fb86411062219c7958af106a72d8472f8abd0c6e190441888671d922cc44178e6b0e9e1d2c1ea84350db2458c07a835313be49cc58b86018e0a3c821a9c41701b60c74106835321c10b365188e5f157a0b345b086370c02277c408905716ba2bc457fc60326be1902300ce5f157a28c41668b610c022d7c0d885ed02fe2bfa300ce5f157a28c41668b611d9e18042b785750aee2d745ab850f01ce2b1457887051e622c5a300ce5f157a28c41668b610c6e4f7c41788311cd6219c9398b1708c63b24598446388620c4c73442cd8eca4b341668a31079a4ca2166d2cd082e0b345b0862f21ea277c32a858116ae01ec600828b08c50b360dc863b059a3c744ef8d770b062d5c30086131b053c7672f8abd0c6e0b349ef882f1cd649cc7718b16859b397c55e81f9129e15bc7f289df0aea2d74318850f086a3c743808ee30ebe1bf458b82cd1e623ffc0738af09fcb15bc72f8abd0c6e20445ae857116ae3f94735882f24913f9672f8abd082e426458b842d10222d7431b821f2376087407a8b5f02f6127c9588fe50bbe415c3208af126bf4d7c4185141a28204a2798c637085a3cc407b927305422d743d28e6b0f9220bc17693df0dea15bc2bb8b570a1e2b145af85ed22c551962be86549cbf397ca33524b81f6003272fc94f28be2d84925883110ce3b24598843310c21efc7f78f2315e2397c73c8b5d0aea14745af81a11f05517e20b862f20ee517c108524ba8ca)))) (q (q (q (ReplayFast.packedGroup 6 0x14e468a4483838e0a346a444519a6a0a3c5ff80290d1e0014035806f19ca35a4839865b1b010f9669a82b51b120a3c5ff828d1a920f9425484b7099a35a46c0876d0ac63ed42e485ad1b2a32ac3c78ce487cb0ad46c48d35051a35241478bff0052015418380830efa1ff48078d68860f07340e38d811f6a32aa15ac84918c20ad45ff830709963c5a183c0631a6a04bc02286a50d061b1442288431e021ecc8078d6909b602941458d491e6e40ec75142b59092318469a812f0156213c6c780450d4a1a0c07a8bb71772015401484cf0f76463c2418d49108a210c42382e11e021ecc3c0882b0482097c04182b1056a0acc19284291eea0f943b48fb90a6615043ec87ed23360c1c2228d6902f6070c0c0806f044e360422884d720a22d8a424c0f5176e3c6c5ff8055099e048c42494369e4f33bc6c04f1b9a6a0a2c6a487411e2f360476acf9f1b2d3a8e65581d519c93a262b18c8a9b673ea46c74da78aae35d26a0c5571b29348e8ba8d8e9a3f1a842608f8b108a3b643408597208a00ac6858bff1a230a0469a4cff8e823602677c28b0e823522676c7f70f1a3184675d447195533a67a08ec88367002400281b2870b0e341c281508d2f3c5c34b437b87fe0dea66ac5e1287932263189440913710ac44d4c8782be3a6263fc1fb258111ce25d8472916713044594c7b885e50220ebc1d720b5016e25a805a98f31a249da4a83859a2a0a288c6e50a210dce214837287c7015483543dd87ba0f8a63bc1fb1f090dee1d5837a98eb481c9534c53a30a483a1fbc41b26e90cae1fb832a904f0ffc4134be7887649f2033c68b00cd2ed621592ba973b0f3c94047178a1e15fc2b4433186621c5a5cccf23249621823f8c7f10c812bee11a8237086a0fea536c3cf26c125be20e939c927f0ecc96140c78e7a352a017c02f018e151249ec68922c924ce305865691c719bc33392f126fe0284365411f8806109c31b88e30896047c9274929887e0fea489c403250d2396472844c92171004949490791be44f448f42eb85d623fa07cc60501f124167a6862a910325242148928904b314c4b78413121917a62f491be8353096c46f8403104a24fc8d8886f10e220743f992132822499c49e8637126606a44744825a5fe237a1b4c0b50f51096e12d88df25aa22e212dc8df04b622041b483a907864b0c210914910490da61d4840306d24bfc2108427229223a2440c88104b6181c482800b003a241c147817703e5241e30386670cf21c6c75d49058cce19bc1198231267123961dc83b312652206119825b26c20f9c7d19149104a4a2212dcb9911be2bec1d483b307722e7412d82b1088619bc333823304624ce4190809d271e1b2c3058a6d1cb9096e5ce866f0cce08cc118933904b62414489890712161094789938b1cfe1fac0bd88e51cd6477212dc4030636314c49e8933110239fc12d929f11d12e765ce8be71769314e20c896e97cf19bc333823304620c3499c4bb58466244c483890b2716480c0bd88e5084e18e493d8f26973b2e744a2894f1122480c3cd842711fd2e763378667046608c418a9338973322e446f8b97877a2bee2019121089925fe2c9898490d31614434496f846e08c44b4ca6d06b5254e9d892129287179442d492b87662322493c3b92585249620283b91223250c76448f5884e4b0a476d1b111af3b5490948c988464b0a441c00b003203a44648883253a242a469d44d18ba23168f68c528603108c21288250602249a05ec0bd07ba4c12461c325260922be31b941086d30da422448a38be21cb43a3473583f61cd244dc18725610e9e2018fd8835310e4119823703520e9a412c427084623b23dec637249102de2f880b68f6b17f49f34301846608d421e83008f47232439688d6802719bc33382330016004c11880a50d960a5a39ac4411d4d0dbe39a87a306de33aa3d1c37719d2369a39acdb319d233b238fc2a11e891be621a86f88b7f16fc48f46f98cce19e4910841312f916fe3718978860304141804597898240fa27cc62d28c90b7633a8667046a08c496286e905b9139e1198013003a08dc0d78afb03650d7e43688710f821fcc94d83df088d0d3631790ec860719d43338e63083a1ba49d042f7813a4dfa177cf6906c90bae44880f7126109662118425124d086e2ab85da817b3b247449416816f18e40bf8ea280c3018433386790e31018600c800b017a004c08d806118be03a41af80b71a8e086c12c84372636322412d83b926da23c212dc8e901ee249212cc21b0032002c009835f016e08c46848d47176a08d411b83fb041632a419f893511d208ae213928884370064005801306be02dc1188d091a8e2ed41198235046e10e48da83fb041632a419f8935077a228a05ec6670cf20f0438d836700c20f141e480bd046608d410d843704560964382830284b30b841198d1f0cea199c146828b05ee361c5fe86eb1b261a947e786f91b1908ae1188d090236002c00c80e9046a07e411b83fb041632a401982e10466347c644830100b20a3412c8d870f6a1a0c78091951171086e08d8119864234ca05ec6670cf21c6c62f40b783f24d32030c06104b602fc061821b016a007433c8237016e02f449588c50c62143c469862b079244142cf40bd816a086c030825b017e030c08d80bd10c204641e283c9045603dc177422b8236) (ReplayFast.packedGroup 6 0x21143bf80011ab6009c6c486810d8a1a8c3508d691b2a00046ad802d17fe00ac0138d890ac6322ca028da6805b00b469a40539db23c048228f5b0a320ac4378402d805a012e13a8d20805b00b4019cd111a1500b60138d890d4a00046ad802d108a3e2a016c0011ab600dc0138d891db23c048b8882b0a320ac401686ef1b1d00b60138d890002356c34080371e0209044158ed922e234d4352822f00ee11a43d786e10a4e35d42ca83270e1204dc3c5812b13d1009e01680271a920a3469a40278ed2196c69080550002356c0158689004e1e3465580330efe1df476c8f010e1a3d6c12082b106720cf40258d7500a615647258d6880a7365c34682b10002356c82285190e1a1ecc32d8d210d1208bc2348bb71916014c0428d8f05661b742ab8d690d5a41bc7ac883d05c6164c3f3870880a734846ca93c12081012e0008d5b208a146432d8d211a6a015401587f7054631846c780411f8e4cac6ca8f4f191500ce32d8d2100aa00046ad80270f1a32ac1d4802b00ee45bc34280830102360467281b9028a3e5c6b480331aea510c676800b09ce3f8c2d687ff1eb100ce32d8d210002356c34484f5206a090419b8ebd1b2d009e0008d5b095212c46b486b3208e365a000c0271b120004016cbff051e34d2013c0011e362ffa000c0271a1600043838d88804f009c0008d890d1e0124016904b1ad100b60168d210002196c6c4402d804e00046c4868f009200b46ba84eb1f8100b60148027000236247da8d8120e61ab4672878f191601ac1f24001804e01740258d21006635a401684a900ee050c6ba81711a16014c136806d00e23524645944319ca016c409800082e3012c69080331ad21a8c014878f191601b40294143805a12a401384e90a7614e46c08c611b1e050c68590690372070c11f8ce4828714dc29d802d09d2012c6908077004e0124029826d002201c40f8883f02e1012e02581430242342a0a1c1430f02211c352802d0952500a0a1c055005a12a403b80270286342c01493e1010606e411384e91b02070c672805d047f0514024853b0a6e20fc79942279aea0ad4a2141438242012e01684a9004e35243dd8d351a16012c0a18c6103170b1c8968d968097009c3be87b31f7e33946cb8145201644b4731804a8287009402a84a927e245bc6ba84e91b01014e69a80331ad21a8c119802d0952009c5dc80531b2a1aec17a827304d635246858741005236042748d750f1e322c0a1811b02463184a23822704d23dda0a1c02922b9014e0198d6900a6360403fc7410ed501768058d9680a7015c01684e91aea3e9c353867f00b900ce0198d4904e634d2019c02d09ae33fa016c027209a365a013cd9700fe014c6b480331a92009c0168d8919563e7c5ff9055097a4fe43d68d0a80ff014c6b480331a92009c0168d89195612a42788bff00ae1142029c02709ae014c82a8d0a80a7009c0298ed517fd014e02980331a9200b46c4807f1a4209743dd407f806635246558077005a362479b87b10f02009c26b8bb91bda01d467285c10d0a45a403f811b2886155c2a893ed0a7e163a029c0331a92009c69a802d1b1232ac35186a50d4235a46908d9509ae09ac6f6807504ea0bd46858ce50b5a2ffc7708f3700a606ec0a18367031500ce69a802d1b12196469a83071b2e0cec0228c610242342c12f827f17fe01540138cab177200cc9f894331aea46046724033805a362465580330efe3c04415823f05623e946c7433b8242342c0168d8904be09fc5ff8055195600cc0138bb7067631846cb86991f82135c2748d691aea1a9c3c783e327e10cee0908d0b04fe2ffc6cb802d1b1232ac01980270d32124c7e0853b09ae35d46b482b50f1e322a13fced5004d097e0908d0b1a6a09741458bfe84bb12a40168d8904ae015425e84cf1ad235d413f80450aae318419d87ab0f66097c12e433b804e08fc691427f89aa363c13f82b72052318213fc02d1b1232ac019825710561eac3d9825d0aae097e2ac93c0824309fc69a40279a6a120c6a4836d005a362469a84831a9219646c0812117fe32ac0138bb70d06206469080550a9e0cec3bf877d02f63c043d981eb0482097c19b836707a6116c6cd48199a6a120c3b5c2731a9119663528306890700b467f8d8888a31dac9fc436d84fe342a183c2731a4104866c08d35005a33bc6c4407f899e15646ba407d897a50aa02ec48318c100b669a845119560db403f802d1aea322c090802700a20a3414182771a92342c6908307067e01f43bf805d1e0233941208f970cb235a43c7c4b7103100b6416828d18c23524016828f17fe0c1c14182771a160cfc3c7407f80fe11461478bfe80ff36041b68c8b195601dc028802703920a3414182771a9207cc685833f0f1e35d4a2184cd00fe11443bf8d691e02136412089990d0e36cc09d478f9a42322c028882d18c2501c3bf877d1e021ecc11d8241047e0ac432c8d8f04ba45f49e0445180a201fc3be870d1c9609dc690436d86da01b469084510ed10db61b687699a161c1e1418d3486db32ac1b68d210cb709dc69a4483a326363a1b6c36d1ad215641f28d7486db34d41478bff006608b43478bb908d61ab41f28d75105a13ac630855b1b2a120c7d884bb1b020a346a4865b1b1e1a1c15b823f0d9a36b43d5883d06da1c1c672855509163d34784465b89d6)) (q (ReplayFast.packedGroup 6 0x2c63b410f8016043a0d4c00b1f05042e005810a82df002c8a94137801640ba06bc00b01ad00de00590c28043002c1a5401d8016408a00cc00b0cf500560058020802708341f38f228017199c33a8015046a00641188037002625bc375800b01ba05ba005c019006e04dc317800b003a20fa009c1370c5e07e400a86750cce007433c801306061bac69785bf0b0e009c91e416f8b7e34ba09bc13702dd00de33380190cf200dc38d80151a65018631790a88033005437c88df00c20064201928482df0054941406180c222a496a88cc80c3018412d88cd082205bc05a91ac82df0054118816f079e209417b88c50ea622120b7c0150cce19e44be406180c205bc466895b11e218dc0d483a907920f3c4a48935038b0c9497641a992b60054119823105260bdc051888512a215dc2ff91430c8a243498a883082df00543378667046608c499c83cf0351018600c80150cde199c119867904624ce41d483c900c2248c39c816f0001062e20185eb24b905be3d184031d41018633786791292248c4ab87390e5a000200cc18b002a018400c84230602220a00cc0150df205bc0058019121a23344a4842b11e242340e280e9253905be12c888080c305bc00a86f900c22214466800b003a238c1e483c111524c7449a416f802a0184005801d084e089c45f887911c60f241e0889702de4bdc4744227884a018439a8e7f038a227c1de80150df24ae420f41c5802a19d4333800b04620064846887d01d21bac469418b802a108433786670cf208dc5cd920d12f905c62138143877a4b0a09bc0150df104ae3018f248243106c8d3408587e61d8203fd1f118ad005600a807f062a258c9238930810317d48b1407f863e005202ecc5923e2506202dc6372525014e8538ec88097178479240338832404200ac015080a1044207896311be247c731805c802b22440258989002a258c12d862f006608440a98981128a44741a988b88067096c33a86670cf208c420d841d128a1c6c3758061123e2ecc6848d8d129e0acc4728423006500564488667001619e400c80150826105c20a871b11be03a448f80bf18bd005633a866f0cce19e457d81fb07e6016c187801505d6014a02dc1f90cea199c005823100321bac074891f12722e1a025c05b12c6012c02d896300fe0c6446f889100160064074891f017e2e1c753845318c501fe46f81f500b6258c44886750cce08cc0058231003211542098415128a1bac0748061123e241c4a780bf0f260c9462e8c4f18aa3144159836b0fbd0176025897911be18f448f841505b9016e92084430c7610942138931238223fa029cb891d4d014630590ec8097105c0fc8afa806f106c5364033864a3d1a018c4050c063e42016c1c503822fd2013c6050ca100060138d890002356c01684c917fe00cc0188d49005a00046ad80271b1213046ba84af1ad204ac2628d8109922ffc01b81dd03c633946558f370f561ecc81d8d2104ea34d201bc0311a9200b425480011ab6009c6c484c11aea12bc6b4812b09922ffc03484c51b0234d413a81371a423f140528cab00123cdc3d587b3207633942e4855910b900c60138d890002356c01684c917fe0a2c69a402d8002356c0138d89006e2ffc0158d3500a235d4016877f1db245c49fa8ebf0a32363c63082cf0ddd00b60188d49004e000401b802d00a213fc6ba8d351ab62ffc0158d890d0250149fb8c8b19ca014c02a8d210466012c1358d951a161a8468f85230d8a318442294471e023cdc6554053804e00b4000803700a213fc2828bff006235246ad8d8927ee33942e4802b1aea5014645808327e206e40e38c6109ce33aa018c027000200dc0288d751a6a356c5ff802b1b1201740428053108a211c76c878122e24fd475f80810a32363c63080312885014e01380011a6a01746ad8f8b1b11014669a803717fe00b40008d5b004e3624028877d0f661c349fd8d6909ba155c2ac8d811b2a322c827807f1a41014601b8bff005a009c6c480011ab6014c26e8559093e12846c08c8b00a2168482e8cab0372070c4298ce480a700046ad803717fe009c6c48d6900ae1a8c7e88801108e3e2a025c0511d1100de69a80011ab6009c6c4868100b6363c0298d750a42012c2cb8fb3006a00dc6308cab0316342a025c0271b121a94025405b8502342c02d8d951b2e1b440008d5b0d263b1c37482b10a321fe202dc0011ab60a0468580271b121a0435080531aea3ecc630902719163ce40254053805a009c6c484f71e4d00c60008d5b004e3624340808527e64cac82e8d0b008240b4655402d805a2ffc0008d5b004e362434080311ad2014c09586c5108e1e0402d8d490e824fdc6c08d9b19ca19349b4405b8002356c0138d89005a2ffc02d8ed90286363c01591711e02048468586e31eb5050e6cb80271b1200046ad802d17fe00ac02d8ed922e21464431412b804e36243508d4080a7366c0168bff0002356c0138d890056016c76c91711aea148c63087af1b1e1464340812b1b2a1a8436288470f02501464580531a164fcc69a40538002356c0298d96825700046ad802d17fe00ac02d8ed9004e36246ba87af1b1e0b046cb40319a6a009c6c480011ab600b45ff802b00b63b648b88519070236046cb8d9b10c6363c9fa8d750c9a00c42c7813518c1021602a830680bb009c32c8d8880b7) (ReplayFast.packedGroup 6 0x1da631489408ea708fc7d54485890a22ea3a0c101228d1ce6237846d03ee4082384c46f08da1904384882f07b61f9238dc8d71d911c26237846d0fe20f8481046758c7e4294294453f82a6240a242c48509a619d429f88fc8ceb16b4269846f08da18a43078675175218d4810467589a6250426980bb269e223229fc6350a7e19022d5c4d30a6e257229fc735106113560ae85aa89a71c2426984d50cea14fc86086108a7f14fc47047038c22195a22ac46f08d6115233dc55b202516f618e8e6689a7134c29fc6750bbe19ea269c5bd0e36134c38188d50a7e50ea381c7092112134e38d87030ade134c38488890c5a43da38dc4d311261c2433a85df11c218bc80390b702a611a423785a507f221ac79589208e071c0c47087090cea177c234846f08da18bc83c9007016a054c294880d0b491c0e470897b0e12134c408889289a719d430385df0e361d0438184d30e7222c2269c6750bbe134c40d852689a71c0c3a087090cea181c2ef846908da201c40784d30a5202d4060907911291c0e3a0871b0e1219d430385df09aa11a42368967115a14e429388d110361c0c83c47418e3613544b5857312f51c6e33a85df0cf61c6a39cc4d3100a1cd640b85268e372384384862d200e054c73186750bbe11a423785a507f221ac3df89208ceb19d4384c5bd12c919d623484d50cea146438487651b06357468a848d1b1600fc2688c008e1313544b547078eca195a381c80f016a14a2350c46f08d61a8237cc6b10d951bc6430856327091bae0c391df02f216e2370c0451cf91b7609b82248b8b171433946d19dfe0ce235dd32f088208ba33ac67312f516f626a85bd0a6d0b6e20e8e61019e084407082da8c5311a423786291d9116f62fc896a88ab115483344d388d211ac03d84d28b5312342458005276d029601f806901490b06317841d1cc2033c10880e108820b0226ac5bd0b1a16a426a86750a6e17942fe88fb0d761b7233ad34f0b7b16042de466f9d620ee490e465b851a0a2c28245bd8b7a16a4337865b0cea3fd42209149112a17f429b467589aa240232dc5a90cea19bc26a86bb03f611048a491b125fe4b544389235114a22743f98f132842196a35dd1b125fe4b5443888eb11321fcca1088ef0d4f0ca41e191048cdf16a426a86d10d7616a435391b10a6e4b54438866f0fe639fca10894a8d4f1a9c2d446dd9182018444c46bb8b523fd435d46d18d4e23ea35dc8d90d4f179429b467f8c3e175a33ac4d510f616f42d485370bfa179443a888b0ca2065c30f92e48b7b16a42ef85368b5319d42d485bd0d4e19fc33d85e50bfa222c8e988748d4f16a49a586748d43115441185b88b5319fc26a86750b7a21ec234846f1fe619ec43585df0bfa0fe444c85a9013e054c0af81f3079a23aa33fc4d50cea16f4234846d0cfe21ec460862f216e3b3c40888e7016a1a2647b86859e561b8c436880f0a5919fe33a85bd056610cc8dc88768ceb16f4234846f110e163433a88cf1fea42dc2ef890f081e18a43a746758b7a221c26a88f308d211bc96a88ab0c16027c7f9886b07f216a40a985a303d6179433a45bd8b0216f44b2453988d211bc29c45bd89aa11a4237846b0eca515c391867f21ee195c31785df0c0a230446c933102f616f441088150b4519fea2b87230eca135487b86570c5a177c302867f02f63eac47b852727de207a33fc52708de11ac40a881f10421e742de927512e114e629c91d08cf711a423786291fe519e631786548ceb065c4ac465b91423a4445344858c7207dc237846d0bce1f8c24245bfa5521a3c28144859046121226ac5bf09aa19cc32d466f8bca22d232dc66f0b1a19d426a865703ee1944317865b082214fa33ac4d50b1a195c31c86510c3e188433a466f89aa160487686570c3e1884317866f0c7219d62c087650b2e2562337c1f708de11b43f287930cde238493a88928cdf2354333c4110cb516fe26a85bf28a5196e237846d0cb31f94682461d8c5a3bca2dfc5bf09aa43b4310861f0b02165c4c145bf83ee11bc23686390fca21948d84597958a1d547ca45958e6e176a2a7c0f51cdd14fe3b288ce8a73426c3cb453788d211bc31491b089bb18e426e44e78eca194a26ac1f70bbe181430584e7116a18e426a44e789ce205c2ef852788d211bc2d144e790b218142ef846908de139c31c85a307f221ac8d8895928ae1d9421a87230fa23fcc1d490f111b1139e2ef84dd83ee1356234846f08da426c30e448588de11ac0bf85b88907104c7aa40bd877202f222ac46d08de1f8a228c5f71d92437c4378615103a492220fc3b3076a0ebc512407f80de1db202ec05d00fd0fde0b082a287cb00fc2798ffa87c70c3483d436d84b63c8a1b5c33706cf1c746a3434b8a1e18c40d4833d83f250a4315433b882e506a19cc57d1f1d0c9e20e8212860f0fbc75543038afa3f6a180c30102ba057c4fd430194e6056c513400b80162e6217bc00b288d0bd6005944885d7002ca1c42e38016512a16ec00b28c50b6e0058e5e8583002ca2a42b580160b6a159c00b28bd0a8e0058ea4819b002c066400d80160032140c00b274d09fe00583f684eb002c242426980164daa12fc00b24b50976005917a84b7002c918425980164b9a11fc00b1de108de0058be6846b002c91c423380161c0a118c00b1b3908be00591f4844f))) (q (q (ReplayFast.packedGroup 6 0x1fe673f9289084a1fe241ac441045e208e20e93448cbb0344768401b87a2006a127c24f106a27b4423865d1045213e31b8ad4909318dc3d7465d882e1972423c4150cbb3b143fb450d8a1a19723b8c7710cb920f67648ae4906b470c1274787a6be190a127c78716e2093c5c089ed164a2b54416c42d01ee0202358c4110f75093e3fb882d1cfe48fc4f68835067610cc117886107a2026414d82930d6248a4127917f243120d620a8eae905b0cec4f6831910472a4c91a8b00858b0af416283fa8f0f27b45c08b71164a2df42ba878715aa1de631b877928b91e1e4f68b810aea2c948898b0110462a4c06091eb0f0d208e21988230fed20ae21a8eea9047208c117482582d207b2411c16701c24fa23fbca4306a61fda16dd0390fd9004e31782da8007004c00148098026202232ec0130cb9207e009883c8ee3004c3b8481ba512206621384251551204e20e836c8fef290c40987f6902b45cc86487a880bb017462c480da2e620343d447878f0e467a409cb710ed604a2407c3190ebd20369c390c89017418c78c8872900f3574402c64d1aa1200620d836c8ff3108c589478b8a2e4ada094c78b1dca2c94094924716e11f462128914825304a452089ed0c1e17f405d87898e3a35fa094c1291dca1e2a094c78b148610cc4f687f7082e21847d58fef01ea17d430787d11b0619146b688350f120cec2ad85590b1e47dc6b084a91ee234643d1812908b640340da47f7a5aa2a4a3f8c3cb232d1f9690a8e748fa315d49918b7c8f5f103c236478f968e428c549478b93da1e2c3c78b6f148202ec5a283b7080a2444569478f8f16470c56a89ed0f1e1ebc3e1c4050f7718dc23647af84e22c6a3c7ca33143e016e202805a823f047c92a478b97021e3c56a8a4313da0c4c3d7878b0ebe2d7a3d7c6370f5e10541878a93202a3adc7a147af948618dc58087ad15251e8e2fa87a28f5b180c8a2478f93da2b5459280f7085a1e3a3d1c60f1a550bee13082fb01ea495a3c7d01522c51e2e80a93dc8eff180c9ee427181ee09c23b7c76f0f791dae84a862f03f23c7ca2b90f70aa643f4315436d8c5e41dc108804108720db40558e72847f39e484880ab047d1da673c8e87212205a430f80cf047e3c8c1f7815104b11d7e21783c521c11ce60ae85a68e6b1fb4a1047318832091419489688e1349b48ec835b0dce1c3a375c62d0afa43da350d10d106111b6236874e8ccf0c648a645378eca3b8a236c86f103a504222ac17b26dd0dc61519342802711542fa8455002618d4236853712b20dc43334013802611540fa877e8a7314e48fb46758f2620bc432919f256a190a29cc563044911be21d8737090911b629c801308aa07d4237846d0cea408431a866723a6260a333c667120114e633a88bb0a72004a342c73726dd199e22a8637002607d433346758bea1152314c699091516e636c90988b6f10ec39887628b57109c9e24589884a4a8a269c49f0a1e15ec2b2401389a6004c4c545298ece4d22293c6310b1207e428792e9191218ac07f81030b36005226ec1f90af6143c974862b1912166c0d440e381321b54047801481a3034407180148017110400540138bea004a235c90301ba18c499781610f150f6e1d588c88027238400983da88d31cdc955855d0bb90f6e4c1845507b61374480934f08d211b47d5886108d602d4055813701c60384444868510fd11ae4308fab034206a423593e9041a106c29b8629126d11ae234846b009205b438e8e0b0b9237e226ec45509ba24021b8c37109a61d9a1b8c46b06e113762358527102e20c426e837186e23eaa26ec4d30ece19142ba833b12f50d262208737069112163b3875e88ab134c4c543e18b3606840b2900487b718dc39c4371a36e172c2e98e288027134c237846b0026236c31a837111823eac0bd85b907c2208c1ed90b886e3004c1b888cf086a07dc26988db0c6a1214237846d07c205ec0c388cb078e11543f2872310ca410c76488c687c3004c26988db0c6a1a821b8c01309a6236c31a83710dd6232c21d842708de11ac9bd86410e1205ec41783a9104216dc39183e086e3004c460801309a6236c220863508de11ac3848641075220bc41085b70b721c8c0bd837111960f8682183b9118d004e24283e1002619d426e85ab112618d4234846d0e6a25542ba863f225220c4487880b083a445c29447358c6a19048fd88308b5716ac26ec4d3131619d4449897b0c6a13749f4467582d2134c3b4816708d211bc235846d0c6a40845d48b9f20c22e8a26ec57508d211b405a86748333063c0cc82a2802712141f084dd0026054c234846f0b4a2054410816909a61da40b4816102ce054c2358cd502f61dac296c1010449004e269801312ea23f439a80d5019214b43c7895c8e6b134c234846f041a107448c86898b4614d4795452d89a611a423680b501aa032406d823f1232088c371892d0a5a1f0c89840138c6a11bc235868921221cd441185b902f6004c31488ea8d1302d406a80c901b61a2411f8f308d1311a4236868911cd1e3e11f93308f175114080c10101f600523b5c46f21be23aa1f0c4850ed61e2c31a8e6320564cbc1f08629126e1e3447543e188de11b43208629204220ec48483e11e411e36219822e8f171e2c3b546eb88de11ac375478b83ee18d43bfc46d08de40823b5c4d32056) (ReplayFast.packedGroup 6 0x11043b3848501e61ccc39782e30ab61b9499041138d66176a026c0250806452c026883110761e543f9928d24ce4284588404da2960094201804d0bea19142ba926716b9013601289230fda1e549468b97147d0096014804d004a220c41d87f3114218ec22683a910c211042fa810d02263eac09b80e5024e121c269857b0e02152c372872f0909049e3098898822704340898419206e09a400a825101ca1c22012c029004a0136441883b0fe620bc73588a10c76470c22683bd0766013435389f528ba27c2026ca4d28ba299a012c88310761fcc0148ee5089a0ea4440804d093e12a445088610bea0d2407a810d024e2244012823b0766299a11dc0f510761fcc41787c5084a112c1ec82e705da47e419b82b11f56172c09b8d6104a2403c68187ab0475013601485f5151618ec441883b0fe622842c788a5206e218407a826903520944226812711220ea405a80771e060132452c6131ad9224e92f883a910700a444188af14b1220e0148117248e29ba440c57515211d862578d6a8eb70ebc3a346aba0aa0b62351d14b0b7f0f4c20f8d4a8b2b2abc2288a068af317dc50445398c7614e22aec55d20a114e65ba92ea8a2b171c29c451383fa431a24cc03f009207aa24bc50f0aca3ffc17143db833a1652193ca0d05eb4b5452c405f8b5a125c24c86ab00be22a2121c5f7141907be28980d300290476641811d18b500a6014843b0e6e18ec24240918a0613f4347849280b70a94494402980520f6c304805b02d20c9c972861f110602441e781ee80b7016c1ed81f9083a00a44918609064e4b942cd849f0bb64cd428a857b0ade166431284a90c760ac43b382430c6e190c418886711264d7407a92a50eb60b8c1fd867d054e0bd412485f51c5230f479f8da28a2b4b942cc849f0bb64914917875b05c60fec7a585be864f17d419343db8c7600a47318b750bea1d9c44043278052248c02d863b02f6470c19389b5125626ca193d37b084e10b44e4424387b626d2014c8a50c7622c444f861309523e84193805b0bea16b43b389bb19ce1a8c6b5805f09321ffc78085790e5e00a416e82e30a2a396c3b0856d0ade108407a91a480530cdc158867d04a634341218c79005235742788c008af30cdc31d876703f20ac4242875d0bba108437e87010c3e18942cc9163003203d412991391a1a409463c8d5c864f016c452863b116217d42d683270ece26ec30f86211e5e339c6c186a318c6184c7d084a90bba35ac397805f09321ffc780857901ea4d5c89f4579866e0ac42b6856705c613d41298d8b0af23432458c8a51f5522b64ca899691570ef49a944dd8c621372453c98f287e26ca452c89f0b96016c2fa817b114e18ec4528484914f227c2e5863b02212296210937b1375227e31d85f511331d9c6c1489785ca3462401c41d04211e0e78c906304190cce19991108d473cbc453841f883e2262340c2990d3a140202dc5f500b513a67648aae80b713a444b863b0ece1a0473191c3110215d402d46818c7613a43b38e63112a18ec44044e98d02398c274441f883e229227bc1ab03460052274c63b0ece3cbc6c184e9113e2252274c61309521d9c2d68d771f4213d427484f71ad6362c6ae8c010d46125c40187830e7a4fdc454c0010b96339a453cf2f26811a0634088a18e3a18ec44ec7671b311a0644b8e630d0218ec8e1805b0aea4eca02dcb2300b62b42340c6811cc618ec3b388951103360c4408d768d0318ec73187670d023cbc16693b30aea50fc51f4681866e18ec1588767112a360c6bb86131f4213dc27a84e9048a35ac6008d8b1aba3434351849b00521a0464248978c76110449188971142227420f84850e6e22961de83b91445228644b89230e42227444fc3bd076628c244ec4410c76121444b872310b51c8620e87209133107c51683bb1651225e49184410c76121439b889716a60ed451b48979cc6110444a864510661dd431d84850e461d1a44ac57516d90f6e4d983db1361224e76489d0910710740b4903711051b9e8d889b48dcb1b9c37280188a27144c00a4891a2821912446d13b116642cc6f84889819e2222445cf1100761402228c15d08a1144e7af85129113038409b40b38c4202ca442c2a5061a2212443d0490bb9221620e92be90ff066c43f4883842a1fe606787f889c301a427048818c12163a43fc191002921f616a82d90d1641fa43dc61521bd1e2e1d688c2846b0f8473c82350352069c09b8f5f0f1521e6008800502e90496a2e80f7024921de2fa85fd1481210e48b90e8903f207c42148758022129a423c5f51a59206e22683bd14291fe607080148e7317f439c47f782ba073a388c711029a167a3d8c5f50c1e3722390c1fb07820914194901101b2298496982a702ca0052389c721193d0d0e0ae834284bb4844334825c8d7f0c941d792ec810f021c38986be8cef5174735882f0c6e19da343c6631fed0b1e31e8b00849f093c34386eb058d1a1e34382c7049e1fdc4f691090f624c7c5a347b1a5fe2cfa3c0c41506323aba343c24f058e1dac54942c7858e3b942a2cb7104562b52163c7f716e21fe440d404f8c5e06e415888231cc600dc193871d009e3664699932d058e023c6c68d0917fa1a1c01485450f621e0404184a9091a356426384c31afe19346b9424f908e110c1274847a386093c40d824f0fee)) (q (ReplayFast.packedGroup 6 0x3d407f81030076097c00686a126b228342288ab68d43177c97288ca8a570c9c31b842d0a561a84a0a89fe8d43180c240c6370ade190424093dd10623cbca078a828a5715c451e877115190de6061852a812f1d0c1bc8097004a2b7a1bcc05f012e1a8488986a1004a17d44418645105e20c441987d510ce1e443ba88cf08663c8c8a5817b123a2864166874f08520ed41eb874b0e924eac73283790dbe1b6c352881f0d89233e3bc8a9e9107220c3018a1891071914418879524ea298a350c02519361a843a1c7431e551a8601286a1132121e679589c28f3f3de4106456781864e3204bc09700be159c9a585f5063a191441888670bbb3cac54f4567919e160c69441ab961e428c53740978bea017c18f88d5012e068e10b83e11441025e46a86370c8620c443388cf00be127c2c185dd02f606ac0d1879f01ea159c28b8015012e04fa2eecf2f0e6e4aac9b785dd1106187c2cd84170426401c43c82a291ab233c46a86370c8620bc735842d234a03d410e817b0bbe160c92248d5885a233c2c184811aed234e2ef92448af317fc2bc48cf8bea233a468cd3d0e7a35ba44bcc83112e35f245ecf2b1431220e5108883117a2c3a467c05f0c76184c18f8d2a919b0c7c73448cb8ae2180c51e48c79506456457848bb935645644e1485b953e456452c43e1955a4f7458b42c98aea266a02fc2c900be216c1f081431175216e1648441117618ec24283bd0e46180c42d48c1880a11b245dc05f147d0d0e1de834286e300241b8405f8a32017a28ac5c90a2908ee204823a88d318942344825879a209226ac5fd09a9120e21784829147179c8f9439387264cca028c62f00a12206012824e89b7136c77d40a589b602921f1c2a507c51e1e1878f5c868b3c2c1528431061e2e6c20a834486bf10041af4735884e49ca36ec3b511450f862128427154d017e164805f0f0e0ef409bd2c3014f10942138aac80bf1b742ba8571059215bc31d8767026e041c1f08ff900be2a3439a8b5680bf017c05391b6826f00944e788c51385029e24f81070ace089428b85cb026e1b2405347878dba15bc16485710f0e28845068a3d084a220449f8a3091033cbc2fa84808e6b503c39a47878dba15d49a7899a85930b243c3863b08de28dc3bfcac70efe0b32164c6dd269e009419082c9112a1bbc64d8dd08f0f28dc96a8a888ee31ef4208940d106112069bd916302f603d4440447f890211fc3b846dd8f0e4d9c3c388bb0dba507450046dd8f0e22ec46084250db9230621288c0918b10943a648c18c7611bc49f8a048f0f18ec23788c10f0d230e7958aea918318dc321882f1cd628dc7968b528f0f22ec56346a18d424f7a30bc58324c914ae3c38f2b0dc6185c29548bba69e22ea45fd3c714f91b762028603077a4f62351c40124cd0f861f086a28a5b04dc79143e187c214b406a80c902021b7230dc3ad064a057430d452d87c205b42968137020202ca0b6c41b02da083245dc0250ccb0c841648d36816739cc1f880b328890a16142869e8baf3b8433285d691733b244d848b78d66175245acde51c8922c61e69316915f10bc5d248919336277c9ee89ba8feb05ec34246659dc24e521b1c247247e224414942b5986a33d40dd8cc884c71a4c1b141cb854a1fd498882630396043a133c30f0cca099c15a48a980d63bda1a2c34505a9229e38e85f51afd22960ce821a913f0fd40a88f5e9103127c44048998d3a4ef2399c71d1d75117639e8000804b009418c84150e6610d422e489180720014123883705b24d1c254421ba5561cdc10d48839d922992440c56b1d5217723ffc4fd0a06011436484928ec3019c7f34733804a0f2c18c93168d0719c481e45dd8eaa1772075c84d01d61a0a2eccf23034206a2129c3fb04a64cd42ec4683a60e06b22e1c4a322d914f601f8f6683974c2400c41b5836a2f545f681cb17e914e632f901a8953420416c435d9dc23dcc2ed4253a61e0fea11dc32502b24c920f7c4d1098a3052063d3a50c8100a63b08d8a804b047c014802513c5017e07991b70e5e0b8a014c2c9004a00a42fa8d8300be07bc0638a890c124b5451b41ef8c8a20bc73581ef28ba22dc534405f84760b2445085390952127c6b585f500be360a11eca8923a228da0f7c8b7149d049e9248ed723a1031e2bb8b66814f13ec01f8502804b0b247718024805f106474940258c760b2411e889f0bbe009479781270e6600bc07a9357127e26ca017c23d0a1e0b245de8519113e009445082b1191a029c2e185c70e5e18ac7c78b1d05c614f433e825318c600bc68640a78592227c012823d0c763cbc45081270d06182400084850eba0fbc38081ef018d00be053802e83df40dc129825105c607bc2cc84a503361772063c41906ba411c1e780c71b151a0e2ef863b0c26229c97480f526ad08f644f85df00520094450863b047a18242c78b75089619146a786a710761ccc3f99303135211ec4d3423d9142227c31d82c90a7212a47d08d6b00bf017c3ff8f01066e0ac41228d0d047a3d6c3418d5d09de362a399c423084a271a384c84d1e65112e245869918a50096012811f8c76470a026c61528210096012811f009a100c45091fd2142112c2118b9715461a9c50042e78e020b8c3729208809b3b94026823b8c76049e430810d024e039409b8faa824f21847d5810d026e) (ReplayFast.packedGroup 6 0x91447c909f07523a320d1c05f21a60ac45b840678832017c31d843500ce07e408b81a310c239e47d58fef240e003490d820d05961e8a0d1c9ed0bda18d4320882f1cd6068c4d7823d87961e1a0d1c5ed0c6a19044198775075a1b744d9411780be1692033c05f034608f408b805f034608f418c843508320f2c12283631eca019c3748761059319a48fb423d93da17b444841a3a696434c11e81a3157a060402f831d0362335a11ed34b00be08f456a42678356017c13382dd071218d42f6864110661e441f089d913a2060416443e187c2434c274438985ba27b41c483e181b610747d581b30f3d0e265a7863b158628d49ee42dd8d2e18d42f6864110621e543a1426780be1dbc35141a38bda0eb40d1423d8c6e12020d5c05f03560ca411e83e11d2231fc0fc8267049e26944da94611fca20c41ea879525bd099e7488311173508f60d5805f04ce08f416e86350bda190441889e301b617b42c9863500be18ec3078767178631b43f1851b0a3e38e4706858308950b7632189ec847b099c02f823d16e10ac62f686350c8220c440b8795105e0814158423d8bda18d432088310f2a08f2158ca69075a293a133c1ab0652106421d83bf04ce0b740fc875f25a60fec153825b056226ea16ec1ab04ce16f49f289aa818f18d406342b1875a273a133c1ab00be16f44f641ab80be06ac1588267071218d42f68641105e20c4735881705ba4c9c4e842dd85ba03d4082915b0b290e2602f84511669099e350826713da03d431a85ed0c8220bc4188e6b10ce456c08b88b8856306ac02f83890fee18d42f6864110621e543b885ed0c6a1904418879505621b142958a70871306ac20a830f1736016c78583891f991fde86989ec8f1f0eec4e8475f863a438212dc25b1f5506ae02f81ab101e1d7c3b7c5ed0c76183c3c444e98c6a17b4320883110ce13a41d6871b160d1d7e4f68b350ede4d3c56145a58c761692351c63b13da169618e87a28357017c0d586a30b4a1d7a3b8c9a5214627423afc71b13ad1d0e59c86c5a1462a222d2c1ab0bda18d4320882f10624d2c40b87950d8a29c4102c1f50b2608140ad85a48d8b18d42f6864110621a9640b93268d4727b49a58697950e455c59a41ab8d2e18d42f6864110621e540d58a5921462ada0d5c6350bda19044188795075a06aa34bc697109e492234bc8310f2a1e3a33ac6b70fc9087e155821e8c8b0ca41e082451b420d6a321c0db06360f041228e9f01b20a9c12f808b04ca432a2d2d1870b49185e45189d68af33c347914571863e1d7a295cb3915ee10641888eb689032d7c7968e6b09022a4a163c2c715250236081808c87633cac41e43ad885a3f921bcc423084e2aea1a2d3dd1699017e0a38a3f00be3b940a38ad1028e017c30193dd25f62d72184d1830c890b261d687f684db092c14e414780be3b94136814714190236046813e84db051c13682c90c6e190c4188867004a22f2136c14704da18dc295830884db017c2b8826d14790c26321883110ce22f2156c3cb1d99091e3718a9e828f051c0128247055a15d41bc8a9e855b091c0a389ba848f017c0a38025048e18dc2ba864325f61852123c1470c6e009492482439062219c43c421f886e3d52062c99d018a26b20a3c05f0612051c12182ac828f20ec3f98147048e087c1d882cc828f051c56383098c6e492410f82470c6e20bc7358f2d05990b7621b81f9083a0a9406d8696843f051c02f852b048e087c42d87950fda0b745278a470d46293216ecac728422af2156c1090e0a191430b8578843f18dc10f86410c86232c136c7050ce9087e31b882f106239ac3ca86031e5a22fc1de863727ba1904418883b0f2a1fcc9cb88be828f087c02f8317086243841e5805f043e10c418b81470dde438438e81091f9a1c1418482ad05ba19d4136827b04f21a7c8318138848f4bec02f4147882e07e418b82a501b60d1402d896f27d2051c12381748d430c5c3af46758212185a1a2c0db0689185641788311cd61e5479688c68a57434c02f4481882219d21f0c3bf0f0d087e02f90d30c060c5c10f86450f7a090e2b7857102121c149328aca843f20bc4188e6b0f2a219c7958ec9043e291c52d86371e5a399c52e421fa33e462c83e94310c6e3cb473388c6812f4214764405f812e2c8c04b8a3f043e025c02f860313d64f0c0128afd0542103c568901301ea452c3a7846d16ba18644328429076a1f7c3e28d072189087e04b8b23043e025c02f934b14164d2c21a8451119a2aca10fc21f012e28fa10fc05f012e18dc301864127ba4e444188b5d02f6219c39b936f1d922d0a04bc05f012e15bc2ba83e10562090c5ba899b1936273c3778879093e18f420782a110ca21bc4d58e6b103a105c10f89bb0866404c9138f2322962ebc2fb8f6b059a0bfc6bd84291a36172c3ef83750001090e1f0805f04862884795934b10de2ab440e87bc84870f8404b805f1e5621bc40e886d0f8221ac1fc88651cd61b8c207934b054215c42b78481043e090c32086150b46148c15d448195961ef451e421f8c6e10b410f821d0c8203d40bd88d287c3025c2ba83e1004a270a1f0c05f09022b7c510831d26962ab430187bd07c220c44338ec91cce2c3a240c09700be4d2c2b8852b0d422be450c8a9f0c0610b424046a1a69615bc18e905701b64fa430f813d0282))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ac3bd87870ed2048a3c3ca6f0ef61dfe44087218bd6031a334c72d128514ae025877a857f17ac12742b1890a1d9c334852a8097220421286350095048e44080250836110c0fd863b0c1e17d422084850ece03cc3d887010fca1c8415f82b118da0ea414593d5024630f2025c405009506ae3b381aa8ef7110c33247718d7629923b7d02b23ca424208bc1fb070e045c1fd47619d061f74872446b863e2dcc5a4831b0ede25b418a83b70ec21dc42358a448ee32c0c59387d10fda219c7f98a948edf0c5455589268a4f18c4293474383de1d0a036c06d0ad51dae0048005036d1d8618f876706361b746c841ef8ec207bc1644761897e132c2668c188ebf35ec5fc81c9194d070e6518c9903862f523a8cc2f26fa12e46104743982e30b23a0c049091d1bfe6b88d850982355236ec31b0ddd1b5e0a28f528da70004651873b194916560dc85948d8b1acc2b5439d87e20fd41e4839c8d4707b40f4809f0c191a860c785bc8d2f027c8bc4675863a1b4a32cc09d03d1190e28980cc8c2b10342d245bd813a3a021ebc3d70ef516960be83b50f6916562f888768813321c3e984088b0710ec3e2882105d2095c9c590dd1e29154e1e781e88a9f04242a740b7877a02da293c0dd0a1e15fc29391a88a9f1c1438b4179830605e437f452b83f6218422091b701e6480433a451f8212160c88d440988123fc2111d08f2176321a082c2a90dad035e1118105031a064c06b851e811b160c046451f813a0c5409c451d81ea08640f5416382c605ac00a42a7854e433228dc5930bca2612274cf1f28ae1d942ad85cb0cad12a6208840f13e511de205841113ed112e2c98658807b035c01e8140889346c476990e287c71b8c79591e310d90ec601386050c3e18842cb865686f303c409d43638b261f2a197c07f0ad1084e2ef898c82cb106c8ea81650546084a16ec31520f50b2e2c0860525510b266ff8e33098e30ba15ed39f08ea304a009ca45147e004c33386ef0eca1e6450c42af8eca515c78f81f90c5e1dac23b90f70aa644da133c6390a9d098e25483f504c5004e5228a3700260abc133822b26a2282a157ca3700260abc16482bd059628844628a188597423450642bda16e434c51089ff084a0af49798a2a857b1094194911f0fda0af2164c013084e0b243a68a188593109c20290b713fe2494515832922420af620c840508920ea41228968855f28dc4958a308027004c51f4267880a28bc21192408027266c8f38a19125628c41158a0d002628842c4881313fd004e0fd80131d2227fc51592c7251905b638e8d8c825710740fc805b065e0f8c442810e82030b74851402180ce05b431d805f001604a415e8b5c801712040b6806700be099c0058101025611040108fab10c242347f7920703664c4c08bc2cb055d04065ac943f16d1002e133820102da019c02f863b022e180c30783631506060466f81b1240e06cc430908d001604040a582c884cf019c02f8b7d057a019c0b683b100be2df431a838f169904ae2f6863504ce10141bc812a87634d2c02f806702da0d8ca30883110ce17b45ae93dd1fe6294a1b1cb590c064f741b143458e5a33a2164c44103f6105c9f483fb055e40641644267868a2b0212dc0ad01d905b6225825b0762120402f816d04cd096e12d806716d905b67d5874110c2067c151816d0201096e22583b103f2218420b848106520efc24180b120ea096a240c05f0c76183c30187888897019c568844b28c220bc73591bb07aa18d4236444b80ce017c5be42c7878a0b1a1f0c15b02ba29d21d8c0671522017c03393e525aa2a3a1c7c6030fd10e260a98e9886c74d2c566430580824f4217dc31925e90b760ac897680cf019c16e805f269e099e133824e85bb019c13380670886017c31d82dd0ece3b8c58088c516490b7612783bd21a620649614021883a036c0104267877a254a121c425282d068e1df901e80cf019c08d81a3040b15d428e41a380be093a033c06700be068c13381a300ce017c10285ed0c6a190441888671e562bda0d1c0670346090c2f6805f0c761bbc3078d7b2696326a165c2fd0591090e02f934b13d9068e0d18067048617b431a86411062219c2ee85ed0c6a190441888671fca0f544a38c9b0ea10b1e21a831305f63b32121c1a300be251c4f641ab8c76211a0d1c06700be068c0d5824304cf099c31a85ed0c8220c4433934f1395099e9a789ec8487090c03381a3035618ec8e184e88487019c0d181ab00be08165618af30c6e2bfa0d5c05f0c7606ac37785f50c1e35ec9a78c9a8357017c0d589ed0c6a17b412186408357105c0d586350bda19044188867040a0c5c880870502123f34182838f0c2a1772102c6350bda190441888670bba0eb438d8b0e8357017c42786030c8220c443383b08347019c02f82c70bda18d4320883110ce1e540d190a32862462a0d1c8671d9229ea033c05f0356099c03381a3040a093c4ec82bd8c6a17b4320882f104206043968e94840b106402f80db0efe00867d588610366008410641a38356099c033805f0346093c4d286350bda518441788310f2a205c10240d9857a03620d1c31b03450ac622081fb083246dc079866924221adc00c87e50e160af491d41a38346017c301863b0ece46dc079866924221adc00c86e9020e1c2c112817b16e218d432088330f22) (ReplayFast.packedGroup 6 0x18ec743902b0c42424493192a5004a424480c902b251e02d4377816903f20f34209863b086a1a9c41b87010dfa485400c924d049a0a648998077014614f4092858f13ca326c37f4067806a019c040800b085a17d402f88110c6e18ec8b1864126f603d4418817b0e2e4ba443386850c26024c09384a90e9d049e31b93dd024e2a0a049c31d01be4e0c17340678102002c21680670c6e17d49e186331335019e02f850f086a43ec31d81f90c621bcc315827f0b32129403385f526f6458c0bd80f522a21d548954067894a134c2bd80930e021bf417186c904e900d6040801d006a251c033432785ee07c2033cad12056009454f8a59246a26ea01ac081003a00d402f8811064d00d61938025153e009402f80670c6207e4287862b0b22103c2fa8a0d13762af43a783b510d621bc86283f90eea207439585a30b4e1d2478e80351d950bf68e28880858b1ebc4df41ab81560052094d363208d020600581ab003a020409487c30c6e505454441ab803a002c9238ac6825306ac0948121238a092e0108a42840b15fc88741ab840a06ac162824b20562c044628b7c849717d4216863704950b1631b87af15e5092e3208f25107610043f9881a840b06ac56a4129a38a04a20d5c129206e05a484880d501920a8c43f80890aa504a6090805e810318ec127802512bd002e00e8123154218dc005941514c9002e091801d154206ac10281290016105433a8b0508560c7406d809d027203d4040420582460074550863711822c1a0d5c123138a06ac56c8881040a1c8453242058246398c1028b0a8357048c00e8849154106660b4909103321962091c123128e00740058123155a04a44409213105e39ac8ef8831004a0f3488f81ab242620c440b85eb0c6e104c236824b1d2e0f54194815326f64d5422a41ab859a05a40fc83cd082610bc194922b058a407a094c01d155a18dc3d78ade8247007400581290c6e23042fa801d001604a431b86411062219c0d581690246471491988811392081458c4129954a10148d8846d10e218d43f98aa924ce04a2125ca6b1136299a094c6a71545002e587801d0016288409480210496204431b860327ba190441882fd223e11b41ea8fe526f61fd453542fda5aa299a125c811049504a60948021144104a60948aad14421ef4418911f14dd04a60948025110248cc295863502a60dc2094ca210c062ab431b863b27ba190458b882f1cd6019c09491bb07aa11b2033c1f909064aac80c8ed080170074005806684974b5452441ab9fe629a2005c1ab001628820d5c63b0ece06ac12587c31401092e0188405077a50fc23692c315463cbc31a88188357287455287bd1062219c0d580df25aa29a43a586310b7106ae0918aad00622882091caa50c6e2b6c23640678356199200ed34f024600740338b0f05fa2c7c3c0833523a6093c1258ade866b10cc75683cd082607ec73f8861005e48fc1fd8a6f02d242443b793f31f3616ea17ecb1f23a6093c31a902b282a29ba125c63524de273a033c123003a092c033934b160d019e17e934b00cd0bf69a58a1d02424b5453442fb882a0bea125c01d161e186400e8a210042104ca0d92d514dd019e50e8067163100769a782fd04960074091878116710bf600e89d70496007409182fd1672474c1278a7b0c6a49bc57442fd8882092c00e812303f639fc4308fab031a113c20b802f0e3a0fec19a93350d0e47dc19d855b28620bf4720444f95c2444c35d8b3286b71c5419a432b92360a4a17ec575168509a606080bf15c5092e00e8a2b04960074128d2d514f5092e00e8a2b003a120419d801d02462ce206cc43321c1007622091b9003900be430844124020bf422791f6803b0074220863b1246092c20c84dd079a39fc75688610ed21e34134825124da03641ad870f24221a4c8fb802f0ac20caa26ec24b0246137400e438f87860e3a26ec923049e1c843b48a888497007426e8413079a39fc430923f0f1a09a41258099173a0ae42ddc299065b0cb4926871889bb007473f89230642110431d84850ece484476e8dd2856339fc158401da69e110430c92c900390dd62c9811686e3190441888171d31045e0c0872d0b75007630c801d13360dc496a89aa803b18641b8877b03f618644308fab021a00741b884130c760dd409485ed28c24e9408b401d88260ca41df8483003a4a5c17e92010b6e198208bc861021a11047f78fab0c76045c54183b524d50dd61ba92350cd10dd61a4837515050dc6430810d08823fbc20982592646097c1b883bf09b90dd61ba8a628ef727fc3b8d235143119a696a8a628c67049c4d5432b8c660caa30cc6190357009431d81aa8c331864190863b0f4518667d58321088218ec2fa8d2b0b9612121bac2a1081e10a41da846d218a1d3c30c872310ca21c43f391f70f8a0dd48ed45f791862d321b8c43321c2104c8098f231fde043412f93e927e6407c9574259a836017a091d34f0245064e1d986688167041c8dc8f3107ce06340c982a306e202cc12c452b8bee178450f44dd88823fbc7d581b32436218420d935b022e2daa1c7c245203d0d261e08348824714ac091838f0ef62b621c7c52b024627148f38b0b071e286c91a8770871f048c29589c523ce2c2c1de838f283a489431a857714ca093c26e8b088ef70094476824e8247048c29589ce8247)) (q (ReplayFast.packedGroup 6 0x1eea200c8110245013602689f087eb021c18343dd8d6a0e8a1d8d3b925c50cc61509092862311ec34442fd8dea0f7210ec50f040a190a0ecc1d92499062e3b584988273153c091c0350042017c5218035043a008406dc71b1455035e94a8ce88197022400e8a0281030cc411b4035803e020401a83110a3d00d601a801f1056048c005801f01ae113c5578067242620c441d88670fe6036a040c01f21a6020401ac637282a00d2040c01f1056032c01a801f0246035c0058ab1157e10940c580808247013401a40cb803e434c00f882b006a032c19b8081024617a4418883b10ce1fcc35880db803e0cdc06b803504020bf48d58034819717fc01a934f01b6463459c80350bfe032a06dcac7014e249c55b40cb8c6e100201ac01f1056007c01a809d01b61074106882302c2007c065801502060c6c09c4035951200d449283b1269e491c52440358f86007c06b8a4b0762019c09180350c6a109420293891e490ec6869801e84b3105c12c41ef8bbe07ba1adc58107610c262fa9290806b16b401a42058206081216ec00b16190a9e0dc821c81130cdc0444067866e019a0a7c14f06b5048e19b81228197032c1534021837200820e5c30d03950b16205861a857b222c0ba408787ea021a06bc0d70039014e65d8d8e803f014c31b801f018e118c574405385ba2a7c00fc84909360c2415e801f05ba031c38e8ab7137617d4029824f0c1235fa029c635058a014c0a98575200e18c4568430990920b740638ab725fe296215ec2dd018e0af4565863709022cf215ec309057a18dc2bb85f325b218fa15ec0c70e3a0c242bb849b057a007c16e863b156e12140a9900727d218c4831858f1c0611ec56844858aee17cc43d80528613031c00f82dd137612144eb42bd8bea0b7406382bd081e1eec26942bd857a15dc18482dd018e146431b805314f514662bb830914b10af600f82dd018e26ac20689bb13ae057c15e44d389a62ac226ec76b03d10c9e19381f2803f17d400f42bd8c6e0af4320401f8936137421a801e8803100432044dd85ba031c26e8485009a2962175c2eb03d1137655b863714f610349b9864089a74bfc52844a9828a06da24dc0c71141121631b8481880e11b223ac3af0ec111ce0ce8e8088e318dc231c40b08d9115675a87ec889f491c00544019d6a20c20c7c18f00290e560bb81fd1fad0b761ca8e7f12463b9400e8401049e178416e82cc8813054c86f440181660e561ca8ee5003a01369778795106217d40268984872b0e548e9863b0882031c2008a710bea3b24242846f10d61c8c53e87750eb51006772897300390e56772801d269e0d1638d824e866b0f24892431d875e439216ec3af068906661928198858b1784a1a42bf9d9210a4192871e83330ebc20441878ed64f2477780f0824b3d043df40c7866e0c7400e821d00ce18d40638125030e40ac2fa86411062219c1b841878f5e291a092c337063a019c2f582bf024a0cdc18e8123085a031c0338635043a19049bd88311076061c43387f3058a05a44818199236217da162c2c50fa22a22162d1b114bd0afe19b831d00ce16b415f8337063a048c03381250c6a4f0c47682c4824b0cdc18e80670bd6049419b821d063a048c21680670c6a16b431d864126f620c40bd881706c60b72092c337063a019c09285ad057d049619b821d079a0c74091842d018e019c31a85ad0c764f0c9bd812502f605a4412833501461832063c337063a019c2f58337063a031c03342dd879a1a8a155c5eb278503f618a83cf0652098436a90db266e005407e82ab05b90dd60c383b30e690dc62ee8ad0843f0f3c20d83290daa087c86d90b100290cd60f981e90bbe4e4a18ec463023d06661e1819885fb3fcc52742e78ace4de454d42df80ae0e5424d421f83fe087a125c35705bd08f60008cdd0b6a357a10ec337011218ec8e1821d066e08f4044421d85ce008412592131062219c10e424b80be092a173c33701123b8c31d82e7066e0224189876685cf17d419b80890e0a18ec3d18d2b09a6184a171c6310de609fa15ed2cb10610ab69cf82bd08ea11cc2384275896e388a136c09504d9085667a8de3037a332200cc6c70d9200620a3c4130559032612f820c8113002c03380890192051c00e8214843b22f451f4215877e0ca420986350bea484c41788311cd6205c506842d043a05ec74b936f02a64d520a3c0c900ce002c00e8a0d085a17d49bd81871461049e8ef8e6b2815045e20988ae8193019c044800b003a0eb401085ed082618d4a308831102e1ebc08b83bf223e19141948a471d2e07e431881530192404208bd461105e208401081270bda18d42c993e5022e2932093c6350bda518441788210f5e398c1ba8a96819308545b580938ce2405a044c0670016007404483ad011228dc2f0936481132834a30883b0fe63c4c5634067810200d44a3824e806b002c01a80890cee020421a8067119a009443c8eb9117502260408035001600744a380251376444c54f4067810200d428c814705fa42447438621003a0f3403392630c764a9480c928f02d207e420984350d4e4b3441b875500024854171824d249a0a640518b750b1e234201ac081128e00d2033d03702d2424406480d5054621fc04481e8806b020401a8067003a002c049802500161ac431b882d024b1ebc4cf4093804a) (ReplayFast.packedGroup 6 0xc8479e4127a1aa0b32091cd8f0e76392208fc321267e1c743778c9b1b9d03b645a8de51bd21cfc72a40899afe02246c3405180a2035e38e889c815b1d5c39b906c81131cec000406d8e8607bc03682c90986381a036c4cf2751013e38e8dee806f4ebc07680ad04a500c6770806d1df100960b0819103d500461b18010803b002c4ea90bf13b9004601882a5003a006c127862f0c0e00dc854841d0036093c0cd801103f210fc01282528063013c00e40258336086a00ed1c30096002c4ea800b139a00c44f0401b80363b9400e911d0036087c044401d804a0074179801a803b0074063871d28621bbc6c640c7818e035c08f81930599047e06b811f0816006c3a7886b0eea0c747728ab8823f11d416640db8bca39340f28dee81af035c1dc83c906d5035e012801b1cfe2b1c205862f0b5a07e436a8261079232042cf862b0a0e032e31c81f70895016e21b8261066a0e743aa830a803b009400d85ad03f2107401b882300b6004400e4025804a031e00d84171d8902ee37180c300cf0d7c7954025a386006e00d82af004a006c05d911d160e019c1158aa08177006c157801b004a02ec033ce7f0c5e44740dc8fab10c2110491f8835031a0c8411386bb00a2008c0b386ef28621bc44398da91b7e3e6c02286ad180e019c6dc40bb8036447401280bb018e101400f8ab6818f006c88e8025167102ee00d911d004a275a043c74f0bca14d474b401b8016009400d82dd009a273200dc025003639fc7d58861247e02ec20b833b012605a484883cd047e3e6c7ba876f010e4af205dc01b088221847d585ad0176106c11f82b08177002c00d802513aa20d457391130d762d02043c32d1ce1013600580ba80370094026801b004a07e49238087082e024c8158329090642445ce825a8127002c5a4408780162bd44f08b37054224ba00dc025009a002c21d8087248e006c59b4087883a021a026c04d0113002c05d89b911362772026c00b165e226c55a4025804a01341598e7f066e06e44308441247e20d419086bb00a208bc378802302ce21cc7cd80450e3a30246d58dc11b761ab4033c4b105bd0136005804d004a39fc58a88350e5a0ebc2f2812515b901360058025066e07e473f8fab08820634026804b0676105c0338835005e49fc37783fb266a1cb46c7406780162d6c889883515dd01360058e7f13ba1cb41d790871d91012e0058528804b00940538926806310944934025804a0abc01283370e3a0464317841d0422054c01a402580162c9c005802526921d9c21a8031006a054c8038631159e006c8898a9c8063002c9a480f7006100d62c985e521bd00c63b384350036105c19b85ad03f200d401886311da22154803814f02c20fec049859e8063002c19b80310ecd00d62d681f9078e00d43188ed110aa401c0b080d10b3e0994640403580160cdc018c71d24fe3b24377886b192e0fe4931838927d10096005840b13c226e423a85931d9217944ee886d21be10bc3e0815327d2401c05a8631003649fc87589c0804310948c49268803f18e4949401d821e0072005c00b0042047a00ecfcd0e0a0fd2005c025003a002c01a8089156e0094026800b006a022401880351455002e012801d00160a9c55b800b00620132005c0250016013403380cb0096007a033c025009a002c03388812426224c00540678c6e031c00f8a0f1216264a026c02500160074010863b009a00d40448aaf144a180c1d693dd166a11bc594404d804a008402682a7167101360338635282a0132033c0250042019c440801f1449013602680211512009473180da809b0084012801d0099021e0b4838e80bf149c481404d93c62b1c58f88950ef10096228802500be0134731812280bf017c4b9802125fe27e202fc035009b0aac012c05f02460134012853f1301009676488650e36017c091840b003e00845088a330a9e008431d8087140e452c3b38bbb0049021e0fb846f0049017e00f80210c760cdc38d824f08de017a026c04d269e013400f833700420d148a5805f87a6107c1b54025943a0cc45164021804204e402f8021004a0c3c20a8fcd0e0a3b0c5cd808700b5017e06b805f024e105c06d80c700422adc30186370f7a4f744178b311cd60b1a093c05f01b6072c0638ab714f6049c57441cb818e275a06dc01f018e28aa02fc05f01af3b94010405f80be008430183bb01ad017e15580db003e017a06dc0db1cc6007c0e54251a5f649620e5c4711419036e06d81cb00bf017c1a241cb8556007a06dc0db141a036c31b833708c5036e010801f082a10d430087051d8614440e5402181b606e4010808904e2204412c825084e309c406d8451003909c612c800b01b606e404489d704e22ada12cc45101b5049e31b87ac81b7036c9a580db003a0aac12c40db84b20e842008025049e049c04480da8743049c0448a2b25fe27fa093c259024e0d8e21a801a824f0964093800b006a0aae0128344824f0964093844f006a009412782ab14b1049e01a8259089e26742168035004a093c38d89a1079a105421a9213024e17ac41889a326f6205c194817b07420d8c9aa444f806a1dfc12cc44f003e031c31d846d04b2183c453446d889e007c50c89ff246a4d2c4cd444f889e007c506444f803e031c2388a2a809b113c00f80c7009a280a231c47708d9113e00f80c708ee))) (q (q (ReplayFast.packedGroup 6 0x26ac0ac8203217e277a101c235012609644cd8247137600344d5815908660e2499894570722118420a89c30406092a12cc259046a024a12cc247137639fc4ef91d313da00340cc89aa849713e44f542478712092c12c92ff048d082e2f8820a84b30abc4d542538eca3cba125c22b13c5091e049822b13c608d61c487652679083620d90770272218417b8faa83af461435541a5880651620cfd0c507ae215a0c0c12d064d05d620690ef0575042e0fd82f125ae042a05fc313017e0b220b6c57d0c5a210c8b9410da7721b42073c65f2485038631690e8817f0c4c18c831f055e1d9456f89cf14de02fc27c86ef09f203bc62e8adf0dc62c8a06cc24715a1033e53186e3152102c60bf8181157902b65c681bb172500765c58b8303762e4200cc3131735003621991b9001a02b419d86ef05660fac00c91d3002610cc7f7901322960e841da878b003a0cc49f483cb1f360a8a00ec1f902a60074070825f1bd602c412540ad815a105c219800d1e462224106833b2296474c18c80d91ef6075c442887d24160a5a056c417086600347918889041a06848e980cf259205d200cc433001a3c8c8e9841701ce22241068019019e0c647bd4019801a0acc07383f5082e10cc7918889041a046c0d091d30676404c0fc8235021a163c2ac855b27fe1cbc05685cb0552006415e410d86324862073c2b307ea0cec15983eb0dde00348e9833b002610cc7f79013021a176406780e704be05b2073c2a308b634ba070c1f904be02c41a740cf807600e49f4400da696093c00d80e72662481c067819f082e0cec63a800d0419033e21984171dd210cc79184170866039c070934b049e006c73180131dca0acc809806b019e1fe41d0839d04a610a414f85e7058a0f2c198419f81ce4d2c127801b086606cc79140e19fde0382073c4331e464d2c127801b033e069442e934b049e006c0cf81a50cba004c15980e727d21fe47cd82588547350c5fc81c7194d096630781b5077e0962073c1a52696093c00d819f0cba004c159810d04be0962070c579041900362199013001a3c8a067c0e7019e10cc070852d0236093c00d8013009a096630785950f11094e219841703f23c8c0a583fa847f0ef419a41438b36444444f83e905ad02ee2798fec81673da4328409384a62d1c0a18a2b012602cc55b823f14f60acc59c8405077a064c3a78b3110d610e41b683f91f563fbc20e9135033e2ba40a98873054603445a180bb13ad094e12981431456096453d817302b61c74669425981662adc8a582530286024c15985be84a7050c51580b3156e024c3b28b39229650fc598423f82864b54515414381662adc049823f13ae100453d81431672094c5a3860704b1094e0598ab70286112c59c41438286024c0598ab7047e275c1298b390866113c945846508c2105457492f9161e0a8427c88391685113e0598ab704a62ce4049901328b6195a129c09301662adc11f89d7080229ec2278b472392181c58786530c5a094a227c0b3156e112e73f8193166110061598024847f02cc9a78ab6816708fc05981438eca024a059c14315d2024c0598a7b09f218f45a141438126050c8d989d68017002c23540138016004a1fac00b26910fae005927e875b002c76f43a1801627721cec00b13990e3e00589868713002c4f7438180162a021b1c00b16a90d7e0058b768697002c5c0434580162b2219fc00b15ad0cf60058b64866b002c5b9433180162752196c00b14510c760058a448617002c4fe42f3801628ea16fc00b16050b760058a788593002c59342c780162dfa158c00b15290aae0058b60854f002c5bd42718016279a12dc00b1675050e0058b491e3e1bd43b281430cce2ba20a1c0b314f644f43c987c51dc62c3c21680f71f1102ce0058b49055e2ce421380b3028628aa059c00b169218bc12d8b47003602cc856425b80162d24317860721521c746bf85f90b022cf2059c00b169202cc55b8765047d09660058b491dca19cc58782538b122d0a11fc22b1671089e24c848c843f30040dd8cac843702ac09692fc804b18bc743802484170eec08041ef9e32012440a41cb8c0a18720c8cff50d76184435d850f0c5e32241a58225045246640398853042105a619e913907ce20a40d4416780d2129a0a7c55f20a104e631791d4824f178c4bf4051823e4d3c028866f168d01460288a76823f4d3c08f851b14b2109c493811f84562ada028c92514a900de66d94230001009600d824f01ae181c33980d70036093c3038025006e0a24147829100221bbc38e8dcf1b62047c0284119887e1c1408c40519672035c00d824f0c0e18bc85488a50e3a01446cf833f1b610466087914e806f1c7475d828b1a65009600d824f01ae181c339801b049e035c30380370c5e1c7401290a9002207e491383e70ab615543b1862b0ba207ac0b3810f023101460938b38806f006c12780d70c0e19cc06b801b049e181c31786532152004401b80511d7a04e41468d328273006c127847303f207c40f9819b1e0a059c43f85170ada1d6481987050d220c8441b8292823f0ee4a18403781ae014400d824f10161c74303862f0ca642a400881f9114a3aec09c811f006e3c145fe8d671b0e35fc1c08d58806f006c1278607002207ac0b38036823f41dc08f83eb0e0a446201bc1f9041600da09cc43f0eae) (ReplayFast.packedGroup 6 0xa02080c0930816002c1558011057e0b7a01ac51709ee11a2005c00b02b2024c01a833507720daa005c1590126040401a842f0016438497f82b08203040419f81f702b2024c01a819504ea0c740e782b12456006c00880bf049e0b7c07b842d080e0a8488292ab06461bd43f041cf82b24bfc04941019cfe0c7413a8101059205640498e7f063a0cd412187ef0eea1e443f687cd076e10e401a85fd0686448c0ae83230e46475c0e741019cfe0404846819482030c74025830b001a06548a5810082b3080c0268195063a1a9c1a58159009e0cd20acc275063a0c7c82f410183720d2c1588035009a024c0ac8101022208fc151817f1f560cfa151c03519b108fe026871282230eec0494101809a024c0dc834b006a040419f87b902fe0eec66c410185620134049834b1f560eec0bd804d0202024a01ac035066a0f1c13a831c806b00d40ca894d07e900d6088833f088608fc151831d0ece3cbc1a5803500a10a8e088833f075210142218e6d08de0d2a11fc111067e101422183c30ece0c749288f2f069504467d5844307220442101c275066a012c11f820311ea0cfa13ac275012609fe0268947032909d61dd83c506d506060c0801284bf097c13f82750546308a15dc3d1289d06060b981b4813f182c15d809f030204fa185c3c5062e435c879846485bb1c7404442d78d523f5216ac4411e4639cc16381fb23ee03cc2e585d11eda155444742c7858e00340258202858f452c163892325fe0c2c3c58380858f0b1c16e892325aa0cb2061c0c10186298a163c04d0405098e20c82d904c60b52162c3c121a10af618d8eb28577027c2c681408567379c6ee852518c90aa667c8c410376333a151c27f096a30da13fc25f04ea132c2598c2484eb133c266827484bf1d449be84d10976386a0e6cd7d1a8a07345fd42598c3e1942125c0271f81091e64082368327064c44688b32409082e671820b17f108ee25284a10c210886841801c841706ec653420799c206ec65241c9a0a24dc20e1c427122506fe0e181bf0376072466f41bf97ea06fc5f041a787aa43120d2c4272746081c05a81530a3a04ea0c9c88d0326130c2558c248327306425b8df4830b013c5bc40fb90c203ec3a941578c42194208bd10b2151031e30380bd9512013c5494021804202f4049402180422db41d6933c817b00845b682c7055e2a44063801321461e5c3e780bd04762d7205ec02116da0b1c05e933102f60abc54880c70026094c1058b7c820317c408040bd858e00845b682af1522515c39180c700262b4405e809321461e4c3ea8bb516ba094c5be817f041502f60638013058e00845b682af15222b4420883ad022e16945ae4021818e004c1638157032a061454880bd16fa064c59181a501260ef41068ad1080a00820d2c193164602f45be80c700261094a0b86a50fd9064e20280bd16fa031c00992511dca2b4205ec92b16ba031c00983bd017a4b0c049842706922b420c2c0c725aa004a0abc0c70026055c0b88ad082af06140638013058e452c7d5886116ba05ec0d380fb034a2a443c5862f04fe024a063c0c70442055c5b640c7818e024c110819316da1a9c0c24221858e031c8848092832706541108b7d16da091c125819316b9092e73f88f515a1091e16380c701264474548840307662d7473f8ad1084e1e6c00f8afd22aa2c8a110c0c701262db4353815792562d72063c33702ae031a0c2c04f16f9031e1638b6d048e0cdc06381850441091e1578a90818f055c5b68093075e2d741238b7d018e146c54840c78ae2031a123c253058d06160ab8b6d078e0d9a0abc093058e06140ab8a910c5e013c8938b7c830b0b1c2218025152206145688e7f04431afc5ae418587720b1c221802515220ffc21384550889055e049820100a24bcc210842722922b42093c403067e177c96a8a0d0c0e182c56a8acb0b261d3c0c9894310d62af439183f90eea3e4c09385a30e92193404984c1078634f208fc075271503f6201874f0806109c3fd404f84564d3c027815701fa064c55e40fd94b2047c2f284030e9e21ac1fc8e9702a621c43f983c301fa434455687d1153d055e027934f141a29642f892e102b61e5c1fc8e96809f06140ab8185009e177c08d820100ce088430585930236080403380db012642dc123934f153e2b2c1888ad0848f10244814221a69e28320c2c11b0402019c054404f809e43fc0abd34f067d013e08d820100ce43fc02740a9809e055c4ff88f507520ecc54185ad00a203f4537809d11ba101431c84270b2617948d880cb10ca21ac73583f91d2e168c0a990d103e607a4531860b02f60a8454684490442160c23d847d0e4a1ca405486cf0a19055e02780db124a024a06dd11d0242004a027c44305620c743b38035205642448e282c7016a0b7c1f18ee3059100d620284430ece0e3c04983b9009e1c742c985e5006a250c8d881570196036c72687250e5221ac48181df07f20b1c67d85a30a1614240c2847e80cf080c0339451067d019e1018195048e0ef485b862f0496469c108907702a602d405b8a9f01b2019c568424b8836228c0494247a8a2296211ac15d0125080e9a781958406278c0ca892b13bd065612389bb1f5606544cd914b13da0e2411a89ab1002185a11ac203172e278a101c3890eca08d4049825913360eec12389bb001a)) (q (ReplayFast.packedGroup 6 0x387a191ceff06450c9670882ab1c890c8e07f8868863b0c2c6e34071898e01c218bc4c900e10c4e2628070862315cc038430b8bf201c2184c4c300e10c06260807080f301e403842f9899a01c2179c5ef00e10bc625e807085cb12ec03842e3897201c2170c4b700e10b7e25a807085b712cc03842d7896201c2167c4af00e10b262568070857f12ac03842bb89a201c2158c4cf00e109a62658070822f181c08b408182de02020ebc4ef1a2907361e582688233418c0eb4007800e0462041c5d10e21016618d8b9a80af016416b87b710960b9435486cd0df500ae0158bfb0976131c6b287fd1aad00ae5fd807109ea137c27586c71afa07346b28d5700ae00ac6c980830efa1ecc3868fad00021c2c4208d1d04ee34c2156c68f0e810aae25f8070854f41540c942a58bf601c201bc0370cd90a8e152841508620fea03dc07b00e1031637780c501b23172125cf690495073e359814f829e129a061c1cf018502561de878e811702540458014836b07cc0da8012853f07ac0e242818d821ad40c9427f83d2004c20f8f5080db01b4282807084f7053c9b8427980ba008213ac14f0c2109ce81986c50d9500a603880291ab909c634a8354817702ec24980dd0281097e45588ac84b7140c12f8070832713fc0c9807084870ab4038415988f601c207ec5fd02b101c607e807116cd082633985df08221d3c2c9886b10de0fe43bb85a3041211e41b4407184b609cc03842138dd6004a038c27504e2090c1098071151909d612d8765127609e41098a8d04e2473c0a9841304b609d45ab8329077e4d54a2b427584262a34138919f016a096c121827b00262664a2b8f1f227a226c35b8a1304ea28e213dc213151a09c48e842758e5e09d213cc2710486084c54691d1141109d6372917284e7404c99884e91e3e1d94121867b0e0509c63ce887104263fcc54642698632091422f425b84262a3412192d505e5090e121910904a308fc9944243847e090c1fa82708487422c11fc765001508e6287857d0e0a3f341818569022a471a109c1f501fa2d9a0fac2af0015061669582cf1af503f607e9247164103f607e800b030a080c07e41858afa084a07ec1f5084e03f411c81850f362a320c2c00b030a110c012823f049e07d4a288a3c847f06141288212847306140ca421381fa06548f38020830b084c0108239001618b40c290a9147908e60b881f4842707d4213874d01f9080e2c2800a83eb3b9456540fd83ea3b9407e8a8d0456110c005811b004a0d4c50440fd9dca03f456541f5832a434c57c416d87821cc2086c57d02da3f7c08691ca83b713e400941698afa05a20c8ce571cb21cec72641699fea18bc0fc81db0a1e05a40c841db8a1e15f49cc8190818726840618a74839f09a44de40c585ce03144db41c5837e004a085c10b05e2285c0d9419fa0aa4f3a0acc3b5033e1d1a06bc45b2651032639b92ab0c0e06741ed8557022d02fe316858b21ed01c61008301239d005e05f838d01ae01c413c801680e301c491f85d7029a06b200bc159071a01c4139843f01ae3b944268ef5035a005c93881c5027e032400580e90ca2486431680130dde326c3af40c9802e106c17193af0191071621f815901ae0e340388ee5035a49c40fe80171dea3bdc42680bf04e609ec17f82f91a2e48dc98985d306a2140c0e2814101e219cc1848d7e838b10fc1fd8e8f0836002c33986ef002603bc3af9219193505660ac81a38e0e002a0acc0d7071a0f4a080c9d9134a07144e840d7817e0e3403880d71df23dcc7708fbd27ad035e0ed827b017e4c041c682571f9a1c1439185d307a20f3c12f8f6d067a096c1bd8362817f09ec1c680bf04f23b8403a85051f9a4844005861d1dca1dac24940bf84f609e428180bf00e20e34786817b01ae04040d8876b079e19cc38e848d280235fa080c27304ae0ea491f934f1fea093c3838101169629fc4ed92250cde113457682db165504061d4872d06fe1f5c43381011fe62a12080c7d90fde3eba06bc38d04ae05ec1d4835f06c61cb41bf87db0f4e035c91f835f071a0d8c0bd83a904ae1cb41bf87db0f4e035c9a7827107ea1f643f7843f0202113419e410183f601c41e8845720260e1c77e40d7a3be0d1205fc27b04f2097a04fc4130345026e317887304224b8c0318228809b01bc0b1909e8097163404f402f9f5601ac430400b8096002c155802f0f160c72025c09304fe012a017c02f079e0f4406b402f805e012e19a800b12560aaa017c09b005e0c7c0ca402f8136012c05f811b00160aac0ac82df081e0a84017833f03ee03dc026837302021e4c89e82b0805f026c02580bf05be0a8420783f500160aac21482e108b2114c0fd800d005e0ac41fd81f506461f7c96d415980960c6404dc09b066a002c6da82aa8137002c155843521c20ac4208809b032a3ab404983251d620ebc85a886b02a61f3c3ba83410472027415d82130539026e21a90e1056207d4208800b0556046c7568093064a3ac4435886f10e21f3c3bb8341013608e412791d3067e10ac89e919f0fce0b7c05a829f1f85026e21a90e105623ab40498eb110ca1f5400582ab0136056421482c882b3002c155872d064a0ebc85a90f906fa054c2ef91e08137002c155872d086a43841588f5d01260c941d78e83216a43e419f81530bbe17bc0f982a70136) (ReplayFast.packedGroup 6 0x90c376841880ab105487340478016011c857800f0016011c009809d0152015487a805080ab002c2c2800b0026182c00780471f260f2404e83ab01de075c34e81e907360a62023c00b001e004c04e80a90dba011c1ed80550c16193438e83ab1c82310c0eb82b11ca101560058013001e0274054804708760f2473b86a1036a01542c280ef813a3c641d54055813a002c0da86dd07b62ec42c68ff50e3a06241fa81771c82310c6378277050601246d78da51c2a015473d40a98c0e11ca023c00b002601441af800b001e004c38e86dd0876027402386f9015219340778d7120e20c2462140ef830e0142054c00b21fe0142023c00b00a243fc005801300a2202c10086dd013a193402381231c1e38ec1848c3e808f002c00980511016080436e809d269e0c6c054871d1c2a0c0418b8c30801f062c009800f008e002c30380ef07b60f3c02840ef8016181c18f80ef034a2a2418f83cf033106961d484271d1503be1e7934f00160c7c18d80ef149e2b0454c8f29155d062e009800f008e07940f3800b0c16036c43981350e3a0a3436e818b1c8239441588c428317011c009800b0c16181c00781e501b6079c439813510160eac0c3c20102474d3c18d80a981b2008405486e31601011e00590ff008e0d6c00780130636080c09186ef051a0f3c38e8e411ca209a4724412387524d3c18d83db01b2033c202844d0fd61fb47358795013a0692059c12301660b8c1788c388167309c15d8e24808f003c0058013008e16140594123987e390c1728e2a81670274146806d0b52096a039c3650015011e005858d001e004c9a7865b00e6062c02340738026003c1e7805100161634146865b0d321a54908840307b6048a023c2ef0015003e0058013269e0c6c04e80b3008e16343058e5d03e205143b581b7001e01ac87f8378808f02cc009809d00160d04039804701b643d404e800b00e64d3c023818702a60fec32683ab06360e54166834f11910e561d5831b0dde0e542068dde87571c7418d86ef07b610021cac40507660ee40438b2c869f0b341d59430830f18bc0f482111f924eec1f386b90ec501ce9a781f1036a01cc2544047813a002c18d80470b0a105c1a784a70d7a1d72023d34f001602741fd80750636193432484170eda129c14c866b030e011c1ca83fe882f001408183fe8683105c9a78013016602741fd831b0406064c1418129086a0f6c06c80cf0682014221ac09d032604a418d86ef06e63902218cc011aba0b5c6b54429988a38bc16b8e16882f002c2c2800b01b64d3c00980b3013a0fec0c9812906361bb41b98e41059a0f6ca1883ab1bc102ce009831b0dde0c5404e84170016181c0f8819b036a02cc1ad8f19085210bc61c8c1b062630fa217c42f1c120aec707442f862e01c472144298252014a1adc35b0015107e34e84d9053102ce0da8f730ba610642c6868109fa1b2402480b288333c6420844178016181c87f800b0c0e06d420ac15303874d3c18d83db01b2070c06744118822309c61c82c9183510462088e0905ca37da208c07105ae3892206cc110612375a204c1b51e3201b2203d0ff0015100e028831b0dde1c741ed8e508803385462183091c810ffe09d834f27950e5603780ff0abe058c00a816107290fee2468f1909b90dce1b98df905c230721b9c30906e50fd60f881b500da0fae0a2919083330804028809316a606645b843e385e22fca1edc31f06360d1e57b86e3004104be1e7800b0b0a0c6c0fc841b0c5e04e483b816521ea43fc1a3812f04764f6c2b590170eb20fea1ebc36d17e5056e0ad815d14950ede71a8e1d27a633ca1a2c345187d0ebe72382b11c710eb61d68e0d1c720c2461e43ad875a381417c8c1e875b0aac0388c34870f2fdc1c38bf4874305646aa439d854a360a1c8cd77061230021c7cd5d1aee0afc6b543699aba362c1808d768677418c8188140866b0cc4325833b06690b1e16383691aa60afc6b1436986020b7c6a642c79abe353c1678d6e8353002c00982c70a1e11040fd862d1f960da44308e9d071e06a2163c2c70c5a143c0fd85c51f55073e03781ce871f184431684870b3e1ea42a386630d0505b60b682138426002a0b6ca37071e05b4506438f845628da0b6d34f00160e3c049820d13fe06548ff83b3146205b43b8438f8016004c337816913fd0e368978fff06aa05021c4cc410626307a1c3c31317dd0e0661e8c4105c630aa1bfcbf105922fba1bec001237a1cfc39e8d788037006c127436d9ade0c5c6a7436b86d60db21b9cc29057e30ca153d2111d810a6e14d829d00ea0a9a1b6cbef17ee0b3c5f8436b86d6354c16b8d6286d70bc418b8d4c86d319cc009436380ea0e8a19acd53066a35e21afc58d0c163fd21a8c15b010d05d60108a5901b241f40ba434f8d72158c253834ba79204ea1a4cb5302fa2b1a1a2cc2f0a4a2f321a1c77310190d061b0815303850cfe3389200846f4f6c11b433d8822103c531418783d207cc0c981871e9a45ac824813a82eb056c0ba40f38b0224ca041cfab01e646dc43080831ec103be3038050818b03bc062432d865a358c6bc82c91aa50cee19d8301062635b219dcd5104d2353a19ac2ab1add0cc66c18d5d0626362a196c32d05c60c4c6a6432d9ac20b3c6a84327864e0cb470182c91c6d0cb616d82bf1c150c9e7138df90556)))) (q (q (q (ReplayFast.packedGroup 6 0x152c13c40958a82190a03ec0030281015e1888020805700ac3468d98808f000c694402b801600ac326807d0d1a35ca015c68d0d161b2403e868f027600ac147827d008e373c6928d0f0592349c773855700ae34c2023c68d00560a3c6e3402d826e1d8a015c6c9017a1a3c077800b027616142be864b0eca1b2405e868f0d16197c0158bb10822155c02381f1002600b45f2807b04be0254955811e808f3c149dd402b8d921a34345868f0d2202f4005813b008e192c09785590aae15440aa802b019604d402b812082ab09dc03a813717360e643b1413598fa01c45e84121826a2fa2065cd2b190609dc02b8d18808f16143258765019604bc2ac85570aa234ac13b83211f9a0c1c5d58399008e48b2065c15500e2032c69985590aae09dc0908c4700ae300a0aac5850afa192c15282f30026093c0658bbf1e0a07c209dc6c90d1a01f41858e36826f0f9c84e413580e2344a099cdc71b820b246dd412f82462fd440382d71ac1048e1bf807105ca3532090cc8f19263244147807117a503be69f8bed00e234e2015c02b1af9032e06580ef183a0b2461440ef85ca01c46fc40cb9c16389c16b8c3a815b02b470040bd801602f4146807d1a5102f605e828d0c9a34da05ec28d0d1a1b2418e40bba0a61842056ce1d05ae30c203ec6c900fa00840ac80ac8173027404340ad8d9201f401083110d1e06540018d24810f2fbc1708d4c80fb1a3c005868b0ade038203cc079057e0b8460d40799bee0c24613405f858e1934196404f89fa096c34780ba801f4d3c317905700062c0400780930242008437786e31a5d003e1578b71124a2b52001c003009e048a001c07900be003c11a81b902e60c7c0438003193e0f4c14687370da501e6001840680bf000c005805f1fea04d4742405f863e0c6c03c802100be2bdc31e8a8880bf01e4007934f0636017c1c183df084e05d454f40798016072c001800b219e003c00182a5010e4d3c18f831b004201e4056815907823c0c6ea4079862a4d3c04381368007002c2c280870005017e1158a58800701e4005800300be0484302831f0c5a003c0dc934f06360c541e0828d051602b40538405088e1fac3e282050a1e144c06681ad0f5204ec09c80f500fa414418186f5074e298c7c48a6e815b2b1c57b8a890c2a2d4a03ecb83015a0ac45c781bb172901e600180cb00bf000c02f800b0c0a003c0dc8173046a327c146828b0305000e043831b0dde000a011c3d700fa2fbc1808bf68007057c03c8003062a04ba001c00b00f218bc0fc80230006057c00781b9063e0f4c14692ab0aba064a03ec2b1017901e60018021001618149a7831b00ba02d418a807907b60e8203cc405014e11143f6879510ce4e8c7958a6280470084001813300b9000e010800b0c0a122c8c2816b20aa3c6419b880b0cbe19f4246802320c640c468a800f063606240778d01031601e40dd82410f563c0442280b900fa31ac0018e3a8173177c1db8003189617246344003845a0adc53180b902aa000a0c5d03117e503be0058605001e03bc15882df031617245e385250415062e5e58525184d03be0058605001e03bc1a24189801618140c1418797b60b7c5eb4183994232941588bd482d7002c302848b0d323c648188d15001e08d40b58ca505622ff20b5c2351e3232820afc00b0c0a003c0af8d1520623c648c2906300420acc0c18c0d17c60bc40b5418385622f242928c1082bf0084005860503062fb40af8d3c830704cc69e8d390a4631520b5c5c91bb1057e1848d38827307bc00540ef9ade081c17085c91ac5032e0058585063618b4287820501b6181428980cd0f523f7c40a8fa52735021e00783bb0126003c1de80870195036e7b7800a8197013c18f8b70810f021c00783b5077a0c7c5a940878876021a05ecd5306120db2043c329062a003c1d4831b00161cdc955839f04ae09940438669016f18bc0b24087801e0ef418f86f5269e103c5638b1f085a0a8417490b90f8d013e027800f269e0c7c18d80b7010e293c19e8350810f02dc027800f077a4d3c04392c3084a0c5452440b7801e5144027831b063e0cf4007817f0c7207dc05b8a6311461efc53888650f8a208418a818321c629a453e8723085a0a8421d83c10ec60bf43ef40b7809e0c6c19e8351001d021e5cb800e809f021c0278092810f228c007404f809e002c09c815316a23a62027c121269e0c6c06c800b0272054c090800f016e0f6a007c16b0016003c316858b02da036c85485df269e0c7c18d804f158e2bdc2c9840f01961efc043850710ca21ac0a9882107f2240c0c185a3017a2d4c23c815f0a9203bc049416b8016003c2c5816d0c5a42a4091d34f063e1512077c13307860baa06dc00b0ce6003a054c0a9057e0b8460f40a998560c246fd405586e6387c61982d71c05014e1d28362808f10dc03a91071f01003e007800b002602741e4804701b6014c3058f0300aa080c0c982770c164e2c21d81d90df10156005860b013a02a41e4807500aa39c42c28075063603bc25383ff0d7a03fc0c783a281df01bc1a540558636002c3b68585082d014e00780470016036c009809d079239dc87385bd02c6054c0b580550b1a1b740e1809100a6509407f82770d924f6c123405380260f24805841f0736014a02ac00b013a02a473b90e702c60c8c18d80551e32) (ReplayFast.packedGroup 6 0x64c82491c70ec502f614382e90042056405e8d4f05622fba05ec0031b6d0226001812d05b21a7405e403d8006002401e40318206016407f82b305d2000c0038015029a412401880890276402408982450059044e75e805481130ba40018119032500c6001812d05b20a2434e82c6800f4614018800705d214e40ec82c680c33f74a178192806314e437780310312001c15982e9174e00d49ed86e90d2635ca01ac06f029d00c611f81d9000e0acc17486d900062e6c03090d3027a04fc01c82d102ce3fa42e0862b0aba1d8c01a8421006209346398e8b163d0186081814e800f1e1443191850226001c0099185054a07bc0308d79062e2fd2030c0610aa246140b483dd10c601a48e3808882d32e845d58313175901868c2832c800f46141968007230a0a540304007a30a1254003808f05310186036816900c201a414cc539094d01ce19a8072852b0a54038c071070d0a56174838705760c5c0f740719af201c46a941c584fa0712126c3a9052905a612681688507000c7fe807f027d098e7fd83e5009207ca0dac28307c1048e14786af060606d409141e183c20a3c09141e18d5e197c146828f03e60c0c3a041b590a20ab414681b483ab0c8c0d14175800e028c04c8323048e1232003c29902ea001c164828b0646028c047809903aa0adc19841d58aa2144c00a81ff07320df2076c323048d001e14c817506460b2400380ed0ba607b41e7931681db0c8c00380ed079e0b72076c323014602640f6887f03fe173c2a882e280230adc7824007864a16642e6800703c20324251801104c61c64762869a80230c8c0f080ec800f0c942e6859b064602740128099011e07542ab80c9048e156400a8323000e1d8c1ae8010864b07840478323064a058c399432581460c8c2a881ff05c70f74198401187e2440c008927902ed0b2614c80a305570c8c1964299814600ac36586b302760c8c148828f1b7a000439f8d3a82eb028c0ba832305de028c19a4175864605d2131c3570e39093613182690499098e13182db055637d2131cdff0592386a126c16905c60c4c6f8424b849a00ac14c4243848634942908d2e83d71acc0ec419d89fa048a0c5c68f049505d608b81d90c4a170a08bc1d9027622da089c175064a09a41808e0a8203076409d811280c30c8c1b182850202067403083e707e904061b1806107ce0c8c03681e103aa045c7e983231d7501861b1828500c206740c5832300c204047e9837c83170184080832303da0d8c142818b033a065c27d8326833b14e405181d8832f174c076410186c60a140c5832301460a4419a406186460d8c14283f7230a4c041fb83631e0e04c48c98285230a1a7419181f3075207ac0ce819704b2018436184d90baa1bbc391828d04c60f4490c887d02020ff43a2885910be219c3f991610dcd0fde1918363050a01b41fac68b0a724aa436543e780923c1a055c697015604fa1f0cd511ac20afc6b6416982d237f46f982df1c0d05a60b48e19059e38ca0b4c2bf0602388a005c16900150b06160800a81c3038400540118022002a1eec88f0015003e007800a816f02dc005405f80be002a19ac33500150d0e1a1800a81e703cc00543db89ce002a0edc1db001508e611c800a841308240054025804a002a0e5c1cb00150436086800a817f02fc005406180c2002a1ebcfcb0015026e04d800a8097012c0054117822e002a129c2530015092e125800a84b30964005415782ae002a063c0c700150f4e855800a841b083400543b7a19e002a165c2cb00150eae405800a874f201c00543a18a6e002a1cfc81500150e6e87a800a86070c0c00543398672002a1cac61d001503e607c800a8713515c005438389f2002a1bfd43b00150de68a6800a86e743b4005436da12a002a1b2d1cb00150d8e854800a86bf43dc0054351a15a002a1a7d0b700150d36439800a86973fd400543459f1a002a1a0cf1f00150cf63d4800a8647181c005431f8c0a002a18ec60b00150c6e2c3800a862b160400543118afa002a183c65700150bf6329800a85df194400542eb8c9e002a174c64d00150ade325800a8567192400542af8c8e002a150c62f00150a16316800a85070a0c6af82c91a9d0a0e16d82ab1a9909f604e81ea84ef0be472142478ce6002a121c003023633f46948d2517d624f4687418f848601a412340278016143c0c780268487002c33982430f52091c0968eff2395009e005858b0c5a009c76d854d02624322132c00b0b16000c06e8141120618b489786730a4e090a12fc4f109ca091e005862d225e04b419c42438016162c316800309b60ce4096838c848304c40c9422da2e6002a02ec54b00ba0f82115d0bd0015087632a800a843319e40054207869a002a102c501048507be402800a83b300ac365412382462fd46b082d71aa1070e14b8ee104b506b60018d36834b3fec098c003007e04c20ccc42d0431063e316821c83171a547ab418980ae06520c1c1ff03fa00520bace3d1c060c4c71b40c98192002a0aac3c9005605520b5c2bb00e2384a0afc3891879055609d83dd0d9504ee0158ec0810707ec041413599e216cc7184131808a0502097c02b0df1048621591e881ab40c41424011a23a0042027c0030282035409f81eb07ee01bc027411f80de064a056c02b206501e603c80ac81df04c4065c12d017b)) (q (ReplayFast.packedGroup 6 0xc0a04ac0630a1e0a142a6810d01a6038c7bb407f8706033a004c07f05c20ac46b14005850a04a424e90c9012a002400281c8825b357c1f18d6e824f0c241808c4081cf307c1588e1281c335dc6c583010562357426d8c0081bf45dc0a740c78a1e0cbc18140b181622d7c0be8ad4817f0114024834c81734f8c19c40b7a106040a018c031016e37641588dda816f0bc41708ddc81530a841d580a90699029e05b80a719860b8466340af850a0872054c0450a663f044e986631209029e05b80af0562330204ac531230901ae2998003027e01ac04a4087865201d4883921680ff2fdc16f8bf080fb01fc053807d05c2310203fce3f1c420bc461a407d85be029a018cc0d18160b7c6074007863a080c19180310506069400380b88063027418e83230062080c001829a806b08fc2324031863a080c00181e703be01f409f80b500620cec1e8803502aa0f0c03f403587a2000c18e820300620cec0f3807d016a04fc1e7803500ff064c2b18015073602a201ac31d0062079c19180ad054e076429c807f0eb900c605f820303ce01f418e803520aa00c41e78254806b080c0f3807d01be0a14001813f063a021c7d48b9b018e064c0738034818f039c0ec40878406079c03e81e5120602d4018808701530c8c02880c70126088c5b84087863a080c0f3807d0dc207944818003027e03d405a81df07520c8c1e1930d1e46031c02a85ab024d01565a98b7102f22b1a018c20301c1001e18e82bf000e0c8c018809d025900c623c820300060a0c07080310041001e18e83010612080c1918003010e001c1418c04800f080c043831d08f201540438203000e01f406f8fa4810f001c18e84790646063a003c31d000e0c0418484790646080c04e8c41050602a203fc0670406000c159813f034a021c3598f9700fe0c8c01a80e1002607e40b9801c810f080c03381a502c20afc043416184060694043812d86122fc2091c20300060f2488a411b804e1842083c0690aba3bfa033c0a100cd037638e8bdc80cf0c740b6800300ce08d464e40d599ae06ec64e4067840601f418e817301ba0d3c18f800f040205b406a811b00ce07d41a340b3863a05b203cc0b30246041c0968078824702cc0838123184e30c416f8c3e8247048c15882e11c55048e71d82f11c3902ce0838bf9024602cc1748e5305e238ba0a7c2af1e32012429d852f20b218ac331814f02920c8c2cf41238246041c20882e90851054618880128247054408381d9024634ba0a8c31103ad053e0248149107e4eb2083c10703d62fe418b8d8482870a1418890e8820f2ec4083814302a20c4411680e1008a057c7fd814e82bf0c44070850f050a41440944151820e05443148d151ca1054608381eb1c1d053e13b8e3a8287041c60d8c3f025b1a3c245868f092208b2083c107183604b461c82691862310c09ec3110c5104de1888fc91e320a7a096c13d0b9204b478c820b023104b609e85c117620f5a083c107026e04b409ec5a9176204a2096c12d0562172409e81131ae104f678c820a826f041c09682b1057638d41888f190ebd04b615d82b1025a38d418886291c9104b65d88119025a04c62e083d6825b2ec408c8129845a0f5c0228fc10cc6197c43a859e8233004c19185a882270ba41c141078d8610bc1588e0105d2385a081c2af1f32154448240d5800634ba067c4f12061032e24a80cf196632dc16d80cb00560d5465a40cf892a0a3c66382db019e332c7cf8ccc819f033c16f83011979033e66182bf197d032e65782bf196102de0c38bd8815f0bc416f8bd8814f38b41588c2a80e701cc1018003076e0cea039c073040607ac0da4071870e01c418b82bb1aa102260af816b1c8e0c5c706405d9ad6017416782f1183d017662082d71c2500e603b82b505620aa2018c5210602372a00ac2e9000600c409f813d0ad600e48308015005b00ac139401585d200c4001813f0ad204f40578039000e01740788015013a004a00ac2e90ad6000c09f80690ad204f40578039002a3fa40dc8089005a092430885c9066608c2044c2e9000604fc2b58fe9005a06e4122817280bb0ba40038003006215ac09f80690ad204f40578039002a3fa405b80cb0e3a078c0a2859d0c2208c434f80d504de0e8c1b782cc80630ba40448031058e0ba401ec131091900c6174803102624022018c03d0276032c0ec86b501fe0424018808905d2041c001800700ba033c13c80b5025a03c4089804305260ea41e58347014e4f1202ec03d0276032c07f803101120ba40818013000e01e40968289052204a41b0805d19a1040e04e800305d20cec03e81930276044c09480cb057203c2044c2b3000602245cd904881df08840094089807a00c407f810305660ba400180070c4e471c01a865f0112002424780cb01e203bc0a040cb85664e0410840898566189c081827a807b040c15982e9007a189431381490392159201ecf1900620acc174800701963c6407f810300fa0bdc020801501e207f40b090490c22064c09d8886806303fc08182b305d2001c02c803d002a02240188f190292412405ec19303b24d8c02a4031800e0ba40818089007a00c407f801500b20acc00180bd02321a7413a8565032618948018151048a0a1c1f782bd04fd04660a18610817b001c1748089007a0164159800303d2123405e8137025e) (ReplayFast.packedGroup 6 0x32a04ac1bd1bdd017e9f1805e811300e4183407d9e3200d401f80a5017100e601a803f0622123201ac035000a00e403e808901da362a044c03500720abc00285df0d86022402e8b850175022618b83a680fb037c03a8113002501d610f8ce6807300d403a86c300fa300400286c3062e0ac47028bc10112001401c40898262184203ac075188202bc68a8391183d01d66bb807501120c246ae4089815e345203ac309006a001407380750073004c78c803880eb00d40028611178a04c403e4035806a0eb403a8089012a38fc17c8c40812b0aec1348c3481130eb403a83af187901d617582851a2900d601a8089012a391c03a8c3d05e204dc7144095806a025404c838105760b947164099826e022204ac035011201d609e8190806b00d403980950202093c03a813b1c9d025601a807319ce16c4080824e806b01cc0f58101049e04ec01a408f8022084a042c041279a03a203fc063023d01d62da85af19ed01be002806500de001403282e9000a11040978515005e3eac106819301520684788406f8432026c15081f920a60b54056805c80db014c196405f8672004a02ac0d517d5014e002861080a30014177404f867a135c1cf403184b60c7c018404d8ab6068a025c31906f1005e0028246800f001400b85bd000a080c1778285009a0274003806d0d3a01cc00186971fc203ec12d804b075202d48af81c304ae048c68b87230126013c1bd8abd0b562a0a027c011040600141778285009a012c049801704fa054c1d490bf16a5005e101800505de0a1404e800700da1a74001804b002e0a5a026c00500e6000c34b809d040604fc003825b00da3f8420380ab01e23d9c34e91930099001e002809d0006080c03980ab027e1a5c003827d0082013c0b1806f01b60242027c00500e6000c34b800704fa010407d8053000a080c04e8073000e013c02885bd00060274101813f01ea004402a4053800a01cc101802382ae09642cb8306800f080c002804b00e6000c34b809d027e0bdc1e783b70ffe1c743fe8cb91b8e16846dd4005863a001405681eb0606345402980bd05d210c2002c005000e0c8c2ab82e900bd001e00282e900a60c7403a8c00800b001c18e80530646002401185a9000a2e9c1588b82800f0c7402983231ade001c0c48bad00120014011405383ba014a02fd41305d20abc2a8855700bd01d66c582f11ad5017e3ae808504b900de0518037092a05d403a83a500be02740298247031201a477f80011f9a01fc6b68cdf1a3215641bb8897162d01fe01b849502ea0274179824e80bf0f241d1403780be04ec04e80530bb600dc127405f8036014c123822700bd014e04e8011004a006c15982e9063a0c8c7d5807f00a6033c01f84db04e2415419c839f021a0c0c04a80631eee0c3417f8f9c80ff0ba418e8323015a3ff409d80c70312038a029c31d0036017c18e8323013a3eac00d816700d23bfc04c8fbb00fe0624029407f863a0acc17483651e760f5c11c8f7680a7006c0f3831d064604ca01ac1351c51006e04e801b064605d41e984950cfd006e05180350792014c01a80a302aa006c1e481ed065a413475d40358036093c05182fd050a40c401a82a7074a0cb201ac3070eba155c01b401b8146006c01a8557074a1d7201ac0a3003600d409c80288037028c00d807f071d00d609d80ad0eb9006e04780a30eda0382008c01100360c74079823f08ca00d408180bd051e03841634103806a03cc11f846500360c74081828f022e00a2081c10300360c7401a811706d5040e00d8035047e0c74076c1d90d6610c201ac01b063a00d40eb87fd01a500d600d831d023203cc11f803502921c740a2810307da03b2081c01b063a0464079823f006a052438e814508c20fcc076c14f03d2040c07641498826067a0a2c01b023204e618880ce8233006c18e823f03720e0c08c413385d234f47fe83a508ba35ba05ec0bd03d6008a08cc1d7019e046400440f3879a1c740bc88b081db361c6b382f11801035e142835e8037006c0d1403587d24b3a00dc03500360d041ed8557051e0a140519031065900d61e880348037035c00d80ed078e399c91581f307d607c2076c389048e035c0089211047e03cc24540d7847e035c036933b0409006e00880030036035c12380ed06e60c54079862300da096c22d84a103e607c40a280490f1a05dc0db8899090503b60768011048e035c2d4806d022f155c1a040ed8022091c06b825b040a0f6c15b90650c52122c09c81f3078e48440c840d78712068c18a813a80230c8c0088149022e0f4413181010b9e07640f09363026500460a4801101ae05d424a82aa81af03b481884ed03a9004600883cd262e00441e680d682f3116c6cc401182fa0044142817907a5004619181f303e2066c0be816303fe05247818011011105f619181f103e603b438e81491e32065c10241798646091c19181f303e2066c0b181ff029200467818409002208120a4c31503a9012e001804b00e5003e007824e817f05249d68f5300820cf204dc2a103f2080c0a780bf0456200c107942d0451019604d803b00ca4f8c112416b8b3618420b4c0f127923c3a035c2030c2217240c9806b20c50586101825500ce01b49fe8f86825b0c741234009801204b2094c0d306720c0c0048d6f07c63bb2071c323049e077411e40d3815a))) (q (q (ReplayFast.packedGroup 6 0x21ac016879107f21dd4059801f083a106c57b8093022204940ae84d50e72025c0e987230b2200f418b401f9cd617f410b801f0042018c18f802b1e920d240e8874900ee1b0c011402ba5f61cdc58f80f900da0662007c1f50bfa07e40fb82170f7e1d3c764874b15ee0ff404986d900860084033802b00c600cc039800f0c7200fc2c987a10fc6205c90f4073893e0c7c39b85d51d5202342ed406380ae018a015c1f50e961efc57b86d90086008436f86db0e9e0f541ec8961042e0b341a4802b0e461cac3938fcd10122c7c425806d0dee04843d287c905d900fe016945123be456c0448b5301ea2c7c382812b06ca2bdc7958020805b51444328e6b23be46ec8ad808916a60f7c07a8b1f0e0a04ac1b28af700e6008200cc311050a00641b2803f005a3df403f40198032030201bc03700424364057404f80f6015c5f94037817e0c4410b8017048e030c02780ad00fa0ce401b8339048e0c4405e80950a8602140af407d8132158c004404f848e143c188830306ca01f4054804e81871c147e6830306ca1af42e39426817f0d6c10480b2814b0c6c10e401d803a2fd203fc50f050a0c7c002833d00fe02fc0c99051010b2e0c03d816c80ff0cf428782850a2607e4068807f227100fe002850f028600fc19c9139008a08ec0c14037814a00da00fc1f90396007a01bc0370679007608e801c8007000c04240658006019202bc057003903060018342817f000c1d840bb8006031203dc07b003902e600180c2816f0b9c00e40b5800603aa059c003049d02c62c4801c814b000c05240afa4ea0072055d28d003902a6001938681434cfc00e409da432007204dc00314ad026600192dc812b312400e408d80063cd2045d1e700390226934801c8103468c00e407d80064682039c839003901be0018f6280db03dc00e406b81820072034c0030641005600e801514dd019e2b7831500c71e0c031401f803e091a031c159054a0e9c6a740078006001a00fc00300a60c442878005050a0f5c828913904724b7400f406186220a1419c825b00c201b40318012808308fc1c1402b876a00aa00ec0030329006600180670a1e0a142898005021e00641eb90510b320c0c1198041091203941d8801c80cf143c1428513062207e432e81152271009e2d6802680c30c4424b405f800a397202cc005016d015618f92e4808f08fc99e404386224aca020c3111ffd00fe1888fde807b0c7c7ca403b801e2a4a012c0030022009201cc43d021500de001806925c500ae0d380fc80530cdc12840278162339a011c3152601007e188831f0251007618f83030622064c357831103b2064a00ac405003d004e02281aa800f0c7c0374003835a00740018203007e04fc0848141004600dc0138015011a4d3c003802b002606c43dc8f7f035e05340b4843b03fa052c162803b0e3a04140404013802a0074363802b0006080c01f8141027e00dc0138007002610ec01482ef038a1ffc3118173060a158c19485b7241900a621d802b040600dc013801509c613bc030803d0782410c3aa8e5b02dd004e0018203007e05040038027002600a402080548053000c101803f027e042400a808d003a1b1c77c802b028203fc01b8007004e004c07884930052138c0e28173048a00e436c85fd0006080c0c281408073080c02180391ad9010e00380270bfa004a014c01500060234101803f027e03fc00e802b004e124c01b814101e204243638ef90052018401e8245007300fc1018003048500760018203007e04fc08480ff0282008c01b8027002a023401c8043003a3be4770865f05020904249401d8006080c09f80ff028200dc013801d078246bc13680f0803b00541018027006e000c0a0813f01fe00e40848007002605cc01e8161003a1bbc16982c307160a72021c003040604fc0848141004e0054046934f000e06c43dc8f7f035e05340b48393072e0b141c281fd0076019c0c0403f81420052011c01504060c7c0114039802a000c14b80430072058201ec027002a001c0b98067038900de01380150006023410182a1069e0d2c0b286ef00cd009e0018265002a080c0038037017e0e5401e8027011a0a141c680cd029a015201bc003006d00f612f801480770b0c7f54039a44603c201bcb9b07ad00a61018046804f02cc00ac027035a00dc04581fd000e01cc0b583d7056600a40838014806f009c0d68073056600a410181ff01fe145c0838568804f00a403980070406000c01381f9054209d409f40278052000c101813f00e6001c0138285173609d2013c0290006080c09f856300e6009c00a8350804f000c1018027028201cc00382b300d600fa013c0290006080c09f8073004e073c1598036804f080c01482830006009c0398141000e016418280ee806f080c01480731f2e00fa01ac12701cd00a601a8073005202b41018f6b002a087201ac0d30053080c1638029040600f2014c073000e046a00dc037006a006c1458d36803706e402f803f035a006c01a80390076138401440398072339a01bc03f006a00dc0a8405f806a0a3c69b403f806a00dc0ed81ad006a006c6738307071e0da403482911f8a00e66a581bd1959006e01a801b06fe40c200dc035003600d401c80a5007e0a2c1488dc31b9a0b7c6e2403f80fa00d401f80a50072339c0448f9f00be085404a8cc505be) (ReplayFast.packedGroup 5 0x54003800306da00340dc81bf0016091c05a85fd003602dc62d401b8016006c2fe800d000600540df81b9000e0db412380b5061e026c00e401b800e000c1b680150372002c00681bf048e02d45cd801b0142026c45482a28037003c003800306da002c12380ba802b005438e8003001a006c1b38bfd038e32a200dc3c5000d0056003801522964cc480981fb000606e420983bf013e0ca473384830072091419f8b6a802b001c00d8e67002a008c003401b802a001c00d8023878a008c0018c9e8047003c01480068037001c0018413077e027c1948022802b0ea400d80150652001c2098003203e008e9aa826b18f5006e0038e67002b003c1dd800700060db40114003800e08fc0dc800302e607d40034003800e07d400d80030166001c1df81b925323c349988026800700cc1ac800708264b4400d81b925323dfc01a8003005a006c00a802a806b001c0a3800d0fe20bec18c832a8067001c20992d1003600ac0dc81cd2532000c7bf8015005b003c00680b701b21bbc6268bcf0382319a015c0530739006e016802b209a0e7403d800d26c6076401a8c3500ba016400d402d80560e740038413037200b496880330276076435a8c7b0e12006a019ce9b0b96006a016c3cb000d00ae00681b900561b5c165402b801a00ac02482ca805706e49d68054805307d40ad400d800e07d40064023a5aa292a006c00f05ea001c9989013001a08fc1c4800b0b96014c1a282850436007e014804b008e08fc00680410dde50c405c8c708017001c1a0804d2025001e1a9800f158e00ac005802b004615bc106834b000e02cc00f86ef1dca01a469788a32861008e0158023000e02cc00f802d05420834041871d05d21bbc45194311c81008e015802d040e00ac0dc8065075600cc01180708067001c029402d801600ae96a801f14c64b5454483bd243a1efa011c441025d007e1a992d505822a22008c0111801005614280a480232fcc1748bf4801f00dc007816d00220094544801f01660054008801f016618e40128a89080a008c1ba8a82804700940088a89080a3b8c00f80b30c72109c011802b272e1cd43f5817b1cd647bc07a805a805710fc09787050b6e00940088a89000a0ea41dc809322aa1b540438a6300c2022c01040238e0a16dc0128011151210147e6801f01660c5401183a90772024c05182610496099c11b40238e46004400f80b3004a250c544401f804a004454480c912562a0a007c037001e008c00f81b9042e0e8411f838904a60d6c53782a5003601b42e5809b1929008e00f803b0be205fc1d0838914de1c8c2168466803f05c4544400f82e207d42fe800f10ca)) (q (ReplayFast.packedGroup 4 0x4003809300224ddc005800308820ae41174007801600340108fab02f6102c00392c70101001e003800f00222a244138a828023000c73f800a801f0094001400d850a0c4402880038016000c0d4400b801e001c5638003001600940b6400b801e2964001816d001602cc104800f004202ac3ca879d0fda21c4a108abd01622ab4382930b06e1002e00780c9002e008455e806b08460ecc9e240098012028c09688611f5600bc8fb8563031a096c0ce80910026012404e828d00bd002600280db000a015c1858d6c800b000c002816c800f023c001c015000e000c1b681b9001600248099331001a0c7c0d980110032035c0374019800e007c004400d8016014c03d800700124cc40058003001a172400c8bdf01ba0ba400d80a68033001c0049331001617242e58433001a08d400d800100321cf487d83cb05d200c200dc007001210cc00181d9079639a49b19276803301ec0068bf680130064005800d0022006c18f807b017a2e0c022818b2326013c0af800880370054001800d000e06e40d8823f00e9004618a856f0016177c006807b00210066003823f0032000c006807480330064005800d003602741748007002a06e484b809b0141006e00383190033002c0038015037206c418f800306da003400c800f0dde036403c400b801e) (ReplayFast.packedGroup 0 0x400589230005000600580050006110443080010e461d8c2ad80088003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28064 : (runProg 6 (evenMask 217) (s28064,get4 s28064 0) p28064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h42 h56 h60 h62 h64 h80 h84 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u62 (R u60 (R u42 Z2958 42) 60) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s28064 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z671,Z4923,Z671,Z671⟩,⟨(R u29 Z1502 29),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2260,Z7743,Z2260,Z2260⟩⟩,⟨⟨(R Z164 u20 20),Z3998,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1027 84),Z5133,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u42 Z1730 42),(R (R Z7074 u16 16) u80 80),(R u42 Z1730 42),(R u42 Z1730 42)⟩,(R u49 Z2525 49)⟩,⟨⟨Z331,(R (R Z4239 u56 56) u120 120),Z331,Z331⟩,⟨Z1195,(R (R Z5495 u56 56) u120 120),Z1195,Z1195⟩,⟨Z1868,(R (R Z7403 u16 16) u80 80),Z1868,Z1868⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨Z522,Z4676,Z522,Z522⟩,⟨Z1385,(R (R Z5853 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u103 Z2061 103),(R (R Z7472 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z750,(R (R Z4975 u56 56) u120 120),Z750,Z750⟩,⟨Z1553,Z6848,Z1553,Z1553⟩,⟨(R u109 Z2315 109),(R Z7775 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u84 Z186 84),Z4067,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u29 Z1044 29),Z5222,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1798 103),(R (R Z7194 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u49 Z2576 49)⟩,⟨⟨Z360,(R (R Z4355 u56 56) u120 120),Z360,Z360⟩,⟨(R Z1251 u120 120),(R (R Z5547 u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1936,(R (R Z7421 u16 16) u80 80),Z1936,Z1936⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨Z551,Z4755,Z551,Z551⟩,⟨Z1409,(R (R Z6310 u16 16) u80 80),Z1409,Z1409⟩,⟨(R u42 Z2151 42),(R Z7510 u24 24),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z907 u20 20),Z5042,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z6873 u64 64),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z7809 u58 58),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z262,Z4123,Z262,Z262⟩,⟨Z1125,Z5259,Z1125,Z1125⟩,⟨Z1830,Z7257,Z1830,Z1830⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z405 u80 80),Z4451,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1329 u58 58),Z5620,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z1968,(R (R Z7438 u16 16) u80 80),Z1968,Z1968⟩,(R u60 Z3072 60)⟩,⟨⟨Z573,Z4808,Z573,Z573⟩,⟨(R u84 Z1441 84),(R Z6626 u64 64),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2217,(R (R Z7657 u24 24) u58 58),Z2217,Z2217⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z967 84),Z5097,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1655 u80 80),(R (R Z6944 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2507 113)⟩,⟨⟨Z290,(R (R Z4175 u56 56) u120 120),Z290,Z290⟩,⟨Z1148,Z5432,Z1148,Z1148⟩,⟨Z1851,(R (R Z7301 u16 16) u80 80),Z1851,Z1851⟩,Z2753⟩,⟨⟨Z486,(R (R Z4537 u56 56) u120 120),Z486,Z486⟩,⟨Z1357,(R (R Z5698 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u103 Z2019 103),(R (R Z7454 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨Z605,Z4854,Z605,Z605⟩,⟨(R u29 Z1475 29),(R (R Z6764 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u42 Z2243 42),(R Z7709 u58 58),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4927,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1506 29),(R (R Z6826 u24 24) u58 58),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2277,Z7749,Z2277,Z2277⟩⟩,⟨⟨Z172,Z4015,Z172,Z172⟩,⟨(R u84 Z1031 84),(R (R Z5144 u56 56) u120 120),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1757,(R (R (R Z7079 u16 16) u58 58) u80 80),Z1757,Z1757⟩,(R u49 Z2532 49)⟩,⟨⟨(R u103 Z336 103),Z4319,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1199,Z5511,Z1199,Z1199⟩,⟨(R u45 Z1879 45),(R (R (R Z7408 u16 16) u58 58) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R (R Z2916 u58 58) u61 61)⟩,⟨⟨Z533,(R (R Z4694 u56 56) u120 120),Z533,Z533⟩,⟨Z1390,(R (R Z6110 u16 16) u80 80),Z1390,Z1390⟩,⟨Z2069,(R (R Z7477 u16 16) u80 80),Z2069,Z2069⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4986,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u29 Z1564 29),(R Z6853 u58 58),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2326 109),(R Z7781 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z207 1),Z4078,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1077 93),Z5229,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,(R (R (R Z7199 u16 16) u58 58) u80 80),Z1818,Z1818⟩,(R u49 Z2588 49)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4378,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1281 93),Z5587,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1946 u46 46),(R (R (R Z7426 u16 16) u24 24) u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u60 Z3007 60)⟩,⟨⟨Z557,Z4759,Z557,Z557⟩,⟨Z1413,(R (R Z6321 u16 16) u80 80),Z1413,Z1413⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R Z7573 u24 24),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z922 84),Z5059,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6886 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2473,(R Z7824 u58 58),Z2473,Z2473⟩⟩,⟨⟨Z275,Z4142,Z275,Z275⟩,⟨Z1134,Z5272,Z1134,Z1134⟩,⟨Z1834,(R Z7271 u64 64),Z1834,Z1834⟩,(R u84 Z2670 84)⟩,⟨⟨(R u65 Z441 65),Z4470,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1342,(R (R Z5643 u56 56) u120 120),Z1342,Z1342⟩,⟨Z1972,(R (R Z7442 u16 16) u80 80),Z1972,Z1972⟩,(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩,⟨⟨Z580,Z4815,Z580,Z580⟩,⟨(R u84 Z1447 84),Z6720,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2224,(R (R Z7672 u24 24) u64 64),Z2224,Z2224⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z988,Z5104,Z988,Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7001,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2511 113)⟩,⟨⟨Z294,Z4202,Z294,Z294⟩,⟨(R Z1170 u24 24),(R (R Z5439 u56 56) u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1855,(R Z7320 u24 24),Z1855,Z1855⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z497,(R (R Z4574 u56 56) u120 120),Z497,Z497⟩,⟨Z1362,Z5719,Z1362,Z1362⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z7459 u16 16) u80 80),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,Z3317⟩,⟨⟨(R Z612 u80 80),(R (R Z4864 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2247,(R Z7720 u58 58),Z2247,Z2247⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z720 u80 80),Z4955,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6834,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7756 u58 58),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨Z176,(R (R Z4034 u56 56) u120 120),Z176,Z176⟩,⟨(R u84 Z1035 84),(R (R Z5161 u56 56) u120 120),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1762 u106 106),(R Z7134 u58 58),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u113 Z2552 113)⟩,⟨⟨Z343,Z4330,Z343,Z343⟩,⟨Z1230,Z5523,Z1230,Z1230⟩,⟨(R u109 Z1905 109),(R (R Z7412 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2933 113)⟩,⟨⟨Z542,Z4736,Z542,Z542⟩,⟨Z1396,(R (R Z6234 u16 16) u80 80),Z1396,Z1396⟩,⟨Z2083,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2083,Z2083⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4998 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),Z6858,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2364 109),(R Z7796 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z232 65),Z4087,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1095,Z5237,Z1095,Z1095⟩,⟨Z1822,(R Z7229 u24 24),Z1822,Z1822⟩,(R u113 Z2603 113)⟩,⟨⟨Z386,(R (R Z4406 u56 56) u120 120),Z386,Z386⟩,⟨(R u93 Z1293 93),(R (R Z5594 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1956,(R (R (R Z7430 u16 16) u24 24) u80 80),Z1956,Z1956⟩,(R u127 Z3038 127)⟩,⟨⟨Z561,Z4771,Z561,Z561⟩,⟨Z1419,(R (R Z6330 u16 16) u80 80),Z1419,Z1419⟩,⟨Z2198,(R (R Z7640 u24 24) u58 58),Z2198,Z2198⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z926,Z5063,Z926,Z926⟩,⟨Z1637,(R (R Z6933 u16 16) u80 80),Z1637,Z1637⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z7834 u58 58),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z282,Z4151,Z282,Z282⟩,⟨Z1140,(R (R Z5281 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1838,(R Z7284 u58 58),Z1838,Z1838⟩,(R u113 Z2708 113)⟩,⟨⟨Z455,Z4514,Z455,Z455⟩,⟨Z1346,Z5658,Z1346,Z1346⟩,⟨(R u103 Z2004 103),(R (R Z7446 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R Z590 u16 16),Z4827,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u84 Z1456 84),(R (R Z6733 u16 16) u80 80),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2231,(R (R Z7681 u24 24) u64 64),Z2231,Z2231⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1019 84),Z5116,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7030 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2515 113)⟩,⟨⟨Z298,Z4210,Z298,Z298⟩,⟨Z1177,(R (R Z5450 u56 56) u120 120),Z1177,Z1177⟩,⟨Z1859,(R Z7369 u64 64),Z1859,Z1859⟩,(R Z2785 u126 126)⟩,⟨⟨(R Z507 u106 106),Z4599,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1370,(R (R Z5739 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2041,(R (R Z7463 u16 16) u80 80),Z2041,Z2041⟩,Z3325⟩,⟨⟨(R Z616 u80 80),Z4904,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2252 60),Z7733,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3710,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z745 u16 16),(R (R Z4962 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1531 93),Z6842,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2305 45),Z7769,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u84 Z181 84),Z4055,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1039 84),Z5211,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1787 u39 39),(R (R Z7173 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u113 Z2556 113)⟩,⟨⟨Z347,Z4351,Z347,Z347⟩,⟨(R u84 Z1238 84),Z5533,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1924,(R (R Z7416 u16 16) u80 80),Z1924,Z1924⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨Z546,Z4741,Z546,Z546⟩,⟨Z1404,(R (R Z6298 u16 16) u80 80),Z1404,Z1404⟩,⟨(R u109 Z2121 109),(R (R (R (R Z7487 u16 16) u58 58) u64 64) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z883,Z5015,Z883,Z883⟩,⟨(R u93 Z1591 93),Z6864,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2395 45),(R Z7802 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z256,(R (R Z4106 u56 56) u120 120),Z256,Z256⟩,⟨(R Z1116 u24 24),Z5247,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1826,(R (R Z7235 u24 24) u58 58),Z1826,Z1826⟩,(R u113 Z2613 113)⟩,⟨⟨(R Z400 u80 80),Z4434,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1309,(R (R Z5604 u56 56) u120 120),Z1309,Z1309⟩,⟨Z1962,(R (R Z7434 u16 16) u80 80),Z1962,Z1962⟩,(R Z3049 u124 124)⟩,⟨⟨Z565,Z4779,Z565,Z565⟩,⟨(R u60 Z1426 60),(R (R Z6342 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2211,(R Z7647 u24 24),Z2211,Z2211⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3859,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z957 u20 20),(R (R Z5069 u56 56) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1647,(R (R Z6938 u16 16) u80 80),Z1647,Z1647⟩,⟨(R u49 Z2490 49),(R (R Z7852 u58 58) u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z286,Z4167,Z286,Z286⟩,⟨Z1144,Z5418,Z1144,Z1144⟩,⟨Z1847,(R (R Z7296 u16 16) u80 80),Z1847,Z1847⟩,Z2734⟩,⟨⟨Z471,Z4531,Z471,Z471⟩,⟨Z1353,Z5674,Z1353,Z1353⟩,⟨(R u103 Z2010 103),(R (R (R Z7450 u16 16) u58 58) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u127 Z3246 127)⟩,⟨⟨Z595,Z4838,Z595,Z595⟩,⟨(R u29 Z1470 29),Z6756,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2238 u111 111),Z7697,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3575⟩⟩,⟨⟨⟨Z150,Z3982,Z150,Z150⟩,⟨(R u84 Z1023 84),Z5122,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1712,(R (R (R Z7070 u16 16) u24 24) u80 80),Z1712,Z1712⟩,(R u113 Z2519 113)⟩,⟨⟨Z314,Z4220,Z314,Z314⟩,⟨Z1186,(R (R Z5469 u56 56) u120 120),Z1186,Z1186⟩,⟨Z1863,(R Z7387 u64 64),Z1863,Z1863⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨(R Z511 u106 106),(R (R Z4606 u56 56) u120 120),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1381,(R (R Z5775 u56 56) u120 120),Z1381,Z1381⟩,⟨(R (R Z2051 u39 39) u56 56),(R (R Z7468 u16 16) u80 80),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,Z3339⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4910,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 (R u42 Z2256 42) 60),(R Z7738 u58 58),(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z692 u16 16),Z4924,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1503 29),(R Z6815 u58 58),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u60 Z2261 60),(R Z7745 u58 58),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R Z165 u20 20),Z4002,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1028 84),(R (R Z5134 u56 56) u120 120),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1735,(R (R Z7075 u16 16) u80 80),Z1735,Z1735⟩,(R u49 Z2526 49)⟩,⟨⟨(R u103 Z333 103),(R (R Z4240 u56 56) u120 120),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1196,(R (R Z5499 u56 56) u120 120),Z1196,Z1196⟩,⟨Z1869,(R (R Z7404 u16 16) u80 80),Z1869,Z1869⟩,(R u127 Z2831 127)⟩,⟨⟨Z529,(R (R Z4679 u56 56) u120 120),Z529,Z529⟩,⟨Z1386,(R (R Z5970 u16 16) u80 80),Z1386,Z1386⟩,⟨(R u103 Z2063 103),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3359⟩⟩,⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨(R Z771 u80 80),Z4979,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1554 29),Z6849,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2317 109),Z7776,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u84 Z187 84),Z4070,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u29 Z1056 29),Z5223,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z1808 103),(R (R Z7195 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u49 Z2578 49)⟩,⟨⟨Z366,(R (R Z4356 u56 56) u120 120),Z366,Z366⟩,⟨Z1254,(R (R Z5555 u56 56) u120 120),Z1254,Z1254⟩,⟨Z1937,(R (R (R Z7423 u16 16) u24 24) u80 80),Z1937,Z1937⟩,Z2999⟩,⟨⟨Z554,Z4756,Z554,Z554⟩,⟨Z1410,(R (R Z6313 u16 16) u80 80),Z1410,Z1410⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R Z7551 u64 64),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z908,(R (R Z5043 u56 56) u120 120),Z908,Z908⟩,⟨Z1606,(R Z6875 u58 58),Z1606,Z1606⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z7818,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z263,Z4130,Z263,Z263⟩,⟨Z1131,Z5262,Z1131,Z1131⟩,⟨Z1831,Z7259,Z1831,Z1831⟩,Z2628⟩,⟨⟨(R u1 Z408 1),Z4452,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1330 u58 58),(R (R Z5621 u56 56) u120 120),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z1969,(R (R Z7439 u16 16) u80 80),Z1969,Z1969⟩,(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩,⟨⟨Z574,(R (R Z4809 u56 56) u120 120),Z574,Z574⟩,⟨Z1442,(R Z6649 u64 64),Z1442,Z1442⟩,⟨Z2218,(R (R Z7659 u24 24) u64 64),Z2218,Z2218⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z969 84),(R (R Z5098 u56 56) u120 120),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1656 u80 80),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2508 113)⟩,⟨⟨Z291,(R (R Z4176 u56 56) u120 120),Z291,Z291⟩,⟨Z1165,Z5434,Z1165,Z1165⟩,⟨Z1852,(R (R Z7302 u16 16) u80 80),Z1852,Z1852⟩,(R u62 Z2754 62)⟩,⟨⟨Z488,(R (R Z4538 u56 56) u120 120),Z488,Z488⟩,⟨Z1358,Z5711,Z1358,Z1358⟩,⟨(R u103 Z2022 103),(R (R Z7455 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z606,(R (R Z4855 u56 56) u120 120),Z606,Z606⟩,⟨(R u29 Z1477 29),Z6771,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u42 Z2244 42),(R Z7711 u64 64),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z714,Z4928,Z714,Z714⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6830,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2286,(R Z7751 u58 58),Z2286,Z2286⟩⟩,⟨⟨(R u84 Z173 84),Z4027,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1032 84),Z5148,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1759 u106 106),(R (R Z7080 u16 16) u80 80),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u113 Z2549 113)⟩,⟨⟨Z340,Z4322,Z340,Z340⟩,⟨Z1200,Z5512,Z1200,Z1200⟩,⟨(R u45 Z1880 45),(R (R Z7409 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u113 Z2921 113)⟩,⟨⟨Z536,(R (R Z4695 u56 56) u120 120),Z536,Z536⟩,⟨Z1391,(R (R Z6174 u16 16) u80 80),Z1391,Z1391⟩,⟨Z2071,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2071,Z2071⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z830,(R (R Z4987 u56 56) u120 120),Z830,Z830⟩,⟨(R u29 Z1565 29),(R Z6855 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z7782,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨(R u65 Z221 65),Z4079,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),Z5230,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1819,(R (R Z7200 u16 16) u80 80),Z1819,Z1819⟩,(R u49 Z2589 49)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4386,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1286 93),Z5588,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1948 u46 46),(R (R (R Z7427 u16 16) u24 24) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u60 Z3008 60)⟩,⟨⟨Z558,(R (R Z4764 u56 56) u120 120),Z558,Z558⟩,⟨Z1414,(R (R Z6322 u16 16) u80 80),Z1414,Z1414⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R Z7575 u24 24) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z923 84),Z5060,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6924,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2475,(R Z7830 u58 58),Z2475,Z2475⟩⟩,⟨⟨Z276,Z4143,Z276,Z276⟩,⟨Z1135,(R (R Z5273 u56 56) u120 120),Z1135,Z1135⟩,⟨Z1835,Z7272,Z1835,Z1835⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u65 Z446 65),Z4491,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,Z5653,Z1343,Z1343⟩,⟨Z1973,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1973,Z1973⟩,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z581,Z4820,Z581,Z581⟩,⟨(R u84 Z1450 84),Z6722,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2225,(R Z7673 u24 24),Z2225,Z2225⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1016 84),Z5109,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7010,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2512 113)⟩,⟨⟨Z295,Z4203,Z295,Z295⟩,⟨(R Z1171 u24 24),Z5443,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1856,(R Z7332 u24 24),Z1856,Z1856⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z499,(R (R Z4575 u56 56) u120 120),Z499,Z499⟩,⟨Z1365,Z5720,Z1365,Z1365⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,Z3318⟩,⟨⟨(R Z613 u80 80),(R (R Z4872 u56 56) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1486 93),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2248 60),(R Z7724 u58 58),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z721 u80 80),Z4956,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1527 93),Z6839,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7758 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4035 u56 56) u120 120),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1036 84),(R (R Z5179 u56 56) u120 120),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1763 u106 106),(R Z7155 u58 58),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u113 Z2553 113)⟩,⟨⟨(R u103 Z344 103),Z4346,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u84 Z1232 84),Z5526,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 Z1906 109),(R (R Z7413 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z543,Z4738,Z543,Z543⟩,⟨Z1400,Z6262,Z1400,Z1400⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R (R Z7483 u16 16) u58 58) u80 80),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5006,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),(R Z6860 u58 58),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2381 u106 106) u126 126),Z7797,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z244,Z4088,Z244,Z244⟩,⟨Z1102,Z5238,Z1102,Z1102⟩,⟨Z1823,(R Z7230 u24 24),Z1823,Z1823⟩,(R u113 Z2604 113)⟩,⟨⟨Z391,Z4422,Z391,Z391⟩,⟨(R u93 Z1299 93),Z5599,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1957,(R (R (R (R Z7431 u16 16) u24 24) u58 58) u80 80),Z1957,Z1957⟩,(R u127 Z3042 127)⟩,⟨⟨Z562,Z4772,Z562,Z562⟩,⟨(R u60 Z1420 60),(R (R (R Z6337 u16 16) u58 58) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2199,(R Z7641 u24 24),Z2199,Z2199⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3841,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z927,Z5064,Z927,Z927⟩,⟨Z1641,(R (R (R Z6934 u16 16) u24 24) u80 80),Z1641,Z1641⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z7836 u64 64),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z283,Z4154,Z283,Z283⟩,⟨Z1141,Z5298,Z1141,Z1141⟩,⟨Z1840,(R (R Z7291 u58 58) u64 64),Z1840,Z1840⟩,(R u113 Z2714 113)⟩,⟨⟨Z459,Z4518,Z459,Z459⟩,⟨Z1347,(R (R Z5659 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u103 Z2006 103),(R (R Z7447 u16 16) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩,⟨⟨(R Z591 u16 16),Z4829,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1462 u124 124),(R Z6745 u58 58),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2235,(R (R (R Z7686 u24 24) u58 58) u64 64),Z2235,Z2235⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1020 84),Z5117,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7053 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2516 113)⟩,⟨⟨Z299,Z4211,Z299,Z299⟩,⟨Z1180,Z5458,Z1180,Z1180⟩,⟨Z1860,Z7372,Z1860,Z1860⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R Z508 u106 106),Z4600,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1374,(R (R Z5743 u56 56) u120 120),Z1374,Z1374⟩,⟨Z2043,(R (R (R Z7465 u16 16) u58 58) u80 80),Z2043,Z2043⟩,Z3327⟩,⟨⟨(R Z617 u80 80),Z4906,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z6785 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u42 Z2253 42),Z7734,(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3712,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z746 u16 16),Z4966,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1532 93),Z6843,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2308 45),Z7770,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z182,Z4062,Z182,Z182⟩,⟨(R u84 Z1040 84),Z5213,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1788 u39 39),Z7180,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2557 113)⟩,⟨⟨Z353,Z4352,Z353,Z353⟩,⟨(R u84 Z1239 84),Z5536,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1928,(R (R Z7418 u16 16) u80 80),Z1928,Z1928⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z547,(R (R Z4747 u56 56) u120 120),Z547,Z547⟩,⟨Z1406,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1406,Z1406⟩,⟨(R u109 Z2122 109),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z904 u20 20),Z5016,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z6866 u58 58),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2435,Z7803,Z2435,Z2435⟩⟩,⟨⟨Z258,(R (R Z4107 u56 56) u120 120),Z258,Z258⟩,⟨(R Z1119 u24 24),Z5249,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1827,Z7240,Z1827,Z1827⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z401 u80 80),Z4436,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1315,Z5612,Z1315,Z1315⟩,⟨Z1963,(R (R Z7435 u16 16) u80 80),Z1963,Z1963⟩,(R u60 Z3060 60)⟩,⟨⟨Z567,(R (R Z4780 u56 56) u120 120),Z567,Z567⟩,⟨(R u60 Z1429 60),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2212,(R (R Z7649 u24 24) u58 58),Z2212,Z2212⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z958 u20 20),Z5089,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1650,(R (R Z6939 u16 16) u80 80),Z1650,Z1650⟩,(R u49 Z2497 49)⟩,⟨⟨Z287,Z4171,Z287,Z287⟩,⟨Z1145,Z5420,Z1145,Z1145⟩,⟨Z1848,(R (R Z7298 u16 16) u80 80),Z1848,Z1848⟩,(R u62 Z2742 62)⟩,⟨⟨(R u42 Z472 42),Z4534,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1354,Z5675,Z1354,Z1354⟩,⟨(R u103 Z2013 103),(R (R Z7451 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u127 Z3255 127)⟩,⟨⟨Z599,Z4839,Z599,Z599⟩,⟨(R u29 Z1471 29),Z6758,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2240 u111 111),Z7699,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3578⟩⟩,⟨⟨⟨Z159,Z3983,Z159,Z159⟩,⟨(R u84 Z1024 84),(R (R Z5123 u56 56) u120 120),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u42 Z1723 42),(R (R Z7071 u16 16) u80 80),(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R u113 Z2521 113)⟩,⟨⟨Z328,Z4231,Z328,Z328⟩,⟨Z1187,Z5476,Z1187,Z1187⟩,⟨Z1865,(R (R Z7396 u58 58) u64 64),Z1865,Z1865⟩,(R (R Z2813 u39 39) u63 63)⟩,⟨⟨Z512,(R (R Z4607 u56 56) u120 120),Z512,Z512⟩,⟨Z1382,(R (R Z5779 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u103 Z2057 103),(R (R Z7469 u16 16) u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3341⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4911,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z6789 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u42 Z2257 42),(R Z7740 u64 64),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z693 u16 16) u46 46),Z4925,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6823 u24 24),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2273,(R Z7747 u64 64),Z2273,Z2273⟩⟩,⟨⟨(R Z166 u20 20),Z4006,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1029 84),Z5138,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1750,(R (R Z7076 u16 16) u80 80),Z1750,Z1750⟩,(R u49 Z2528 49)⟩,⟨⟨Z334,Z4314,Z334,Z334⟩,⟨Z1197,Z5509,Z1197,Z1197⟩,⟨Z1870,(R (R Z7405 u16 16) u80 80),Z1870,Z1870⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨Z530,(R (R Z4680 u56 56) u120 120),Z530,Z530⟩,⟨Z1388,(R Z6026 u64 64),Z1388,Z1388⟩,⟨(R u103 Z2065 103),(R (R Z7474 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4980,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1555 29),Z6850,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2322 109),Z7777,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z189,Z4071,Z189,Z189⟩,⟨(R u93 Z1070 93),Z5224,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1809 103),(R (R Z7196 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u49 Z2579 49)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4370,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1255 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1940,(R (R (R Z7424 u16 16) u24 24) u80 80),Z1940,Z1940⟩,(R u60 Z3002 60)⟩,⟨⟨Z555,Z4757,Z555,Z555⟩,⟨Z1411,(R (R Z6314 u16 16) u80 80),Z1411,Z1411⟩,⟨(R (R u42 Z2158 42) u46 46),(R Z7558 u58 58),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z920 84),(R (R Z5047 u56 56) u120 120),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6877 u64 64),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z7820 u58 58),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z267,Z4134,Z267,Z267⟩,⟨Z1132,Z5263,Z1132,Z1132⟩,⟨Z1832,(R Z7264 u64 64),Z1832,Z1832⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨(R u65 Z434 65),(R (R Z4454 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1335,Z5638,Z1335,Z1335⟩,⟨Z1970,(R (R Z7440 u16 16) u80 80),Z1970,Z1970⟩,(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩,⟨⟨Z575,Z4813,Z575,Z575⟩,⟨(R u84 Z1444 84),(R Z6670 u64 64),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2219,(R (R Z7666 u24 24) u64 64),Z2219,Z2219⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z970 84),Z5102,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1657 u80 80),Z6986,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u113 Z2509 113)⟩,⟨⟨Z292,Z4194,Z292,Z292⟩,⟨Z1167,Z5437,Z1167,Z1167⟩,⟨Z1853,(R (R Z7305 u16 16) u80 80),Z1853,Z1853⟩,Z2770⟩,⟨⟨Z491,(R (R Z4539 u56 56) u120 120),Z491,Z491⟩,⟨Z1359,Z5712,Z1359,Z1359⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z7457 u16 16) u80 80),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R u127 Z3300 127)⟩,⟨⟨Z607,Z4859,Z607,Z607⟩,⟨(R (R u29 Z1483 29) u61 61),Z6774,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u60 (R u42 Z2245 42) 60),(R Z7715 u58 58),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3674,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z718 u80 80),(R (R Z4933 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1508 29),Z6831,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7753 u64 64),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩⟩,⟨⟨Z174,Z4031,Z174,Z174⟩,⟨(R u84 Z1033 84),(R (R Z5153 u56 56) u120 120),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1760 u106 106),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u113 Z2550 113)⟩,⟨⟨(R u103 Z341 103),Z4326,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u84 Z1228 84),Z5516,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z1894 u39 39),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u113 Z2927 113)⟩,⟨⟨Z539,(R (R Z4696 u56 56) u120 120),Z539,Z539⟩,⟨Z1394,Z6202,Z1394,Z1394⟩,⟨Z2074,(R (R (R Z7480 u16 16) u58 58) u80 80),Z2074,Z2074⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4991,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),Z6856,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2357 109),(R Z7786 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z226 65),Z4083,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1820,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1820,Z1820⟩,(R u49 Z2591 49)⟩,⟨⟨Z380,Z4403,Z380,Z380⟩,⟨(R u93 Z1287 93),Z5592,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1949 u46 46),(R (R (R Z7428 u16 16) u24 24) u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u60 Z3009 60)⟩,⟨⟨Z559,Z4769,Z559,Z559⟩,⟨Z1416,(R (R Z6326 u16 16) u80 80),Z1416,Z1416⟩,⟨Z2189,(R Z7576 u24 24),Z2189,Z2189⟩,Z3489⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,⟨(R u84 Z924 84),Z5061,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6927,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2478,(R (R Z7831 u58 58) u64 64),Z2478,Z2478⟩⟩,⟨⟨Z277,Z4146,Z277,Z277⟩,⟨Z1136,Z5279,Z1136,Z1136⟩,⟨Z1836,(R Z7280 u58 58),Z1836,Z1836⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z447 65),Z4496,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1344,Z5654,Z1344,Z1344⟩,⟨Z1974,(R (R Z7444 u16 16) u80 80),Z1974,Z1974⟩,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z585,Z4821,Z585,Z585⟩,⟨Z1451,Z6725,Z1451,Z1451⟩,⟨Z2229,(R (R Z7677 u24 24) u64 64),Z2229,Z2229⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1017 84),Z5110,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7021 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2513 113)⟩,⟨⟨Z296,Z4206,Z296,Z296⟩,⟨(R Z1172 u24 24),Z5444,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1857,(R Z7341 u24 24),Z1857,Z1857⟩,(R Z2783 u120 120)⟩,⟨⟨Z502,(R (R Z4576 u56 56) u120 120),Z502,Z502⟩,⟨Z1368,(R (R Z5721 u56 56) u120 120),Z1368,Z1368⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z7461 u16 16) u80 80),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z3319⟩,⟨⟨(R Z614 u80 80),(R (R Z4890 u56 56) u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2249,(R Z7730 u58 58),Z2249,Z2249⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z722,Z4960,Z722,Z722⟩,⟨(R u93 Z1528 93),Z6840,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2302 45),(R Z7760 u58 58),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u84 Z179 84),Z4051,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1037 84),(R (R Z5183 u56 56) u120 120),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1765,(R Z7157 u64 64),Z1765,Z1765⟩,(R u113 Z2554 113)⟩,⟨⟨(R u103 Z345 103),Z4349,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u84 Z1233 84),Z5527,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7414 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2939 113)⟩,⟨⟨Z544,Z4739,Z544,Z544⟩,⟨Z1401,Z6270,Z1401,Z1401⟩,⟨(R u45 (R u42 Z2089 42) 45),(R (R Z7484 u16 16) u80 80),(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5007,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z6862 u64 64),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2383 45),Z7798,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z247,Z4099,Z247,Z247⟩,⟨Z1113,Z5242,Z1113,Z1113⟩,⟨Z1824,(R Z7231 u24 24),Z1824,Z1824⟩,(R u113 Z2605 113)⟩,⟨⟨Z395,Z4426,Z395,Z395⟩,⟨Z1304,Z5602,Z1304,Z1304⟩,⟨Z1960,(R (R (R Z7432 u16 16) u24 24) u80 80),Z1960,Z1960⟩,(R u127 Z3043 127)⟩,⟨⟨Z563,Z4773,Z563,Z563⟩,⟨(R u60 Z1423 60),(R (R (R Z6338 u16 16) u58 58) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2209,(R (R Z7642 u24 24) u64 64),Z2209,Z2209⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z934,Z5067,Z934,Z934⟩,⟨Z1643,(R (R Z6935 u16 16) u80 80),Z1643,Z1643⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z7840 u58 58),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z284,Z4155,Z284,Z284⟩,⟨Z1142,(R (R Z5299 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1845,(R (R Z7294 u16 16) u80 80),Z1845,Z1845⟩,(R u113 Z2720 113)⟩,⟨⟨Z460,Z4519,Z460,Z460⟩,⟨Z1348,Z5667,Z1348,Z1348⟩,⟨(R u103 Z2007 103),(R (R Z7448 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u127 Z3242 127)⟩,⟨⟨Z593,Z4833,Z593,Z593⟩,⟨(R u29 Z1468 29),(R (R Z6749 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2236 u111 111),Z7690,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3975,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1021 84),Z5118,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7068 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2517 113)⟩,⟨⟨Z300,Z4218,Z300,Z300⟩,⟨Z1181,Z5459,Z1181,Z1181⟩,⟨Z1861,(R Z7376 u64 64),Z1861,Z1861⟩,Z2787⟩,⟨⟨(R Z509 u106 106),Z4603,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1375,(R (R Z5757 u56 56) u120 120),Z1375,Z1375⟩,⟨Z2045,(R (R Z7466 u16 16) u80 80),Z2045,Z2045⟩,Z3333⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4907,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),(R (R Z6786 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 (R u42 Z2254 42) 60),Z7735,(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z747 u16 16),Z4968,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1534 93),(R Z6845 u58 58),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z7771,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩⟩,⟨⟨(R u84 Z184 84),Z4063,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1041 84),Z5217,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1789,(R (R (R Z7190 u16 16) u24 24) u80 80),Z1789,Z1789⟩,(R u113 Z2558 113)⟩,⟨⟨Z354,(R (R Z4353 u56 56) u120 120),Z354,Z354⟩,⟨Z1241,Z5537,Z1241,Z1241⟩,⟨Z1930,(R (R Z7419 u16 16) u80 80),Z1930,Z1930⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨Z548,Z4751,Z548,Z548⟩,⟨Z1407,(R (R Z6306 u16 16) u80 80),Z1407,Z1407⟩,⟨(R u109 Z2128 109),(R Z7501 u24 24),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z905 u20 20),(R (R Z5017 u56 56) u120 120),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1593 93),(R Z6868 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2440,(R Z7805 u58 58),Z2440,Z2440⟩⟩,⟨⟨Z259,(R (R Z4108 u56 56) u120 120),Z259,Z259⟩,⟨Z1122,(R (R Z5254 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1828,Z7248,Z1828,Z1828⟩,(R u113 Z2615 113)⟩,⟨⟨(R Z403 u80 80),Z4446,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1318,(R (R Z5613 u56 56) u120 120),Z1318,Z1318⟩,⟨Z1965,(R (R Z7436 u16 16) u80 80),Z1965,Z1965⟩,(R u60 Z3061 60)⟩,⟨⟨Z568,Z4800,Z568,Z568⟩,⟨(R u60 Z1432 60),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2213,(R Z7653 u24 24),Z2213,Z2213⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z959 u20 20),Z5090,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1653 u80 80),(R (R Z6941 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u49 Z2505 49)⟩,⟨⟨Z288,(R (R Z4173 u56 56) u120 120),Z288,Z288⟩,⟨Z1146,Z5426,Z1146,Z1146⟩,⟨Z1849,(R (R Z7299 u16 16) u80 80),Z1849,Z1849⟩,Z2744⟩,⟨⟨(R u42 Z475 42),Z4535,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1355,(R (R Z5676 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u103 Z2015 103),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨Z600,Z4844,Z600,Z600⟩,⟨(R u29 Z1473 29),(R Z6761 u58 58),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2241 u111 111),Z7706,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3579⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3990,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1025 84),Z5127,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u42 Z1726 42),(R (R Z7072 u16 16) u80 80),(R u42 Z1726 42),(R u42 Z1726 42)⟩,Z2522⟩,⟨⟨Z329,Z4235,Z329,Z329⟩,⟨Z1190,(R (R Z5477 u56 56) u120 120),Z1190,Z1190⟩,⟨Z1866,(R (R (R Z7399 u16 16) u24 24) u80 80),Z1866,Z1866⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z518,(R (R Z4608 u56 56) u120 120),Z518,Z518⟩,⟨Z1383,(R (R Z5803 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u103 Z2058 103),(R (R Z7470 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3351⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4916,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,(R (R (R Z6790 u16 16) u58 58) u80 80),Z1500,Z1500⟩,⟨(R u60 (R u42 Z2258 42) 60),Z7741,(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z4926,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1505 29),(R Z6824 u24 24),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2275,Z7748,Z2275,Z2275⟩⟩,⟨⟨(R Z167 u20 20),Z4007,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1030 84),Z5142,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1751,(R (R Z7077 u16 16) u80 80),Z1751,Z1751⟩,(R u49 Z2529 49)⟩,⟨⟨(R u103 Z335 103),Z4318,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1198,Z5510,Z1198,Z1198⟩,⟨Z1871,(R (R Z7406 u16 16) u80 80),Z1871,Z1871⟩,Z2893⟩,⟨⟨Z531,(R (R Z4693 u56 56) u120 120),Z531,Z531⟩,⟨Z1389,(R (R Z6042 u16 16) u80 80),Z1389,Z1389⟩,⟨Z2067,(R (R (R Z7476 u16 16) u58 58) u80 80),Z2067,Z2067⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4981,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u29 Z1556 29),Z6851,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2324 109),(R Z7779 u58 58),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z195 1),Z4075,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),Z5226,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1815,(R (R Z7197 u16 16) u80 80),Z1815,Z1815⟩,(R u49 Z2587 49)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4374,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1261 29),(R (R Z5577 u56 56) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1943,(R (R (R Z7425 u16 16) u24 24) u80 80),Z1943,Z1943⟩,(R u60 Z3003 60)⟩,⟨⟨Z556,Z4758,Z556,Z556⟩,⟨Z1412,(R (R Z6318 u16 16) u80 80),Z1412,Z1412⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R Z7567 u24 24),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z921 84),Z5058,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6878 u58 58),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2472,(R Z7822 u64 64),Z2472,Z2472⟩⟩,⟨⟨Z270,Z4139,Z270,Z270⟩,⟨Z1133,(R (R Z5264 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1833,Z7266,Z1833,Z1833⟩,(R u84 Z2664 84)⟩,⟨⟨(R u65 Z440 65),(R (R Z4456 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1336,(R (R Z5639 u56 56) u120 120),Z1336,Z1336⟩,⟨Z1971,(R (R (R Z7441 u16 16) u58 58) u80 80),Z1971,Z1971⟩,(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩,⟨⟨Z579,Z4814,Z579,Z579⟩,⟨Z1445,(R (R Z6716 u16 16) u80 80),Z1445,Z1445⟩,⟨Z2223,(R (R Z7670 u24 24) u58 58),Z2223,Z2223⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z979,Z5103,Z979,Z979⟩,⟨(R Z1658 u80 80),Z6987,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u113 Z2510 113)⟩,⟨⟨Z293,Z4195,Z293,Z293⟩,⟨(R Z1169 u24 24),Z5438,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1854,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1854,Z1854⟩,Z2779⟩,⟨⟨Z496,Z4555,Z496,Z496⟩,⟨Z1360,(R (R Z5713 u56 56) u120 120),Z1360,Z1360⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R (R Z7458 u16 16) u58 58) u80 80),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z611,Z4863,Z611,Z611⟩,⟨(R u93 Z1484 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u42 Z2246 42),Z7718,(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z719 u80 80),Z4953,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6833,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2291 u106 106) u124 124),Z7754,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩⟩,⟨⟨(R u84 Z175 84),Z4032,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1034 84),Z5159,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1761,(R (R Z7115 u24 24) u58 58),Z1761,Z1761⟩,(R u113 Z2551 113)⟩,⟨⟨(R u103 Z342 103),Z4327,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1229,(R (R Z5517 u56 56) u120 120),Z1229,Z1229⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z541,Z4734,Z541,Z541⟩,⟨Z1395,Z6210,Z1395,Z1395⟩,⟨(R Z2082 u120 120),(R (R Z7481 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4993,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),Z6857,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2359 109),(R Z7790 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z227 65),Z4086,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1091,Z5236,Z1091,Z1091⟩,⟨Z1821,(R Z7228 u24 24),Z1821,Z1821⟩,(R u113 Z2602 113)⟩,⟨⟨Z382,Z4404,Z382,Z382⟩,⟨(R u93 Z1292 93),Z5593,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1951,(R (R (R Z7429 u16 16) u24 24) u80 80),Z1951,Z1951⟩,(R u127 Z3037 127)⟩,⟨⟨Z560,Z4770,Z560,Z560⟩,⟨(R u60 Z1417 60),(R (R Z6329 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2197,(R Z7624 u58 58),Z2197,Z2197⟩,Z3491⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,⟨(R u84 Z925 84),Z5062,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6932 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2482 u111 111),(R Z7832 u64 64),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z281,Z4147,Z281,Z281⟩,⟨Z1137,Z5280,Z1137,Z1137⟩,⟨Z1837,(R Z7282 u64 64),Z1837,Z1837⟩,(R u49 Z2693 49)⟩,⟨⟨(R u65 Z452 65),(R (R Z4498 u56 56) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1345,Z5657,Z1345,Z1345⟩,⟨Z1976,(R (R Z7445 u16 16) u80 80),Z1976,Z1976⟩,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R Z588 u16 16),(R (R Z4822 u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u84 Z1453 84),Z6726,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2230,(R (R Z7679 u24 24) u58 58),Z2230,Z2230⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1018 84),(R (R Z5111 u56 56) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7028 u58 58),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2514 113)⟩,⟨⟨Z297,Z4207,Z297,Z297⟩,⟨(R Z1173 u24 24),Z5449,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1858,Z7345,Z1858,Z1858⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z506,Z4598,Z506,Z506⟩,⟨Z1369,Z5738,Z1369,Z1369⟩,⟨Z2030,(R (R Z7462 u16 16) u80 80),Z2030,Z2030⟩,Z3320⟩,⟨⟨Z615,(R (R Z4894 u56 56) u120 120),Z615,Z615⟩,⟨(R u93 Z1489 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2250 60),(R (R Z7731 u58 58) u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z724,Z4961,Z724,Z724⟩,⟨(R u93 Z1529 93),Z6841,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2303 45),(R Z7762 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z180,Z4054,Z180,Z180⟩,⟨(R u84 Z1038 84),Z5210,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1786 u39 39),(R Z7164 u58 58),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u113 Z2555 113)⟩,⟨⟨(R u103 Z346 103),Z4350,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1235,(R (R Z5528 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7415 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R Z2942 u125 125)⟩,⟨⟨Z545,Z4740,Z545,Z545⟩,⟨Z1403,(R (R Z6294 u16 16) u80 80),Z1403,Z1403⟩,⟨(R u45 Z2096 45),(R (R (R Z7486 u16 16) u58 58) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5008 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),Z6863,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2386 45),(R Z7800 u58 58),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z250,Z4104,Z250,Z250⟩,⟨Z1114,(R (R Z5243 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1825,(R Z7232 u24 24),Z1825,Z1825⟩,(R u113 Z2612 113)⟩,⟨⟨Z398,Z4427,Z398,Z398⟩,⟨Z1307,Z5603,Z1307,Z1307⟩,⟨Z1961,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z1961,Z1961⟩,(R u127 Z3044 127)⟩,⟨⟨Z564,Z4775,Z564,Z564⟩,⟨Z1425,(R (R Z6341 u16 16) u80 80),Z1425,Z1425⟩,⟨Z2210,(R Z7646 u24 24),Z2210,Z2210⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z936,Z5068,Z936,Z936⟩,⟨Z1645,(R (R Z6936 u16 16) u80 80),Z1645,Z1645⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z7841 u58 58) u64 64),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z285,Z4166,Z285,Z285⟩,⟨Z1143,(R (R Z5303 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1846,(R (R (R Z7295 u16 16) u24 24) u80 80),Z1846,Z1846⟩,(R Z2731 u125 125)⟩,⟨⟨(R u42 Z469 42),Z4530,(R u42 Z469 42),(R u42 Z469 42)⟩,⟨Z1352,(R (R Z5668 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u103 Z2009 103),(R (R Z7449 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u127 Z3244 127)⟩,⟨⟨Z594,(R (R Z4834 u56 56) u120 120),Z594,Z594⟩,⟨(R u29 Z1469 29),Z6755,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2237 u111 111),Z7692,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3574⟩⟩,⟨⟨⟨Z141,Z3979,Z141,Z141⟩,⟨(R u84 Z1022 84),Z5121,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7069 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2518 113)⟩,⟨⟨Z308,Z4219,Z308,Z308⟩,⟨Z1184,(R (R Z5460 u56 56) u120 120),Z1184,Z1184⟩,⟨Z1862,(R Z7382 u64 64),Z1862,Z1862⟩,(R (R (R Z2808 u39 39) u56 56) u63 63)⟩,⟨⟨(R Z510 u106 106),Z4604,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1380,Z5774,Z1380,Z1380⟩,⟨Z2048,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2048,Z2048⟩,Z3337⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4908,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u42 Z2255 42),Z7736,(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3715,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z748 u16 16),Z4973,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1552 u126 126),(R Z6847 u64 64),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2314 109),(R Z7773 u58 58),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z185,Z4066,Z185,Z185⟩,⟨Z1042,(R (R Z5218 u56 56) u120 120),Z1042,Z1042⟩,⟨(R u103 Z1796 103),(R (R Z7191 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2574⟩,⟨⟨Z357,(R (R Z4354 u56 56) u120 120),Z357,Z357⟩,⟨(R u84 Z1244 84),(R (R Z5538 u56 56) u120 120),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1931,(R (R (R Z7420 u16 16) u58 58) u80 80),Z1931,Z1931⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨Z550,Z4753,Z550,Z550⟩,⟨Z1408,(R (R Z6309 u16 16) u80 80),Z1408,Z1408⟩,⟨(R Z2133 u106 106),(R (R Z7509 u24 24) u58 58),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z906 u20 20),(R (R Z5025 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6869,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z7807 u64 64),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨Z261,Z4122,Z261,Z261⟩,⟨Z1124,Z5258,Z1124,Z1124⟩,⟨Z1829,Z7251,Z1829,Z1829⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z404 u80 80),Z4450,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1321,Z5619,Z1321,Z1321⟩,⟨Z1967,(R (R Z7437 u16 16) u80 80),Z1967,Z1967⟩,(R u60 Z3062 60)⟩,⟨⟨Z569,Z4802,Z569,Z569⟩,⟨Z1440,(R Z6558 u58 58),Z1440,Z1440⟩,⟨Z2214,(R Z7655 u24 24),Z2214,Z2214⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3864,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z960 u20 20),Z5091,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1654,(R (R (R Z6943 u16 16) u58 58) u80 80),Z1654,Z1654⟩,(R u113 Z2506 113)⟩,⟨⟨Z289,(R (R Z4174 u56 56) u120 120),Z289,Z289⟩,⟨Z1147,(R (R Z5427 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1850,(R (R Z7300 u16 16) u80 80),Z1850,Z1850⟩,(R u62 Z2751 62)⟩,⟨⟨(R u42 Z478 42),Z4536,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1356,(R (R Z5694 u56 56) u120 120),Z1356,Z1356⟩,⟨(R u103 Z2016 103),(R (R Z7453 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z601,(R (R Z4845 u56 56) u120 120),Z601,Z601⟩,⟨(R u29 Z1474 29),(R Z6763 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2242,Z7707,Z2242,Z2242⟩,Z3589⟩⟩,⟨⟨⟨Z163,Z3991,Z163,Z163⟩,⟨(R u84 Z1026 84),Z5128,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u42 Z1729 42),(R (R Z7073 u16 16) u80 80),(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u49 Z2523 49)⟩,⟨⟨(R u103 Z330 103),(R (R Z4238 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1193,Z5494,Z1193,Z1193⟩,⟨Z1867,(R (R Z7400 u16 16) u80 80),Z1867,Z1867⟩,(R u103 Z2829 103)⟩,⟨⟨Z519,Z4674,Z519,Z519⟩,⟨Z1384,(R (R Z5807 u56 56) u120 120),Z1384,Z1384⟩,⟨(R u103 Z2060 103),(R (R (R Z7471 u16 16) u58 58) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3352⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4917 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),(R (R Z6791 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2259 60),Z7742,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28064 ok28064)
