import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s19911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362968140) (lf 57349) (lf 57349)) (node (lf 64324987297813) (lf 96768029392916) (lf 64324987297813) (lf 64324987297813)) (lf 2023655) (lf 3293509)) (node (node (lf 13490004103) (lf 17181925396) (lf 13490004103) (lf 13490004103)) (node (lf 4094074925) (lf 7674728330355460833316) (lf 4094074925) (lf 4094074925)) (lf 17114718443) (lf 131948911853603)) (node (node (lf 1810573) (lf 16845275224) (lf 1810573) (lf 1810573)) (node (lf 1044949476249731208) (lf 1044949474571255888) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 135805189939383) (lf 11543085096)) (node (node (lf 24741897609229) (lf 1153011673955860492) (lf 24741897609229) (lf 24741897609229)) (lf 23086178376) (lf 3162383) (lf 7379517383576880857140))) (node (node (node (lf 1335435) (lf 17047617648) (lf 1335435) (lf 1335435)) (node (lf 65424633159703) (lf 140749836845076) (lf 65424633159703) (lf 65424633159703)) (lf 136905372803273) (lf 3178857)) (node (node (lf 13758472331) (lf 140754334023716) (lf 13758472331) (lf 13758472331)) (node (lf 21475369020) (lf 1071946878650351652) (lf 21475369020) (lf 21475369020)) (lf 141303419363561) (lf 139650057658420)) (node (node (lf 88255274378863047984037892) (lf 17181925492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323533) (lf 17181311092) (lf 130306155323533) (lf 130306155323533)) (lf 2056427) (lf 13422362664)) (node (node (lf 130303739076749) (lf 6051207674188580175886) (lf 130303739076749) (lf 130303739076749)) (lf 876645) (lf 3293463) (lf 9298077846437966217268))) (node (node (node (lf 11074117765) (lf 1130533257969762312) (lf 11074117765) (lf 11074117765)) (node (lf 9076626847213796245654) (lf 7674593214670058078230) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 68727060930605) (lf 3457393)) (node (node (lf 44531361882121) (lf 138004279984232) (lf 44531361882121) (lf 44531361882121)) (node (lf 1026932878649892996) (lf 1107982276497424422) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 8892402629997261095088) (lf 17047404707)) (node (node (lf 88858040197222780681601030) (lf 936845488643768328) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1712209) (lf 8560226106682844512324) (lf 1712209) (lf 1712209)) (lf 9445881521099734106302) (lf 2080808)) (node (node (lf 131403519221927) (lf 1153011674090078222) (lf 131403519221927) (lf 131403519221927)) (lf 1089999768121016482) (lf 3457321) (lf 1144024268729286710))) (node (node (node (lf 1171591) (lf 137998239465486) (lf 1171591) (lf 1171591)) (node (lf 172627352502314) (lf 9076545771971115532324) (lf 172627352502314) (lf 172627352502314)) (lf 130307497500845) (lf 3391869)) (node (node (lf 3691175955) (lf 1130531062973005892) (lf 3691175955) (lf 3691175955)) (node (lf 48933166948361) (lf 9076861025044543668262) (lf 48933166948361) (lf 48933166948361)) (lf 13724904574675183108148) (lf 117659824193552)) (node (node (lf 57727112241161) (lf 74774576037896) (lf 57727112241161) (lf 57727112241161)) (node (lf 16309182611) (lf 17180819544) (lf 16309182611) (lf 16309182611)) (lf 3219847) (lf 8855392013067104190508)) (node (node (lf 16107577516) (lf 1062946278613024782) (lf 16107577516) (lf 16107577516)) (lf 15906676901) (lf 3359035) (lf 16107044928)))) (node (node (node (node (lf 155655) (lf 17047322700) (lf 155655) (lf 155655)) (node (lf 846777897163571364) (lf 90165859352596) (lf 846777897163571364) (lf 846777897163571364)) (lf 62129453998121) (lf 3178833)) (node (node (lf 1006739467) (lf 1130534358420930582) (lf 1006739467) (lf 1006739467)) (node (lf 1548469) (lf 882795694703280164) (lf 1548469) (lf 1548469)) (lf 16040911023) (lf 94568939257900)) (node (node (lf 19193315342) (lf 1130534363923857512) (lf 19193315342) (lf 19193315342)) (node (lf 1663115) (lf 1107999869354557520) (lf 1663115) (lf 1663115)) (lf 141303956300009) (lf 954862082686615592)) (node (node (lf 11068532857727317475340) (lf 140749300662284) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 2056413) (lf 3375377) (lf 8855256909476329340980))) (node (node (node (lf 1409359877) (lf 1130480481410842632) (lf 1409359877) (lf 1409359877)) (node (lf 105015777091751) (lf 17180819476) (lf 105015777091751) (lf 105015777091751)) (lf 1117020816129425608) (lf 3309929)) (node (node (lf 918828891447050372) (lf 1130517866820010022) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 46734412161093) (lf 9076843009546522525732) (lf 46734412161093) (lf 46734412161093)) (lf 141303419347177) (lf 1335360)) (node (node (lf 125906229502117) (lf 1153003977105915912) (lf 125906229502117) (lf 125906229502117)) (node (lf 8707854109071898132676) (lf 882806689819557944) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 208915598770236) (lf 139651399090216)) (node (node (lf 8707709974640019669132) (lf 7674521152677973508110) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 942183) (lf 3490079) (lf 14362771508))) (node (node (node (lf 1105927) (lf 140754333794312) (lf 1105927) (lf 1105927)) (node (lf 35737953558581) (lf 1153022669743390742) (lf 35737953558581) (lf 35737953558581)) (lf 110016382146554406048989228) (lf 3309941)) (node (node (lf 1225023080250834952) (lf 138005219508342) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1892553) (lf 1153022670817132582) (lf 1892553) (lf 1892553)) (lf 1990771) (lf 16912769148)) (node (node (lf 88859811120685952352403462) (lf 140749300629512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62127843385361) (lf 9076861041537218084932) (lf 62127843385361) (lf 62127843385361)) (lf 141304359002361) (lf 7379508371979579588652)) (node (node (lf 105015105872015) (lf 7674593210272011567118) (lf 105015105872015) (lf 105015105872015)) (lf 7047258181) (lf 3359023) (lf 16644489270))) (node (node (node (lf 1122313) (lf 1130538755930636302) (lf 1122313) (lf 1122313)) (node (lf 2056381) (lf 936845490522816548) (lf 2056381) (lf 2056381)) (lf 9298226494919463764140) (lf 3539325)) (node (node (lf 14429642899) (lf 1130538759554515012) (lf 14429642899) (lf 14429642899)) (node (lf 57729796874249) (lf 936849889374634040) (lf 57729796874249) (lf 57729796874249)) (lf 1684411689229664310) (lf 14361821200)) (node (node (lf 57728185999369) (lf 9076861008551869251592) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327403610133) (lf 140753326997612) (lf 64327403610133) (lf 64327403610133)) (lf 3318163) (lf 138550008840236)) (node (node (lf 12148170899) (lf 1153022669206519822) (lf 12148170899) (lf 12148170899)) (lf 7449944167) (lf 3350935) (lf 7822338331533634011208)))) (node (node (node (node (lf 1106053) (lf 16644735060) (lf 1106053) (lf 1106053)) (node (lf 103366241173668) (lf 1107975676205760532) (lf 103366241173668) (lf 103366241173668)) (lf 13282128667113555558440) (lf 3342681)) (node (node (lf 13624254603) (lf 1130504672546062372) (lf 13624254603) (lf 13624254603)) (node (lf 2072765) (lf 8560226089090658467876) (lf 2072765) (lf 2072765)) (lf 62129856946281) (lf 819754099167117364)) (node (node (lf 1368227) (lf 1130534364192292972) (lf 1368227) (lf 1368227)) (node (lf 59928820162573) (lf 11812110424) (lf 59928820162573) (lf 59928820162573)) (lf 140754200477928) (lf 12214255656)) (node (node (lf 97318390292621) (lf 675618010907705358) (lf 97318390292621) (lf 97318390292621)) (lf 137453719142602) (lf 3178773) (lf 7527172400960118521908))) (node (node (node (lf 2483134469) (lf 1130493675550572552) (lf 2483134469) (lf 2483134469)) (node (lf 100617327796375) (lf 7231862349700968775702) (lf 100617327796375) (lf 100617327796375)) (lf 7449976939) (lf 3260781)) (node (node (lf 3154255887) (lf 1130534359494672422) (lf 3154255887) (lf 3154255887)) (node (lf 97926681115941660810297348) (lf 9076870031144286797860) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 141303419347121) (lf 138549404860480)) (node (node (lf 1026915284114751620) (lf 7674584199774221926408) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898083468) (lf 1153035866164822072) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1153060609606779068) (lf 1080980466318344232)) (node (node (lf 1360112928808026126) (lf 9076473702282449567758) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 106994141370981130044981282) (lf 3309861) (lf 138550545711156))) (node (node (node (lf 1543626759) (lf 1130517865075179532) (lf 1543626759) (lf 1543626759)) (node (lf 1405154423445291048) (lf 140747555405846) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 130307900154029) (lf 3252619)) (node (node (lf 14161207443) (lf 138001058037816) (lf 14161207443) (lf 14161207443)) (node (lf 1892567) (lf 8560226090190170095654) (lf 1892567) (lf 1892567)) (lf 16309182643) (lf 2080835)) (node (node (lf 1035923583015338118) (lf 882780299661443080) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16174948553) (lf 114356994637904) (lf 16174948553) (lf 16174948553)) (lf 1157564759124410608) (lf 9297969755648862617644)) (node (node (lf 8781505959783715651726) (lf 8781397854696597929998) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 7315693605) (lf 3506479) (lf 954873077803057216))) (node (node (node (lf 22541129293829) (lf 16845766676) (lf 22541129293829) (lf 22541129293829)) (node (lf 1466539) (lf 96768030048292) (lf 1466539) (lf 1466539)) (lf 13503521126143666995246) (lf 1335312)) (node (node (lf 118209782145171) (lf 1130533262801600592) (lf 118209782145171) (lf 118209782145171)) (node (lf 13490495625) (lf 1071957878195994680) (lf 13490495625) (lf 13490495625)) (lf 140204444672231) (lf 14227767312)) (node (node (lf 3154468875) (lf 792711609138135052) (lf 3154468875) (lf 3154468875)) (lf 14765695186) (lf 3547567) (lf 11677466670)) (node (node (lf 8929043885775664726162) (lf 8781587005880947834894) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 7449927719) (lf 3473729) (lf 131954818023496)))) (node (node (node (node (lf 1138823) (lf 16913186940) (lf 1138823) (lf 1138823)) (node (lf 31339772698647) (lf 101166881374228) (lf 31339772698647) (lf 31339772698647)) (lf 136904835915977) (lf 3195235)) (node (node (lf 42334217707533) (lf 1130531060825522212) (lf 42334217707533) (lf 42334217707533)) (node (lf 139650796011694) (lf 9076734923155465437220) (lf 139650796011694) (lf 139650796011694)) (lf 1657386792662171752) (lf 12080930868)) (node (node (lf 29140078370853) (lf 138004682145902) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713566560397) (lf 140753059053672) (lf 112713566560397) (lf 112713566560397)) (lf 140754200363192) (lf 524328)) (node (node (lf 103915728511117) (lf 936826793187508238) (lf 103915728511117) (lf 103915728511117)) (lf 16980353229) (lf 3326229) (lf 9298059832039456702516))) (node (node (node (lf 4630814725) (lf 1130511267736879112) (lf 4630814725) (lf 4630814725)) (node (lf 135801968320663) (lf 8781388851895389683734) (lf 135801968320663) (lf 135801968320663)) (lf 1941613) (lf 3244399)) (node (node (lf 95667109314694) (lf 138001058758712) (lf 95667109314694) (lf 95667109314694)) (node (lf 125908377247941) (lf 882802295128490022) (lf 125908377247941) (lf 125908377247941)) (lf 132506789224625) (lf 14227767363)) (node (node (lf 30239724216359) (lf 6789149491433807593480) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040730767) (lf 1153051259327840312) (lf 16040730767) (lf 16040730767)) (lf 141304358953151) (lf 16644751400)) (node (node (lf 97318524510375) (lf 7674584203072756809742) (lf 97318524510375) (lf 97318524510375)) (lf 1876131) (lf 3227943) (lf 12214337590))) (node (node (node (lf 11208302727) (lf 137998105477132) (lf 11208302727) (lf 11208302727)) (node (lf 136351858475188) (lf 7231871364596804927524) (lf 136351858475188) (lf 136351858475188)) (lf 139104396091565) (lf 3449251)) (node (node (lf 1243039680132456466) (lf 138001058267192) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 48933703852101) (lf 9076734924254977064998) (lf 48933703852101) (lf 48933703852101)) (lf 68727329169461) (lf 116553870016528)) (node (node (lf 22542605918217) (lf 8560226073697495678984) (lf 22542605918217) (lf 22542605918217)) (node (lf 16309199059) (lf 140751447949392) (lf 16309199059) (lf 16309199059)) (lf 141304157634800) (lf 7822338316140471222316)) (node (node (lf 11879694508) (lf 882802293517877262) (lf 11879694508) (lf 11879694508)) (lf 15906709733) (lf 3473719) (lf 139651399090240))) (node (node (node (lf 79791760605864921497911300) (lf 16845045780) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1548349) (lf 828752497295687716) (lf 1548349) (lf 1548349)) (lf 132507192058031) (lf 100066497314856)) (node (node (lf 12416376969) (lf 140754334384208) (lf 12416376969) (lf 12416376969)) (node (lf 128107132035269) (lf 107763951403076) (lf 128107132035269) (lf 128107132035269)) (lf 136905775308983) (lf 16912449552)) (node (node (lf 15772000427) (lf 7231862344203410636812) (lf 15772000427) (lf 15772000427)) (lf 14430134423) (lf 3293449) (lf 131953073193006)) (node (node (lf 64324987412517) (lf 9076861011850404134926) (lf 64324987412517) (lf 64324987412517)) (lf 1908967) (lf 3178821) (lf 116561923440716))))) (node (node (node (node (node (lf 90117) (lf 131955086458956) (lf 90117) (lf 90117)) (node (lf 93091568025198314593337380) (lf 828752495148040212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16577781927) (lf 3342661)) (node (node (lf 13490004101) (lf 138000521674774) (lf 13490004101) (lf 13490004101)) (node (lf 8389107765) (lf 882795692824231972) (lf 8389107765) (lf 8389107765)) (lf 140203773485231) (lf 131948912074792)) (node (node (lf 1810621) (lf 138005219033176) (lf 1810621) (lf 1810621)) (node (lf 1679563) (lf 1062963873080770640) (lf 1679563) (lf 1679563)) (lf 9372063017957968363702) (lf 11677319208)) (node (node (lf 59926403964965) (lf 828759097855115276) (lf 59926403964965) (lf 59926403964965)) (lf 189121973354568) (lf 3211535) (lf 7822239241346715402292))) (node (node (node (lf 729663413244969092) (lf 16913465468) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 11437512781245968695334) (lf 17180590100) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 9150666052579048063176) (lf 3211625)) (node (node (lf 11610988677) (lf 138000521805862) (lf 11610988677) (lf 11610988677)) (node (lf 21475369016) (lf 1107975676206186532) (lf 21475369016) (lf 21475369016)) (lf 132507192074417) (lf 100066497396790)) (node (node (lf 88255274414891845003001860) (lf 140754334695542) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306960629957) (lf 7674728341350577111096) (lf 130306960629957) (lf 130306960629957)) (lf 2072701) (lf 1080973869248479272)) (node (node (lf 6936768500368374268044) (lf 6124994650483552600078) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 942181) (lf 3326231) (lf 8855392017465150701620))) (node (node (node (lf 13221601413) (lf 1130534357481406472) (lf 13221601413) (lf 13221601413)) (node (lf 9076653869361651826838) (lf 936845489583292438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 62129722466349) (lf 3482023)) (node (node (lf 1224988445433233416) (lf 138004548419692) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1026937276696404100) (lf 140749300875302) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 9445818464107209818288) (lf 16107462768)) (node (node (lf 88859811120685952419553314) (lf 96766150770696) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 62127843418185) (lf 1153035866970128452) (lf 62127843418185) (lf 62127843418185)) (lf 1153061709118619838) (lf 1135039055815114792)) (node (node (lf 105015240155279) (lf 792724803412082702) (lf 105015240155279) (lf 105015240155279)) (lf 1876069) (lf 3375405) (lf 112162400469046))) (node (node (node (lf 11208417415) (lf 1130531059349127182) (lf 11208417415) (lf 11208417415)) (node (lf 1564861) (lf 1153012775078117412) (lf 1564861) (lf 1564861)) (lf 9298240007368016167116) (lf 3416479)) (node (node (lf 3691175943) (lf 1130533261996294212) (lf 3691175943) (lf 3691175943)) (node (lf 57729259970569) (lf 1153051258119880742) (lf 57729259970569) (lf 57729259970569)) (lf 13724936101521842143284) (lf 12080021520)) (node (node (lf 31338833158153) (lf 140746615881736) (lf 31338833158153) (lf 31338833158153)) (node (lf 1744981) (lf 9076861061328427384936) (lf 1744981) (lf 1744981)) (lf 3260675) (lf 14362705964)) (node (node (lf 1466419) (lf 1071953477867782158) (lf 1466419) (lf 1466419)) (lf 15369543845) (lf 3391803) (lf 2031680)))) (node (node (node (node (lf 286727) (lf 1117024662674341964) (lf 286727) (lf 286727)) (node (lf 846777897163571364) (lf 1044925280483049492) (lf 846777897163571364) (lf 846777897163571364)) (lf 13282160193960349040712) (lf 3244369)) (node (node (lf 1197980591564357643) (lf 140754333909014) (lf 1197980591564357643) (lf 1197980591564357643)) (node (lf 16980091061) (lf 9076680879959936892964) (lf 16980091061) (lf 16980091061)) (lf 17114718383) (lf 11544059948)) (node (node (lf 303139) (lf 138004279492712) (lf 303139) (lf 303139)) (node (lf 1679437) (lf 140751448440912) (lf 1679437) (lf 1679437)) (lf 141303956299961) (lf 12080021544)) (node (node (lf 11068532865973856059404) (lf 1153022669072302092) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1728715) (lf 3408145) (lf 900818886352961588))) (node (node (node (lf 2483101701) (lf 1130481580922486792) (lf 2483101701) (lf 2483101701)) (node (lf 135802505339063) (lf 6125057705276382412822) (lf 135802505339063) (lf 135802505339063)) (lf 1117024664621465800) (lf 3342697)) (node (node (lf 1171471) (lf 137999850078246) (lf 1171471) (lf 1171471)) (node (lf 97926681115943860034904130) (lf 1153049058962374692) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 132507057856721) (lf 548928)) (node (node (lf 125905692565637) (lf 6125057697579801018376) (lf 125905692565637) (lf 125905692565637)) (node (lf 8117504253868195217548) (lf 1153029269094957112) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1711436585663037500) (lf 954875276826345512)) (node (node (lf 1433647) (lf 675618015336906766) (lf 1433647) (lf 1433647)) (lf 942187) (lf 3178789) (lf 1080981570393604148))) (node (node (node (lf 1006706695) (lf 137998104690700) (lf 1006706695) (lf 1006706695)) (node (lf 31339772813353) (lf 1153029266813255702) (lf 31339772813353) (lf 31339772813353)) (lf 132507057873101) (lf 3342709)) (node (node (lf 1204243) (lf 17181925552) (lf 1204243) (lf 1204243)) (node (lf 1646727) (lf 7674728331454972461094) (lf 1646727) (lf 1646727)) (lf 7986913395) (lf 16912449603)) (node (node (lf 100617059360903) (lf 8560117987306438590472) (lf 100617059360903) (lf 100617059360903)) (node (lf 12396716465226405969936) (lf 1153051260133146692) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 141304359002353) (lf 7527082324569524437036)) (node (node (lf 7010555477762724118670) (lf 747675609374965774) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 7047258149) (lf 3408175) (lf 138550679928886))) (node (node (node (lf 22541129293831) (lf 140754333843470) (lf 22541129293831) (lf 22541129293831)) (node (lf 1564851) (lf 96768029818916) (lf 1564851) (lf 1564851)) (lf 9298240007367613317292) (lf 3383707)) (node (node (lf 12282159239) (lf 140754334285892) (lf 12282159239) (lf 12282159239)) (node (lf 57730333745161) (lf 101166881636408) (lf 57730333745161) (lf 57730333745161)) (lf 140204444672243) (lf 524304)) (node (node (lf 10920724715757726105608) (lf 1153051256106614792) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 64327135043605) (lf 1153056760375722092) (lf 64327135043605) (lf 64327135043605)) (lf 3350935) (lf 17047060524)) (node (node (lf 16308936883) (lf 7674728318260832927758) (lf 16308936883) (lf 16308936883)) (lf 7986815079) (lf 3375425) (lf 112163608428616)))) (node (node (node (node (lf 1138821) (lf 17047388244) (lf 1138821) (lf 1138821)) (node (lf 103366442524836) (lf 140748494503956) (lf 103366442524836) (lf 103366442524836)) (lf 13282160193960348811304) (lf 3318163)) (node (node (lf 11476787339) (lf 1130511269615927332) (lf 11476787339) (lf 11476787339)) (node (lf 12819292335) (lf 8707800041680603316260) (lf 12819292335) (lf 12819292335)) (lf 62129856946257) (lf 98966985769012)) (node (node (lf 1400995) (lf 138004547928172) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 17181311064) (lf 59928551661581) (lf 59928551661581)) (lf 140754200477880) (lf 1080963973643681832)) (node (node (lf 103915728511141) (lf 738668406630416398) (lf 103915728511141) (lf 103915728511141)) (lf 14832804045) (lf 3195157) (lf 7822320306140008218676))) (node (node (node (lf 4630618117) (lf 1130494775062216712) (lf 4630618117) (lf 4630618117)) (node (lf 135801968418983) (lf 7674584207470803320854) (lf 135801968418983) (lf 135801968418983)) (lf 7449960491) (lf 3309933)) (node (node (lf 9961448974183116652550) (lf 137999850307622) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97926681115943859833552900) (lf 1153052357497307172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 132507057660081) (lf 17046986816)) (node (node (lf 1026919682161262724) (lf 8560027915313891016712) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1712331) (lf 1044936275599753272) (lf 1712331) (lf 1712331)) (lf 9445872513899808129212) (lf 1135023662652096552)) (node (node (lf 1360147563759878182) (lf 6125057700878335901710) (lf 1360147563759878182) (lf 1360147563759878182)) (lf 1892581) (lf 3326245) (lf 17047126068))) (node (node (node (lf 2617368583) (lf 137998105247756) (lf 2617368583) (lf 2617368583)) (node (lf 12416639157) (lf 9076861016248450646038) (lf 12416639157) (lf 12416639157)) (lf 132507057823949) (lf 3277175)) (node (node (lf 115460667523219) (lf 1130531062167699512) (lf 115460667523219) (lf 115460667523219)) (node (lf 1761415) (lf 8707800042780114944038) (lf 1761415) (lf 1761415)) (lf 1126035163082014898) (lf 139654889496700)) (node (node (lf 1035927981061849222) (lf 8560172030501967134728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 132505178579145) (lf 140751447720016) (lf 132505178579145) (lf 132505178579145)) (lf 141304291885304) (lf 100067101294636)) (node (node (lf 8781505959783715618958) (lf 747675611254013966) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 7852564549) (lf 3391797) (lf 117661166534720))) (node (node (node (lf 40134926016521) (lf 138001057775636) (lf 40134926016521) (lf 40134926016521)) (node (lf 2056371) (lf 140749300858916) (lf 2056371) (lf 2056371)) (lf 16175194347) (lf 548880)) (node (node (lf 963870385950048390) (lf 1130534362313244752) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15638077641) (lf 101166881865784) (lf 15638077641) (lf 15638077641)) (lf 140204444672215) (lf 1753104)) (node (node (lf 7181033515) (lf 738667307118788620) (lf 7181033515) (lf 7181033515)) (lf 120960574963908) (lf 3178761) (lf 112161863598126)) (node (node (lf 1482805) (lf 1071934784022446094) (lf 1482805) (lf 1482805)) (lf 7986798631) (lf 3506497) (lf 16644636744)))) (node (node (node (node (lf 1204359) (lf 2080982) (lf 1204359) (lf 1204359)) (node (lf 65424767508519) (lf 114361021104148) (lf 65424767508519) (lf 65424767508519)) (lf 136905372803301) (lf 3228003)) (node (node (lf 9887652990688889487364) (lf 1130533259848810532) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 175926223011896) (lf 1153035864822644772) (lf 175926223011896) (lf 175926223011896)) (lf 1657386792662171728) (lf 12080144436)) (node (node (lf 29139809902597) (lf 1130538762373087342) (lf 29139809902597) (lf 29139809902597)) (node (lf 121510062301381) (lf 129754184188012) (lf 121510062301381) (lf 121510062301381)) (lf 2072827) (lf 131948912050216)) (node (node (lf 130304007577741) (lf 1071934784021889038) (lf 130304007577741) (lf 130304007577741)) (lf 1810637) (lf 3162391) (lf 7822338320538517733428))) (node (node (node (lf 9463472261) (lf 1130517864806744072) (lf 9463472261) (lf 9463472261)) (node (lf 7010591510958326464662) (lf 9076536757075279380502) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 68727060930667) (lf 3285391)) (node (node (lf 9346855575561) (lf 138001864065092) (lf 9346855575561) (lf 9346855575561)) (node (lf 117111747289221) (lf 936845490657034278) (lf 117111747289221) (lf 117111747289221)) (lf 141303419117745) (lf 139652205142100)) (node (node (lf 56628540153895) (lf 8560036922513145774088) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663119) (lf 1153052358839484472) (lf 1663119) (lf 1663119)) (lf 141304358887615) (lf 16107044904)) (node (node (lf 97318524510351) (lf 738668410120208398) (lf 97318524510351) (lf 97318524510351)) (lf 1892515) (lf 3260711) (lf 7822320307239519846454))) (node (node (node (lf 1122439) (lf 1130494775464869902) (lf 1122439) (lf 1122439)) (node (lf 499763) (lf 7674593222366639472676) (lf 499763) (lf 499763)) (lf 132507057627309) (lf 3187075)) (node (node (lf 10182981059645083369476) (lf 140754334187576) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 57729796874309) (lf 1153035864956862502) (lf 57729796874309) (lf 57729796874309)) (lf 13724936101522781798484) (lf 14361624592)) (node (node (lf 57727112241189) (lf 936823497069035528) (lf 57727112241189) (lf 57727112241189)) (node (lf 14295916691) (lf 127551134302296) (lf 14295916691) (lf 14295916691)) (lf 3162371) (lf 112161729380396)) (node (node (lf 131953275027628) (lf 936845489046421518) (lf 131953275027628) (lf 131953275027628)) (lf 15638241477) (lf 3178809) (lf 13690830912))) (node (node (node (lf 9740205152082650513412) (lf 138004279394324) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362575925) (lf 8560118002699601379364) (lf 4362575925) (lf 4362575925)) (lf 17114734831) (lf 10939269160)) (node (node (lf 1515657) (lf 138004279394392) (lf 1515657) (lf 1515657)) (node (lf 114912455598217) (lf 1044942877501489220) (lf 114912455598217) (lf 114912455598217)) (lf 140204310421719) (lf 2080784)) (node (node (lf 15772016811) (lf 7674584201973245181964) (lf 15772016811) (lf 15772016811)) (lf 16577650839) (lf 3326217) (lf 16644423726)) (node (node (lf 31339638464533) (lf 9076870019049658892302) (lf 31339638464533) (lf 31339638464533)) (lf 15638257831) (lf 3195205) (lf 8855392030659290234956))))) (node (node (node (node (node (lf 155653) (lf 16644669516) (lf 155653) (lf 155653)) (node (lf 101716973740197) (lf 882795691481792532) (lf 101716973740197) (lf 101716973740197)) (lf 1892519) (lf 3391821)) (node (node (lf 109960357789828) (lf 137998776336406) (lf 109960357789828) (lf 109960357789828)) (node (lf 8389107757) (lf 8560172045895129923620) (lf 8389107757) (lf 8389107757)) (lf 16040943791) (lf 16643547176)) (node (node (lf 14765490316) (lf 17181925464) (lf 14765490316) (lf 14765490316)) (node (lf 15772262603) (lf 1071971072335528016) (lf 15772262603) (lf 15772262603)) (lf 9150697582724241866934) (lf 819754091852234792)) (node (node (lf 59926403915789) (lf 936845488912203788) (lf 59926403915789) (lf 59926403915789)) (lf 1810643) (lf 3244303) (lf 963870387895451700))) (node (node (node (lf 1089541) (lf 2081016) (lf 1089541) (lf 1089541)) (node (lf 101717107957927) (lf 1108015258624950292) (lf 101717107957927) (lf 101717107957927)) (lf 1117024664621465828) (lf 3228009)) (node (node (lf 13758472325) (lf 1130504672680280102) (lf 13758472325) (lf 13758472325)) (node (lf 565315) (lf 140748494929956) (lf 565315) (lf 565315)) (lf 141303419363505) (lf 12215148598)) (node (node (lf 88255274414894044026257412) (lf 792710509358055432) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 121509793800333) (lf 882806687940509752) (lf 121509793800333) (lf 121509793800333)) (lf 1711436585663037500) (lf 136352864206888)) (node (node (lf 8707709976289488486564) (lf 792716007318929422) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 827459) (lf 3359007) (lf 1117009267900710964))) (node (node (node (lf 13221798021) (lf 137997837041672) (lf 13221798021) (lf 13221798021)) (node (lf 9076653868811560468630) (lf 96767090524182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 68726792233005) (lf 3195253)) (node (node (lf 1225023080250851340) (lf 138004682637422) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1026937276964839556) (lf 7674674288259443916838) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 9445818464106941382832) (lf 2031779)) (node (node (lf 88859811084653856798556166) (lf 1044931879700856840) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388905489) (lf 1044942872669519940) (lf 44535388905489) (lf 44535388905489)) (lf 1153061709118554302) (lf 138555109113896)) (node (node (lf 131403519221903) (lf 6789149494732342476814) (lf 131403519221903) (lf 131403519221903)) (lf 7315726437) (lf 3391789) (lf 14362787894))) (node (node (node (lf 1237127) (lf 1130533258372415502) (lf 1237127) (lf 1237127)) (node (lf 1548467) (lf 828759099465728036) (lf 1548467) (lf 1548467)) (lf 9298240007368016167084) (lf 3473789)) (node (node (lf 1252030384766599174) (lf 1130534361507938372) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 57730333810761) (lf 140748629377062) (lf 57730333810761) (lf 57730333810761)) (lf 2023543) (lf 900819985864507408)) (node (node (lf 57728185999397) (lf 1044909888126124040) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327403610181) (lf 9076870070726705397868) (lf 64327403610181) (lf 64327403610181)) (lf 3285391) (lf 131952938975276)) (node (node (lf 3691421747) (lf 140749300678670) (lf 3691421747) (lf 3691421747)) (lf 1062977070777794724) (lf 3473723) (lf 16912449600)))) (node (node (node (node (lf 548871) (lf 14363033684) (lf 548871) (lf 548871)) (node (lf 103366442524850) (lf 1062939679260966932) (lf 103366442524850) (lf 103366442524850)) (lf 13282160193960349040680) (lf 3178841)) (node (node (lf 9597722763) (lf 1130494776941264932) (lf 9597722763) (lf 9597722763)) (node (lf 1548461) (lf 1153029267752779812) (lf 1548461) (lf 1548461)) (lf 9372026984762366017710) (lf 139649520787500)) (node (node (lf 319523) (lf 1130538761970434152) (lf 319523) (lf 319523)) (node (lf 59928820162629) (lf 127555160834136) (lf 59928820162629) (lf 59928820162629)) (lf 136905775456441) (lf 1080962874132037672)) (node (node (lf 11068532865973856010252) (lf 1062926485658894348) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 2056403) (lf 3457297) (lf 12080119860))) (node (node (node (lf 4630585349) (lf 137997836255240) (lf 4630585349) (lf 4630585349)) (node (lf 101717107859607) (lf 792723704437309462) (lf 101717107859607) (lf 101717107859607)) (lf 1117024664621449416) (lf 3195245)) (node (node (lf 1140973579) (lf 1130531060959739942) (lf 1140973579) (lf 1140973579)) (node (lf 97926090784102505085681668) (lf 9076861023945032040484) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 132507057856689) (lf 131952334995520)) (node (node (lf 810742502000967812) (lf 792723703497785352) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8707800064226900869260) (lf 936849883469054008) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1153060609606910172) (lf 13690830888)) (node (node (lf 61026049810471) (lf 8559964868217642598414) (lf 61026049810471) (lf 61026049810471)) (lf 876579) (lf 3195173) (lf 131953475846196))) (node (node (node (lf 1543577607) (lf 138000521592844) (lf 1543577607) (lf 1543577607)) (node (lf 35737953558569) (lf 936831191771381782) (lf 35737953558569) (lf 35737953558569)) (lf 132507057873069) (lf 3162487)) (node (node (lf 1543675923) (lf 1130511270958104632) (lf 1543675923) (lf 1543675923)) (node (lf 15503909065) (lf 1153029267886997542) (lf 15503909065) (lf 15503909065)) (lf 16577880275) (lf 2080803)) (node (node (lf 127005875364007) (lf 1153022668803866632) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027432137) (lf 140750642643012) (lf 14027432137) (lf 14027432137)) (lf 141304358969585) (lf 98967589650476)) (node (node (lf 8781505959783715651750) (lf 8560036925811680657422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7852630117) (lf 3440943) (lf 17047142454))) (node (node (node (lf 40133315338247) (lf 137999715434516) (lf 40133315338247) (lf 40133315338247)) (node (lf 1564843) (lf 1044931881579905060) (lf 1564843) (lf 1564843)) (lf 1957999) (lf 98966985670672)) (node (node (lf 14429642887) (lf 138002668650576) (lf 14429642887) (lf 14429642887)) (node (lf 14027399365) (lf 1044936280431722552) (lf 14027399365) (lf 14027399365)) (lf 136905775538391) (lf 136352864206864)) (node (node (lf 1400875) (lf 1153052355618258952) (lf 1400875) (lf 1400875)) (lf 120960574963908) (lf 3482023) (lf 98967723868206)) (node (node (lf 12282388627) (lf 936826793724870670) (lf 12282388627) (lf 12282388627)) (lf 7047274535) (lf 3408193) (lf 136353804779592)))) (node (node (node (node (lf 1204357) (lf 16107880560) (lf 1204357) (lf 1204357)) (node (lf 1499191) (lf 96768163627028) (lf 1499191) (lf 1499191)) (lf 13282160193960214593576) (lf 3514795)) (node (node (lf 909820592747806859) (lf 1130517866685792292) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 17114325175) (lf 8781587017975575740452) (lf 17114325175) (lf 17114325175)) (lf 62129856913489) (lf 900818892459933748)) (node (node (lf 1466531) (lf 1130538762238869612) (lf 1466531) (lf 1466531)) (node (lf 1495254455284244548) (lf 1062977067220303976) (lf 1495254455284244548) (lf 1495254455284244548)) (lf 136905708339384) (lf 136351656099880)) (node (node (lf 97318390243469) (lf 747675606019375118) (lf 97318390243469) (lf 97318390243469)) (lf 16980353237) (lf 3277077) (lf 109963242962996))) (node (node (node (lf 2483200005) (lf 138000521560072) (lf 2483200005) (lf 2483200005)) (node (lf 105015642742935) (lf 738672808166719510) (lf 105015642742935) (lf 105015642742935)) (lf 16040960235) (lf 3162479)) (node (node (lf 11745222795) (lf 1130538757541249062) (lf 11745222795) (lf 11745222795)) (node (lf 117111747322053) (lf 140748495159332) (lf 117111747322053) (lf 117111747322053)) (lf 141303419314385) (lf 13691543628)) (node (node (lf 8412526040113556504708) (lf 1153011673687425032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1958097) (lf 140749837107256) (lf 1958097) (lf 1958097)) (lf 1139548160517701820) (lf 1753128)) (node (node (lf 1360147563759878158) (lf 6789140487533087719438) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 1925349) (lf 3162407) (lf 9298239976024551850036))) (node (node (node (lf 2617434119) (lf 1130531059214909452) (lf 2617434119) (lf 2617434119)) (node (lf 16711622839) (lf 792724804888477732) (lf 16711622839) (lf 16711622839)) (lf 132507057823917) (lf 3309943)) (node (node (lf 1243022085866012676) (lf 1130533261190987832) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 126458200129670) (lf 8781587019075087368230) (lf 126458200129670) (lf 126458200129670)) (lf 68727329415253) (lf 109955994943504)) (node (node (lf 8486322024707295297670) (lf 1153029265873731592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131955422757064) (lf 1044949470544724048) (lf 131955422757064) (lf 131955422757064)) (lf 141304291885296) (lf 11543248940)) (node (node (lf 8781505959233624260750) (lf 9076545759876487626766) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7852564517) (lf 3359031) (lf 13422362688))) (node (node (node (lf 9740061023700435124228) (lf 138001863180308) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2056363) (lf 7231952429390097743908) (lf 2056363) (lf 2056363)) (lf 132507192090799) (lf 16644333584)) (node (node (lf 1237129) (lf 138002668879952) (lf 1237129) (lf 1237129)) (node (lf 14027399305) (lf 140749837828152) (lf 14027399305) (lf 14027399305)) (lf 140204444672183) (lf 16107044880)) (node (node (lf 11745468587) (lf 6125057699778824273932) (lf 11745468587) (lf 11745468587)) (lf 14765695172) (lf 3211529) (lf 116559910174766)) (node (node (lf 31339638579237) (lf 1107963581578280974) (lf 31339638579237) (lf 31339638579237)) (lf 16040927463) (lf 3522881) (lf 138551887888456)))) (node (node (node (node (lf 1335431) (lf 16644964464) (lf 1335431) (lf 1335431)) (node (lf 65424767508503) (lf 11812110356) (lf 65424767508503) (lf 65424767508503)) (lf 132506789388489) (lf 3309923)) (node (node (lf 81000834017446539126980612) (lf 137999716089892) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 175926223011896) (lf 1044925280483475492) (lf 175926223011896) (lf 175926223011896)) (lf 1657386792527921232) (lf 136351522775092)) (node (node (lf 88253503491431971867082756) (lf 140754334629998) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130306155323589) (lf 1108015262517346412) (lf 130306155323589) (lf 130306155323589)) (lf 2089211) (lf 918844280247222312)) (node (node (lf 103915460010125) (lf 78073110364174) (lf 103915460010125) (lf 103915460010125)) (lf 2072797) (lf 3227927) (lf 112162266251316))) (node (node (node (lf 11074084997) (lf 137997836812296) (lf 11074084997) (lf 11074084997)) (node (lf 9076653869361651925158) (lf 1153011674626949142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 68726792478797) (lf 3309935)) (node (node (lf 44531361898509) (lf 138002669371472) (lf 44531361898509) (lf 44531361898509)) (node (lf 1026937276964864197) (lf 1044931881714122790) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 9445818464107210014928) (lf 1753251)) (node (node (lf 30239724199943) (lf 1153012773199069192) (lf 30239724199943) (lf 30239724199943)) (node (lf 1958031) (lf 140749837336632) (lf 1958031) (lf 1958031)) (lf 140204310388927) (lf 2031656)) (node (node (lf 105015240155303) (lf 8560027918612425900046) (lf 105015240155303) (lf 105015240155303)) (lf 1925283) (lf 3309863) (lf 963880283634466870))) (node (node (node (lf 10134610055) (lf 1130511268139532302) (lf 10134610055) (lf 10134610055)) (node (lf 499755) (lf 747687704002871332) (lf 499755) (lf 499755)) (lf 139104127590605) (lf 3219847)) (node (node (lf 1243039680132456452) (lf 1130517868833275972) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 44535120437257) (lf 140748629147686) (lf 44535120437257) (lf 44535120437257)) (lf 13724936101522781798452) (lf 11543085072)) (node (node (lf 31338833174537) (lf 1153035862943596552) (lf 31338833174537) (lf 31338833174537)) (node (lf 16309215443) (lf 1108015258624950360) (lf 16309215443) (lf 16309215443)) (lf 3187075) (lf 1117004869317263404)) (node (node (lf 131953275027628) (lf 96766553423886) (lf 131953275027628) (lf 131953275027628)) (lf 15638241445) (lf 3211577) (lf 14227767360))) (node (node (node (lf 9740205152083120300038) (lf 138004547862548) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 4362575917) (lf 9076626836764408348708) (lf 4362575917) (lf 4362575917)) (lf 140203907735727) (lf 109962102112296)) (node (node (lf 12349259912) (lf 138004547862616) (lf 12349259912) (lf 12349259912)) (node (lf 128106595131529) (lf 140750643134532) (lf 128106595131529) (lf 128106595131529)) (lf 140204310323415) (lf 900814488306286632)) (node (node (lf 8633859947400709554314) (lf 738667310608580620) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 135254360342678) (lf 3391755) (lf 138550143057966)) (node (node (lf 64325255864357) (lf 738672804676943892) (lf 64325255864357) (lf 64325255864357)) (lf 1958119) (lf 3227973) (lf 9298113888429124780108))))) (node (node (node (node (node (lf 286725) (lf 138552156323916) (lf 286725) (lf 286725)) (node (lf 103916265447589) (lf 936838887815544852) (lf 103916265447589) (lf 103916265447589)) (lf 1908841) (lf 3490125)) (node (node (lf 1138699) (lf 1130531059885998102) (lf 1138699) (lf 1138699)) (node (lf 12685058221) (lf 8781532974780047196196) (lf 12685058221) (lf 12685058221)) (lf 17114718439) (lf 17046986792)) (node (node (lf 188431) (lf 1130533264412213352) (lf 188431) (lf 188431)) (node (lf 1925323) (lf 114361021399120) (lf 1925323) (lf 1925323)) (lf 9372058511608756486326) (lf 900818886352863272)) (node (node (lf 11068532865973856059428) (lf 96766419206156) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1810635) (lf 3260687) (lf 100067638165556))) (node (node (node (lf 872488965) (lf 17047715964) (lf 872488965) (lf 872488965)) (node (lf 135802102669491) (lf 140753461166100) (lf 135802102669491) (lf 135802102669491)) (lf 1080992019110461640) (lf 3260777)) (node (node (lf 13758734477) (lf 1130511269750145062) (lf 13758734477) (lf 13758734477)) (node (lf 1613893) (lf 1044925281288912932) (lf 1613893) (lf 1613893)) (lf 132507191877809) (lf 524323)) (node (node (lf 99517413499013) (lf 792711608869699592) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886822541) (lf 8560172056890246201400) (lf 130305886822541) (lf 130305886822541)) (lf 208915598835772) (lf 1135017065582231592)) (node (node (lf 8707709976289488486540) (lf 7231799294908138962958) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 827427) (lf 3408159) (lf 9298113875234985246772))) (node (node (node (lf 882795696314450053) (lf 1130538755527983112) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1515577) (lf 140749300744214) (lf 1515577) (lf 1515577)) (lf 110016824881924623630630988) (lf 3277173)) (node (node (lf 1225023080250851336) (lf 16845766772) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1761481) (lf 8560118003799113007142) (lf 1761481) (lf 1761481)) (lf 9445818463007429755056) (lf 2031683)) (node (node (lf 88859811120682653817520134) (lf 96766151000072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843418129) (lf 140750642413636) (lf 62127843418129) (lf 62127843418129)) (lf 1148555360443678910) (lf 95669054717996)) (node (node (lf 96218744414351) (lf 7231871352502177021966) (lf 96218744414351) (lf 96218744414351)) (lf 7852597349) (lf 3457325) (lf 131953610063926))) (node (node (node (lf 1368199) (lf 137998239694862) (lf 1368199) (lf 1368199)) (node (lf 1548459) (lf 882802294994272292) (lf 1548459) (lf 1548459)) (lf 9298240007368015970476) (lf 3506557)) (node (node (lf 12282159251) (lf 138001863573572) (lf 12282159251) (lf 12282159251)) (node (lf 48933703852041) (lf 882806693846089784) (lf 48933703852041) (lf 48933703852041)) (lf 1684411689229664310) (lf 12214255632)) (node (node (lf 57727112224777) (lf 1153049057083326472) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933972254741) (lf 1108015258625015916) (lf 48933972254741) (lf 48933972254741)) (lf 3293443) (lf 16644407340)) (node (node (lf 12282405043) (lf 7674674275065304383502) (lf 12282405043) (lf 12282405043)) (lf 1892455) (lf 3522875) (lf 2080832)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131955623329876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101167217918116) (lf 1071946878649925652) (lf 101167217918116) (lf 101167217918116)) (lf 108807456308923179341512744) (lf 3211609)) (node (node (lf 11476770955) (lf 138000521789476) (lf 11476770955) (lf 11476770955)) (node (lf 16980091053) (lf 936838888352776228) (lf 16980091053) (lf 16980091053)) (lf 1974385) (lf 11678277678)) (node (node (lf 1351843) (lf 140754334580840) (lf 1351843) (lf 1351843)) (node (lf 44535388872717) (lf 129754184122456) (lf 44535388872717) (lf 44535388872717)) (lf 141303956185273) (lf 900819985864507432)) (node (node (lf 97318390292645) (lf 9076861010750892507148) (lf 97318390292645) (lf 97318390292645)) (lf 2056395) (lf 3490065) (lf 1080962874132135988))) (node (node (node (lf 1409392645) (lf 1130485978969063432) (lf 1409392645) (lf 1409392645)) (node (lf 135802102669479) (lf 6789140491931134230550) (lf 135802102669479) (lf 135802102669479)) (lf 1925227) (lf 3244397)) (node (node (lf 25839664226315) (lf 1130533259983028262) (lf 25839664226315) (lf 25839664226315)) (node (lf 97926681079912863791333380) (lf 1153051257985663012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 141303419347153) (lf 16644333632)) (node (node (lf 1026919682631049378) (lf 6789140484234552836104) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8707854109071898132620) (lf 8560226100085774745656) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1153060609606910140) (lf 14227767336)) (node (node (lf 61026049777679) (lf 8781325797102559870990) (lf 61026049777679) (lf 61026049777679)) (lf 942147) (lf 3260709) (lf 16644472884))) (node (node (node (lf 2617319431) (lf 1130511268005314572) (lf 2617319431) (lf 2617319431)) (node (lf 35737953542185) (lf 1153035863883120662) (lf 35737953542185) (lf 35737953542185)) (lf 139104127639725) (lf 3211639)) (node (node (lf 12013723795) (lf 1130517868027969592) (lf 12013723795) (lf 12013723795)) (node (lf 14430052487) (lf 936839987864404006) (lf 14430052487) (lf 14430052487)) (lf 16577880243) (lf 2080931)) (node (node (lf 1035927981531652258) (lf 7674728314962298044424) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16174948557) (lf 1044949469739286608) (lf 16174948557) (lf 16174948557)) (lf 141304224751857) (lf 8855247897879028072492)) (node (node (lf 8781442908838841073806) (lf 8707610878401625505806) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 7315693637) (lf 3457327) (lf 918844280247222336))) (node (node (node (lf 40134925950983) (lf 137999849668628) (lf 40134925950983) (lf 40134925950983)) (node (lf 2056383) (lf 1062946280089419812) (lf 2056383) (lf 2056383)) (lf 13503521126143666995246) (lf 10939269136)) (node (node (lf 14429905047) (lf 1130531063778312272) (lf 14429905047) (lf 14429905047)) (node (lf 15638012101) (lf 1062950678941237304) (lf 15638012101) (lf 15638012101)) (lf 136905775538359) (lf 13690830864)) (node (node (lf 3154485291) (lf 140746616111112) (lf 3154485291) (lf 3154485291)) (lf 120960574963908) (lf 3514795) (lf 100067235512366)) (node (node (lf 16308953267) (lf 8560226076996030562318) (lf 16308953267) (lf 16308953267)) (lf 7986864231) (lf 3440961) (lf 139652339662920)))) (node (node (node (node (lf 1335429) (lf 2031830) (lf 1335429) (lf 1335429)) (node (lf 31339772796951) (lf 936839987327189012) (lf 31339772796951) (lf 31339772796951)) (lf 132506789404873) (lf 3162467)) (node (node (lf 1155085) (lf 137999715860516) (lf 1155085) (lf 1155085)) (node (lf 17114325167) (lf 936838890231824420) (lf 17114325167) (lf 17114325167)) (lf 62129722695761) (lf 954862087988478004)) (node (node (lf 1351717) (lf 140754334613612) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531337228) (lf 127555160932456) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1153058410315186360) (lf 109955995140136)) (node (node (lf 130304007577765) (lf 96766552866830) (lf 130304007577765) (lf 130304007577765)) (lf 1810645) (lf 3293461) (lf 1117002670830846004))) (node (node (node (lf 4630683653) (lf 1130504670667014152) (lf 4630683653) (lf 4630683653)) (node (lf 135802505322663) (lf 8560027923010472411158) (lf 135802505322663) (lf 135802505322663)) (lf 9224444023324234301610) (lf 3211631)) (node (node (lf 11745222791) (lf 140754334040102) (lf 11745222791) (lf 11745222791)) (node (lf 125907840344261) (lf 828759099599945766) (lf 125907840344261) (lf 125907840344261)) (lf 141303419314353) (lf 139651668271180)) (node (node (lf 1368103) (lf 792724803009429512) (lf 1368103) (lf 1368103)) (node (lf 1712271) (lf 9076861034940148318264) (lf 1712271) (lf 1712271)) (lf 141304358953199) (lf 131955757547560)) (node (node (lf 1360147563759845390) (lf 7231862345302922264590) (lf 1360147563759845390) (lf 1360147563759845390)) (lf 1990885) (lf 3211559) (lf 900819985864589366))) (node (node (node (lf 9597689991) (lf 1130533258238197772) (lf 9597689991) (lf 9597689991)) (node (lf 16711622837) (lf 6789149506826970382372) (lf 16711622837) (lf 16711622837)) (lf 139104396091597) (lf 3342711)) (node (node (lf 1243039678052057092) (lf 1130534360702631992) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1646665) (lf 936839989743452198) (lf 1646665) (lf 1646665)) (lf 68727329415221) (lf 112155286634512)) (node (node (lf 31338833174565) (lf 936823495189987336) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430150867) (lf 9076861048134287851600) (lf 14430150867) (lf 14430150867)) (lf 141304291852528) (lf 109962706092076)) (node (node (lf 132503030849709) (lf 828759097989333006) (lf 132503030849709) (lf 132503030849709)) (lf 6778560549) (lf 3424567) (lf 1135017065582231616))) (node (node (node (lf 9740205138888510980100) (lf 138002668584980) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1126004373065187498) (lf 7674674287159932289060) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 16175194343) (lf 98966985670696)) (node (node (lf 1515671) (lf 1130538760359821392) (lf 1515671) (lf 1515671)) (node (lf 15638012041) (lf 936856486444400708) (lf 15638012041) (lf 15638012041)) (lf 136905775440087) (lf 2031632)) (node (node (lf 11611234443) (lf 6789140486433576091660) (lf 11611234443) (lf 11611234443)) (lf 16577650899) (lf 3260681) (lf 14362722350)) (node (node (lf 64325255864371) (lf 9076842997451894620174) (lf 64325255864371) (lf 64325255864371)) (lf 16577798375) (lf 3547567) (lf 17047289928)))) (node (node (node (node (lf 1204363) (lf 138554572243056) (lf 1204363) (lf 1204363)) (node (lf 30239992635415) (lf 17181310996) (lf 30239992635415) (lf 30239992635415)) (lf 136904835899593) (lf 3342691)) (node (node (lf 11610988683) (lf 1130538757407031332) (lf 11610988683) (lf 11610988683)) (node (lf 175926223011896) (lf 1062939679261392932) (lf 175926223011896) (lf 175926223011896)) (lf 132507192107185) (lf 136351521988660)) (node (node (lf 88255274414894044227608610) (lf 138005219033204) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 114912724033677) (lf 140753327489132) (lf 114912724033677) (lf 114912724033677)) (lf 2056435) (lf 954873077803057192)) (node (node (lf 130304812884133) (lf 1107963581577723918) (lf 130304812884133) (lf 130304812884133)) (lf 843877) (lf 3277079) (lf 8855355988668131672116))) (node (node (node (lf 13221568645) (lf 1130531058946473992) (lf 13221568645) (lf 13221568645)) (node (lf 9076653869361651925142) (lf 792724803948953622) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 68727060930637) (lf 3408241)) (node (node (lf 44531361898505) (lf 16845766744) (lf 44531361898505) (lf 44531361898505)) (node (lf 954875284611965060) (lf 96768164266022) (lf 954875284611965060) (lf 954875284611965060)) (lf 9445818464107210014896) (lf 1753155)) (node (node (lf 56628540203047) (lf 828759097586679816) (lf 56628540203047) (lf 56628540203047)) (node (lf 130855844003982) (lf 936856480538820676) (lf 130855844003982) (lf 130855844003982)) (lf 1153061709118619886) (lf 16912449576)) (node (node (lf 97318524477583) (lf 9076536752677232869390) (lf 97318524477583) (lf 97318524477583)) (lf 1990819) (lf 3326247) (lf 109963377180726))) (node (node (node (lf 11208351879) (lf 1130517865209397262) (lf 11208351879) (lf 11208351879)) (node (lf 417835) (lf 8560036937906308562980) (lf 417835) (lf 417835)) (lf 139104127590573) (lf 3375485)) (node (node (lf 1237015) (lf 138001863344196) (lf 1237015) (lf 1237015)) (node (lf 57730333745221) (lf 1153049059096592422) (lf 57730333745221) (lf 57730333745221)) (lf 13724936101522781667380) (lf 954862082686615568)) (node (node (lf 57728185999399) (lf 1044909887320686600) (lf 57728185999399) (lf 57728185999399)) (node (lf 14430134419) (lf 140753326932056) (lf 14430134419) (lf 14430134419)) (lf 3195139) (lf 116559775957036)) (node (node (lf 16107577518) (lf 1044931880103510030) (lf 16107577518) (lf 16107577518)) (lf 15906676933) (lf 3277113) (lf 1753152))) (node (node (node (lf 9740205152083120300036) (lf 16845275156) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8389140541) (lf 1153022670682914852) (lf 8389140541) (lf 8389140541)) (lf 16175194287) (lf 1335336)) (node (node (lf 1548429) (lf 138004682096728) (lf 1548429) (lf 1548429)) (node (lf 128107132035209) (lf 114361021169744) (lf 128107132035209) (lf 128107132035209)) (lf 140204310192311) (lf 954857684640038952)) (node (node (lf 1417261) (lf 9076536751577721241612) (lf 1417261) (lf 1417261)) (lf 189121973354568) (lf 3195149) (lf 17047076910)) (node (node (lf 64325255864341) (lf 747687700647411732) (lf 64325255864341) (lf 64325255864341)) (lf 16040911015) (lf 3260741) (lf 1144030867275546700))))))
set_option maxRecDepth 524288 in
private def p19911 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcce1fc82d48463011c025804f066e272c4ca81c900d601b45c589c706662f220e4c0470182013c02589c3066e2aea0cfc27f0541011e5dd819f008e1014088831b018201ac036804909560544025822d13ce27b44cc885f080a012407782d5046204440e08baf13e2072417789eb0b660d9c4dc800907ba064c0f9812e8393012c03489ef060207244dc83e3008a13260c98130895710140888049054f06fc0a8400b8782132400542358b5a1772005c3e9001a002c2188491078a0ec45b7841283930c8c4cc419f808e1014088831b018201ac036804b13b6072457b8bbb045a08e411a823116122ba445e804901de039c50d82d5067a0bbc582854716020fbc1918a6907c601142c9809304ee0a9c255848f0982104c0cf8627026a15940f985df04a112ae2aa8b0a854f0a2c147813483931014088804902a20304025804713b622f42028111063601ac0368069038e0724255822d04622ba413b82a7009203bc50d8aff05aa0d9c18085b314d20f7400481f3051a04ba004c0090002157412844ab808e03045d44047880a04440248151008e12ac0258049177608c419b840501de0b541a882ed10ba2ebc14681e090c304440a94047880a0444024804702a116ce1eb800d00020d9c0fd82b117320942023c4050092273c16a82f306a20cd419984ab066e2e9c1188239054e01ac0368097009601a4024800d0002039c4cf8047079216cc1f5841113e6266c31183670ac217ec15845b38b66267443089bb13b22eba023c1b90222218c04a8baf0046011c4ecc19303c126761f7800d00020f2420886230ac217ec158836706ca26724cfc9f713ea27ec5d9899e939f12ac16380ef176d151e28e85468957101418d806b00da012c02483370956276417682d501de1c3a255c04b00da01ac20280490956278c16a44ab858e12aa4cbc63b0bbd0c6e060831b042a0134027804b0092265c5218a4113522e6a4cbc215009a013c0258bbb1345164e087804500450c8e0fd83228abb036c2c985dc8647002c00083e907962f0a18dc997042a0304035806d009e012c024832317360c6c56589c9017203dc009801f142e2b1456780f306f60b1c4ea82c307b61454392431b842a2e6c5d18337138e216c19982ed042a03dc5e482d508020fe418d839101a203ca18dc31b09762f1a191cbc5132e0854060804f009601244e78abb139222a40e181bb06762ee402780c100962f144cb89cf139201b403581ab1596285c07b8ac5159e2aec0e28ad5067622a41bd8379058e2b641c889d506462b4c2ae8ad107b60e6c15e432387be0c8c15e49d586c62e1c0ff8ad6939f06ac035806d009e012c0248b97066e271c1768333066a27445e482d508020fe44ea89cd0aba273c18e84b306a92f26176885b01ee0dec1bc8391063612ec25c8bc78a2e1c925e2c21517752e1e0048001170d164e32e85928c6b196c31a46498ad2192218dc31b06a92f0e2088123178316b43114bbf87c60114160455d87de0f142488431082218842ae863508dd2ef63098600970b12e40ef4997970a08544cb80c100da013c0248b9b159e2e2c50b4997842a2e144cb49a3866e268a4cbc99717792eb61ce839097170d9c004800117592e1e06d8b8706fd16b632e85ac932f01ac036804f009601245cd8337066a272c4ca89d106ce265c4e684b905e62e2a5dec04f009601245d1cb9b172f0cdc4e14b85842a0304026804f009601245cb8ba713520cdc5d189a28b670fa41e4800b00022e1420880990c5604842b5c56b0b652e9e5d380c100da013c00480011776285c567836717592eee0248ba2977303cc06780d104ee040c1c84ba7972e2e9c5dbc06b00da013c0258049066e0cd45d18995139627441b38997139a12e45c5cb8b06160d525dac09500452e9e5cb809700d601b4027804b00920ccc19b8335058e0bcc07980cf01a22e9c1c48103175e26544e589cd13a22ece1b38996975f06f40dc8276972f03045cb8ba9809e01245d18aba972f2ecc25549e1972e0ac24cbc00d00022eba255c06d00960cdc4ee899706ce2e2c185831306aa27845d484ab13bd2ece035806d0096278e0068001066e0cd417989dd132e277c4f18367175f0f241f48bae97630f245d7c41117060ac25d6c37f0c1e19742c980d6975707fc3d24ba9879200340008b8905612e9e1c88ba584d204124d4c9a9037e29025d1c11117212e7e19b8b9e974304141c48276934b0cdc4d24b9f866a07425cec51d091615125cdc111080a05525ccc5fb0cba17725c2c3e917090dd61cb8374972f036c2ff8b958c761652317c6510c5d2e1e5c38592972719742fd4b91880a054a5c7c62f0ca217f22e2c6630b892e3630086130b612e2e0068001055a2e261bf85fb170f19743074b6d87622db42fc45418a3a15025c2c00d00020f241578411170717ec32e86228c8310d4232442d82ea0732215c42b076610b22b6c56d0c812e06089811504ed2dfe0ba81a696fb16d432d85f88be72ddc14e458f8be603142b7c56f0b1d174e33185d28c7f18fc24e4b7b83ce2de60ba828704ed2dde33085ec96eb0a1c0ef81a696e7196c2da45f5812e03122b8c5710be9185e2ae86170761173e32185ce8b9319ac2e44b7186ae0dc224dc49b0a5218fe31f86618cc619822d2c66b0b4916a630a85a896df18845b6c65b0c2d) (ReplayFast.packedGroup 6 0xd9c06d4be7819a03925eec0cd01b52f565e1807102220fec0a98a6916022a545e98a81151e2f7454c83ef153208545ea86010c26195427484cb152d2f761fd811102a206e40a98895046e06645d181e097872f0c027804b17ba296a5f2cba308552f0e5748bc297c72e74534432587b6010c17782c105860c94011835b07212f8605d8bdd94d22f3e5ce89b8978701ec5e98a81054a15d432e8a8f170f17ec5c34b9d837e03ca4d4c04f00f50c66192831907211c961ed8b9c8ddb2ba403d4579952215e4376872517ba2f3c54946ed874e0e7c3928be115321bb452d8bc3009e086c4d446ed97ba2a4c37683fb0786109c1778a8107a62a5a5f0cb050e492f7e27583c097bb0f3454b472587f22f741e18724846f08cc11b827697bb2a4c1e78b6f97a62a022bcca9116de15e25edc2ef084d2f3e5e78bc2979701345e54bcf87b2057452d8a6902220fec0a884ad037e109c4dc804b151e0bbc5e74bd98bd2195a5e4c65d0c320ec25e2c3d907ee1c925b7cb6f17922f12324c6490c012f3632d864c97932a3c1fc811102a229a40df89b900962f3454082ef07b62f225ebc5750cba17ec5eacad9152d2f261fc8ba3084d2e9e1fc88950a1a29dc0ae8a5b14d204440a98151160213e427781b905aa107c5d383c096df2a3c5e98a81005a2dbc52d804f17922a5a5b7ca8f07f22dba5e9c3f905de2f461ed842896df04440a88a69037e26e40258b6f07b62f3e5408bcd952e2f2e0168bc995b2269403b4b6f96de2a6a5e3c42b174629a25e2ca5b02ba2f0e5d88a769777000c0594ba9884a2e8e25b8a9a93932ea41bf407f87e6272203ec07d000201fa5cec2ef08452e5e11781528e4b1094376c4a9153515e65488a8f1746296c027857914ee01f45d885750cba17ec39282ef172d15e60278a8f07f201f42ba85790cba184c2fd85bd0dda2eec10c821b14662a641bd8b9c977704340a38bb987e62c1454c46ed809e01f42ba865d0bf61bb25dbc37b14652ece07280cd140d2ec62878a9a97530da45034ba397462c225d3c307086d2e8e54783f9174628cc5d48a8105de2e9a5d4c02d172201fc4d2c9a50bf52e9e07782d497472a3c026807d0af617a43088380973b0b5454b82ef15022e660168ad88ddb2a3c3768b9795022e46152802d170f0ac41b38a068ddb0bbc3764b6f87f612dc212457d87f60c6a045c57d01152c261fd8860935326a403e473984aa1ce2582c50915352c060e080f295ff0bac5474af780f615ec2f4862b0821286e1f682191436268c57b41918332064413b4af7878a1042574c029140d2b6615283d306ca0ac24cec2f113392b5e0338ad585e22b42569c35706f92b4601f808495970d9c1584ac5805a01ea55dc2211435290e30985788487100402d82d4848309041358242948300ec4ea4a1b821a27ea2c2c6510b09285e086815d028a269c03d49fb87da01540a349f7821a033410c814701ca167e2dd82138c76167a107c21304ca083a4fac067172127ce23d853e93e30a5c5ce49ef84fe09ec13e8750801713d400544e787d60f1c265840b0c42196c32684e688d7043c020812c88cf11ac1da846693db02642b28445031627ae33285c78c86171a4f3c16f0369278e1f181348243042c01881850241276604680b893ab023405449d18a3a146c2a949cf970209dc26781f08cb304442fbc40302a9179e13085f70bcd175e32c85d6939b0e5c1b849cb8cba19120bbc11302ee008a4e4c21b028d271e00e83c0936314ec24649af838a077a4d6c5af0c8f18ec32349ab83ce09da4d4c147134f2dcc2b949a58cba15d24d1cb730c41267e46c81fb10fd267601f82c293370f0428f84cd072126661fa8424932b042c5c6812493230a94157485f821604823ddc2830a49176e15283c905b60aba2d9c3c905be10422cbc2510b2716d432d85da812705d404980b88ad3147427f85428acb0a142228528893710fc24d4533873214ca2b0c3070a4212042a2826d086d14c628d85308abf003c2b0855e8abb1474275854289930a5c2a342bd87b60af2255c3dd084d0c8e1e5812086370444116815280170a542a0400980120304026804f009601240058a43148226a4118c111080a05420e3c5690b2d002e004804d009e012c4d1800b001201340258337066a26ba005c04902221014005815080db12e4179842a8017071c0df800900d601b4026804b177608c44d5822f04aa26c44c8872507de0bcc17689ad134e0d9c00542318012072603480fc838f0024026804b134903ce08883fb02a1011e04981c70171003627483a30821002e006800117610026023831b018201ac036804f0096072411889c9159e03dc5628a171152025c024855d06760cf40058ad107f20b541778acb0b660d9c52d8009021e0f740f98133025e004c00a818f0326065c05c80f3086e070c1e080cf83de09da005c33d15aa22a402483231766296c565810f008a0f8c00580b90b26070c0dd80cf099209da005c33d15aa2ecc565832314b60f8c022810f0676024c255800b05922efc1618393065d12ae1f18045021e065c09a81f309560022005cad511522b4c21b800a8abb2b3c07b8ac5142e03bc16389d50f7612ae1b48ad68463011c025804f066e272c07b899500d601b40248231066a274425589cd1766271c17682d50e4a100428a44ab85e6)) (q (ReplayFast.packedGroup 6 0x2a02032c03700c9189e1498b7a8bef057c32645df86060cba2d1c9a3081d166e07d800c8b2b00dc2d98b8300c90dee0af807f0473268c208400d80d624c4006816914ee166c503800d126201ac0b48a7702c2296c547859914660bac08889f5042a2f9c11c85a2844b06ac05941538222054c0a88225175d05560888594801b24c40358aff0019019615283c9159500360328a69126201ac2ef8049009e01340258a5b146626e4088840506f606fc54c8155042a00342f4857b00fa00244ec897a8bbf2a3c4988a070c3215ec11cc5e90c222eac54b406580ca03dc51985df14b624c402682388bbf1914032c93100ca296c027823980d60fb44d24065940e03f42028065022229a449885f7009626e40df8155042a01ac11c8a9907d629dc44a86270c76177c12881ff152d17de49886ed047215ec2f4806b15320fac3158738847301ac07e893114d208e42fb81bf152a26e41f4804b134b1bb42bd85e90c562256035873988220f1c54b400d87d6003232bc36b05630a94158464f821a051a326c10d07da19322fbc1c10473018c08882390bed003631586570019166608885988c8b044439c89f48c3300a403d45fb816a008a2cdc04f0b36044452d459b809e013452d8a330b3308b44fa459588062e5a26dc48b099110f64d2807a80d72a440358bb10b290e0e032837b05a90af65dd807480d72a441fc806b05ae29dc15e8a5b021a166402d82d507062a3c44a83c307b60f645408a9715260a941b2859b1532132c4fb83f309d2193c32e86190bf619141d882b3087a136a4fbc0250109225654883f900d60b5c54d8a69096e109a31cc39306e1166e31c8a910b360f6c5d3459b95220fe403582d708510eae23883ab09d1166615e8a5b14ee24c4027815d0b320194519859b15320fcc115459b95222c1444a459992620af452d8a7715220fe403582d705aa0e0c54b859915320dec07e459982ba013c1f98b8e857b29dc54883f900d60b5c088806705aa166c15e815309f22a6454b84cb140e07fc56b8a07152e2a3c54085e10c9603bc2f48a330b322eda15eca9100ce0af45808a68857b24c44fb82bd042a2e8a15eca99152a0fbc54b84cb152201ac03383f905ae0b5427486570bd2168c15e8379146601345d942bd952201ac16b8a8f05c22a0415e8a9100ce2f8a4fbca91160a166e54888950b362e9a44ac931112a2a3a15ec33f070e0c0c1b882bc912b2a4403582e116dd18b632e862c8e4b2b445404639960a2a422f0c3d306d613822cbc15d0436165c03f45bb8166160632d85808b6b194431c459580d60b5c5e38a90845727dc50342278cd61784130406b952201ac024806700ca016c0308a5b146624c44dc810d0b2a089c2868a99152e08841f984cb09d2194c32b863b0bd216ec2bb85a30292039400280b100ed089e2ca80611372016c49880651466019c52d83f900922a3c5348bd315022f941678227153208845d482a5078615e45034227844e12b454983cf172217ec32e863717d5089e44a8425076e2c2428280bb044e08ac4bd819103c116560338a5b00b624c40328a33009229dc2da8bb90b2916d652d8a7702ba28cc534859507e22a542518a8f0b6a2a040168bd700f516d61fc87248b2b057410c810d028e16542da4bb7819a0d9c01b80da97570da41bf4b8b850e0842584c3db15022f2c54b406b952201ac49880fb01ea0bdc5198a8f14ee0214584803f1502281c5c589e0974f2a3c5408a0706ce29dc54b820f06ea2eaa584c21504322c22300ca0714ee2a5c1078600974704444fa4b8f80fe132c2748bd90b7d2e1e27c824096132c2452d4ae9940e2786066836701ca0dfc2d185e90c2118060ff87968b370fec17e8bd08af300dc1b380cd056203942fc865b0b3501ae548857907f201ac1e18a97079a0f4c5498a8105de180453449c9822208e44fa43a7874e0e7c326c219028d18ce0d584708b2b196c2b986ec80d701ac5d885948c1b0c0c19f45958b2a29dc534815d14b62c0454a806b17c225ec3198a9907de0fec0888153151e085454b84cb09d2193432d860d139118ce07981bd07f604440a9889504662e9c0c884ad03c1180625684268b2b29a42ca804f00962f3c52d407f821a01fa2cacae900f615ec2f48611151e272454b4383843608645db8a98855f17ec1b3865d0c1e0e0a035cbc300d601c42ca897b01762f8453489b914b604340ae8a7707f22f4c5408a8f054a278410a860115320fcc31981ab038a052454a85b7170e197421285fb095a0abc1898a928c670a940ef84ad15260c4c1578b8f174518060868bc517222a4c30083130c2618cc2de8ba3035607140a483f115292e8e0ef81d9091e128c0bf8a950c7b10c42244595978601c40358bd514b6057453b8a690b2a18f25c3c2a507b22a5c54984cb15b22db62188b6c8c7b2a3c52d8a9907e62f4c54082a5021a278410a863d035605242db865d170d2786152825903e603dc5478a07146603341b389e08c7b2e8c0ef459597862f4c5408bd514b629a40ae8a7700e201ac44a8bc515262a3c5c886010bfe184c31d85bd0c7a16545f489b917d6078454b836517da09640f980f7140e2f745194bed844e08ac0c84beb891e128c54a83f1035e10c42374be9951e2f4c540810d13b206ac0e28a9507e2052410a825903e603dc5038a33019a) (ReplayFast.packedGroup 6 0x542041c0af00b2090c16b800d046622544f685b5079210141f484950816020c0a886230c4228240d58b930b0200dc2ed8653016625f404389b2846703d41218233146e0bc454282d70db108ce07a8609074106461198190874302bc02c8405174605442ce824305e2190c16b800d0b0608cc0de83e9032106f651c87ed141d064614981ab079212541d0840b0696188c1868b9300ca06f4506886d142606444dc4583815e01643218ab107d2160a304c0af00b2190c12182d7001a1954304805101ea28dc51c83eb0b3a12541e4840b0c462e4c03289fc8cab016416b889513da16d42028151035626fc552460981ea02bc5d184e500b210140a88293047e07b40d582150222090c0418023010e02cc2c382130c1228dc5f38a0a8c1313941f585838486020c05780590c86044416b800d080a2e8c2ce8151079206ac149823f03da008c04380b30b0616045c9862100ca102c24a8a0e837b05040de45b594d6190c550459d815e0164202824305e2003453388930c862e8c0a88a87042a06ac0dc83e9092a06f405e897901ea28c450280510b3a2a2c2d0c0ff046d16765f3859d0b4216d432a83aa837b06e40de8a75112603d436d86df046d0e861f486090c1618d431284710742102a36fca0505122a241ba836903fe1b7a36dca75047e079c36d86e1049e1ba24f6c2f71539278e55189c9146926fe24a83e90792102c3118621172618d4329847112fa10c454f819b137312c40f049b580ca26965c1840a92e70c342ed437b86f60d2a44ac2f1150502be12182f7015d0ab61b382ac8cd70c0c19440d7878a125c20540af815e297c12182f114b229744ff803700ca0d9c2ff8b9501ea28ac06680d6815f090c17880af137a26ec4db866b01f626d2335c3ed02be01ac4c945f780aa17da057c0fb015d05060328140815f090c17880af0cd6225416b80f512e628dc36cca0b06ce00dc06686d915b22a9a4b9c243015e0bc444a866b01ea057c5178a030fdb033401b806506ce1b662ff8b9501ad0abe15780648cd72a140af8a74815f03ec029824305e20b5c0578a9d14f2269410c80f5146905063298972815f090c029810d05e20b5c07a86d90fda29ec5428a37054a086450580cd006e0d9c4dc8141074e02bc33582b0937316dc056855e8db3014c3f68a8514160d9c1ba86d88fdb0fb44dc862116e60fb43f685f7146201ac4fe49a5934a2a0a4dcc411078e0f2454447ed94f60fb43f649b386160c34054819b153d26961e48146845702cc11582ac92ff0f1c20846538066194a4bdc3d3056125de01f83db058125d601d80848fdb29d45018a7b00d629e2121c2430076197602d80848c9b193453242438e4a03d4006865d0fda1ce4121493186060caa372c0590c850dee30585fc84870034392865d01ea016c121861d01f609041bd80510dca2a0c54e8aa314ba24c453c46e580a225ec37280bd12f225dc4bf893112e925ee5548a5f04421ef2372c6e514ea280c53e8a57054a0f2411085788dcb1b9452c89ff14c20a941e4821d0af11b9610c86e486f728dc5178a31147628ac1e4805306f524c61e4837a8cbb016c199865d15060b6c54e47ed9342016c121861d137e26cc11087bd0fda0954120441586e20afa209c415073e104a1d2c10d043217dc0af81470b6e0e942af489594f22a740af8a5c8e73016c199472580b62b42007c213001d1bb618789908cd7156c2fc46639706196a32ec2e505b22a1232dc3c9081d194e18785da8ca3134c1e0464d94da057c52a464383820ffc0a8463b81aa187e5ca800e8c3b101416a4615809e285a1bdc3ed06f5165e02785968c27057c50d4607850a27b21d3c055074d0c8e0858322823f042c08f41258216049208ec10b0239048e085812285570a9415542ad854a0ab2159c2a5056505260868148828304340a04145821a05120a1c10d0285019616f80648bd31854303457b8bd215ea2b3c6130acd168630985a08b83190c2e0458d8c8616322b1c6630ac5022e331808a8c0b198c30245d58cd6175230dc63b0ca5182e328860a8aff19742bf455b8cb6156a1d8c61f0761179630e83b08bc7186c1d842618bca09822b1c5e304c1003e2b1800e8ab7156c00745678ace003a1e8c10f13c504861e881208c8b14744f945338a3614ca18dc063063512ae1fd84aa808f017c02344d38a3e134a0bec11302f914fe28e853e8a8714742a145458a3a15120a8c11102a1053e088814e826b043c09a4133821e04ca097c10f025d04c60878130886f148421b452f8a3614ba296c51b0a5907c608a81f0825b043c09645358a3614d21c1c401070515f6031857c8c57017c5ce4569852a15a22d9c0671735165618f82c0845716042fc406b85be1652006c00d01ea01aa0a3c3ed021a08e40a3406b801a08ac519806b00a226e42028a69054f016408882a680d701ac547459b80b20212035c06b0456003402c859b0b660b5c16f87248c2311fc260422b8b3608aa300cb8915b116fe248840a8b3f01540868be70b3e27ea115ca3314b6015403583ed14ee057c11545b3951e28cc006806b14ee180452d810d07da057c10c89fb0b7e17a4308862b0b66104454083c3133a0d8c1bf4601801a016c088840514d227d40a881c1037e191416a833f07160df427c86008c8b044400689f5042a2a3c51982f115d2))) (q (q (ReplayFast.packedGroup 6 0x1be03b85751726195c5b34019801e25a448a8019131e02740378aad04262d8c0b0816915c22cdc1038b1c842701bc55683dd163a03965ae82d7001e25a41738b5707f20bc2037c00f12d201bc03982d7131e24540b3815902c62d8c5708b1d166e04441fd862b0afa27e4529808900ce2e8c0a981510666085413381ab0166161c10980e506fa032c1c58bb4813b003c4b48027122a18244fc804b017601dc2ba85730afe160404e8b6302c205a40b38ae1166e2c74556820780ce10140a98193040e04b204ec00f12d202ec044804b013a2ab40ac8ae100ce0894079409d87f2003c4b4802707ba04c40bf809d0616187c5a4830f16ae0bcc21384b91639187e17782c08c13003c4b480270c362d8c3048b1d16ae18ac0608ae1009e057403b8b370aea2e4c5b3861f0cab143c5b5461f97a62d2456c8b5c8c370184007896902c22b8458e81bf046118260078969122a2c743158ae102b205745568b3707ba04cc0988193031e081413b81c3170900660078969122a0064556816702b2058c5b18ae1163a2cdc1fd86090332186603381528c13003c4b48019155a2c740b38b630b4307842cec4b716d508a625c81e08033003c4b4859d166e0064570816104511676007896902d208a658e8b63033b06541d04019922a2c740ce8195026211ac1d983b5040a054c5d78019029e05f41148276833b081c0ce455f861e1c722adc0550432193a1d6c28716fd0e861ee813085fb0d5c1c842b18c0615ac09141c586ce0ac2007c00f163906760ce812c83230f6c2ca406d87ae217c5c682b080a30f8c099400f838a27e451283a115c2016400782d705fa06440428b49007a00ec556898f021602245ae82df16c62e8c30e806d01de09545298b3700a207ec2ad42fd96ae2d7400783a115c2016417282d916c60bf45a4437b85fe0bc625c8426832300fc17d8084805f0f8c098400f87422b843728b6500b22894007898f0076021417882f705ea2d245ae8b6316ae0fa424a83c91369003e1d08ae11746085402c8a25038a27e4044802f03220bd430e8085007e00f40778b49155a294c152810b00a2033400780e483230e8457086e516ca28940e289f916ae02f40c882f105ee2d245ae8b6300ca0c3c24a837a8323016430e80f503220df21d2c19502610e8607a83a116c62d741d68a2500b60fe417b82fd05aa02145a4803d06ce0df455683570e3e03ec0ab8b3687430e841f68b5d075a07144fc8053144a1674556803d0abe2cdc0358b4907c604c40ca898f011200bc07a8a53019a0e922afc1c513f228941d6859d155a00f41f68b5d00a604345b38369078e01ac2088b490c460f8c4e58131026606540f9898f09c2022401783af0abe033407c8a528b3b0fb4029803507961674191817f0b4218845b981450b6b06ac0ec45a1881e123c0f0459d87da16ac2d68b730c46051420781ab09d3123c0ef43ad85ae2d741d68b6305be1c945a443ad96ba0b5c0e289f900a6043451284e91692016c042803d00762ab44c78b67040202241d6855b806e0a94066861f176d13a602d82fc86c312945b542a780b613a20e2c361038a156c5b1815f15c21014153455b85ee071402b8085007a2ab407d8b3702ca055c5b1862b15c108ce5ca85ae838b015c5ae8a2504662d8c17e8b49006e071401e8aad07ae03ec59b81fb024616bc5ca8bb70759071602b808505ae071217ec03f05fa0212119c23316ba28940358b4900ae2b520e2c057038a2d8c274c2f7010907160e2823387ce0fb41538ae0838b0714274823316ad13a602b855a838b00ec02b8085038a0bc45a443ab837e02e20e2c5b5155a015c01d808505ae16842ce8b57038a0eac2748ae107ce0a9a2dac0570076021416b85a10b3a2d5c0468195015204c41d982b7054e2d241d58ae08b431674046803b00ae16840428aad032a02a409882b7073619aa2d0c16506c1167602b85838076156e17a808489d300e41e5840f0c462e4c2d6899110be0c2c0bf8a40875b03d452941c5963a015c24a8b65038a27621d5c3ed075a0eac32d43ad8c462e4c5ae8065144908ce4c782330757123c24a8b65135e2c721d0c15f06c303ec59b433187da05840a2432d809e058430c42ad865a0e1c1984243806e0ab2119c6630ca508ae1b084cf01a506f62658ad909d2186c2ff40838106090c17889b705ee26f44dd80f513261fb44d0408381060bdc121414181120c3c115408381f6020c535824305e2020c0a08a6c837305ec1e0414181ea05020c8c38b067d05065338a65145a280403285ff172a2edc0ff8a70815f2e0c209408381f6020a056c0d30045020e057805904860b5c0068083028222544f685b514120a941e4840507d2125401b80f50816054451a862103560144066863508e202b41d6855a828303d4057824305ae0bc45d18215028228dc5058a8500a227820a0c0af00b210145d18151037206ac006864304860b5c2ce83c90282014451c89fd07d212544da4141842a016432182d7001a06441e480590c860b5c0068233037a0fa424a840b0c462e4c032814110da1682119c2af142106461e482a5032228e42bc8a0e83230fac1e484950816188431a8bcd0755021e311840a810702bc304808300a2278c04180510c1202bc02c864304860b5c00680f5147628dc51c840305e22e8c2ce83e90322) (ReplayFast.packedGroup 6 0x11341e0432585061364293430587be0b0a17cc5f30a4d0af614e826196ee14a2121c137044508d61ff814e8453056455e422585a20f02103c1390445071602f802283230d1c24d411d8b9e1762068c1e5044d032e2f4866681370f74097408985ee1ce203ac0e503fa0642004c03901ca2e3456c400380060cf40044049836a173c130402986d625ea007c2270b86062a004ca25001e25a40248b3700122b840ae802913f2012c068839f01962d5c05f80750aea15cc2d68b73028a2c740d5809b03ba05fc044811d1559026e1b080028113003c4b48a25005200245708049166e05744fc804b017e01d42ba857f02fe06544c780890135032e068839f144a003c4b48049166e0024570815d005227e402581c5163a032c03d86150aea06ac2bf85ad03ba05fc08e8207155904760fd811c8197071406883c300060b5c0658b6307ea109a103c195131e022405d809a81a303445ab83350005071600184a716390346512800f12d2012459b800915c2057401489f90096000c05f8075148618a4068848f163a128c5b183ed05d2103a068c00f12d2081c0248b3700122b84007896902ba289401489f9009602fc03a857501a22d8c00183f517262d740e28b4904270f6c5ed40d1801e25a4512802900122b840248b3702ba27e402580bf00ea290c31483ed05d21042024c00f12d228940048ae113f2012c0248b6302c20fb458e8b5d05d60cb42b98a4316e618a419881ab045213a4207407d87c60892024c00915c2003c4b48049155a056401489f9009601f42be807a80fb2c741098003094615d45c98b5d001e25a401480d107860f6c03e40d180060fd421382ef16ce2b645a4404980060f7458e84a3009101f60e28b48809319544cc402780860afa004c009163900661f180450589002600181c107fe019c0a8400380060344024898f0032003c4b48027001201f2013c0d1001e25a4024898f004e006403d400380062d8c5b28a430c5203441f480190822000c5b18229878e2d9a112c0450585032e00780cb12d1034600789690006032c5b1404980062d8c00789690092032e1758b5c80932c7400789690196012c4fc808d009e2b8402483aa8197000c5b180cb155a0f2c1128b6507d200640078af712d1032e1128019001e25a406589f9009601ec1148b1c819701040878061011a008c0658a25044a00640078969122a0cdc19d8b1d032a27541cd832901e60f4406881f314a6013403d80d5172a15da114c041148618a41144233835e0cc2112c00f044a25a2114cb6500062d8c1f48019032a04c41e18410844b00a4512400380062c720a9c0430b2903ce19d839081cb07f40a940b387ae2642001c0190006039405980f307b60fe42ce842682a70f5409140f396ae263c007896916920ab416e855e81cb2d74007896901e603945a483db07f20672072c00f12d2000c4c7802702a6006421e800f12d2000c4c7802715b22d9a059c0b3155a039416b800f12d2000c4c7802702a6006406080790aea2e4c11282ef169108961eb86ec81670fe41ee80b316ae12e421380b301cb0bcc5ab40b381ca2d2400789690006263c00c83410165039607283dd0006263c00c800f12d20fe40ce8b5701820c920cec4b905f2109a072c3dd01c90666182843681b70fe421340b3855a030418786d68007003c4b48003004a00ac0ce8aac8007000c25c815300322d94007896901b62b841f881990ae601ec16b83f9066e109c4fc83dd035e2ab4059814483332d941f8800302a600645b98145035e089206dc0db166e000c25c81530032003c4b4819900f615dc4cb82f3174612ac10a8aad04a207f45b3419987f60b5c2558427155a0f0c5d18b67042a07f40918191846a09420a9c00f12d2013c0258ae10c5627e2079c0e505c2054a06dca25000612e40f08243032a2ab40bf800f12d200a45ae8019019a2d9c1ea83690402217c11980da8167003c4b4802b0b7a290c03d82d716ba0b845a480430321000e5ab8019001e25a40cc82bd15c218ac4fc804b017e08a45ae807d0aea15cc5c9858100ce03cc0d580b300062d9c56c8b49064b0bbc36a42bd80322d940078969009e0fc419289f9017e06bc0a285b90b7a161452182bc864b2d941f8800f12d22cdc00c808d04520c9403082ef0b0d0c9659b867d011a003c4b4891500c20cec1928587969200b405c81ab0c2908a60078969040f0b9c5ae4199922a16840cc820715c20fec30c4207801e25a45ab82070b420654556802b02fe0064027807b001e25a401585750b5a217c1ea8b66840f003c4b482dd01ca054e1ed8b48813b0fc402780bf035e01e4037c9a7028900665b2800f12d2245400c8011004a02745b1857d040e263c021804116922ab4512815902c60f5c5708b1d166e0fec315815313f20664025822916ae02fc037457d963a084e2be8213169115f61ed80e48427003c4b482e116b9081e58e809d16c60094008800f12d2081c5708159155a01145a482131449090e07b8a528427003c4b48213018202ec5ab8225866e27e2109c00f12d2013c03b85750ae62e4c2c0821313f20cdc5ab830f04862d72109c00f12d2013c04481af0165081e00789690c5603cc4fc81ab0096022405d80770b7615ca04ec025001e25a40b38aad008a01045a48a25131e0f24007896905c6186c4fc804b0176)) (q (ReplayFast.packedGroup 6 0x12c44f841bb895227c20ccc08108ea1b34115835108f606640dd839b0606199c1a641bb88f60d4413f824703b20b2c15185ed0b8a27da0ccc47b0a3a0a5c4f885050b0e0b244fc84b703760664144820493f30c0c1a8861105de0e6c194450593e2153420e438b839a0e2c0e842059702081413b44c98a3a13241c88401099a0ddc28241b9970206e413b450783c609c4111813703a9081610281eb0a0e0f024fbc77b0ece20140b78968937b01041d045f58bea041220ec767132620121c5c05f10c108ae143822b083a0e2c1a8847b05961f8a20ec22b083a26e62a687e2883b11ec1a886a90ac2191425e841d082e0f0427d87de893f05b40d4422b93c208aa1c5c49f032e12c44dc8544859710842a684c48457095c115847b0596107425b84170c8a15842a2826b050e084408783c109f6205a165c47b06a20a1c12980fb12f60c041c582cb137309ac10842cb8a3a0b2c2a3465181621dea1c5c19500320b3e1cb810485970a1c165827104210b2e2008287170209dc0d481eb03d2028c04f8505059e008a115c9f7050e11ec4fc89b9083a105c25a822b04d609b429c81a5034e043c333838b060e1942115c2870a3a151c07b8b81137a09c40bc83c10456084409382cb02ed26f614389bc93f30d4426149f7850e147414b81d702ea06941028b78858b010c16246cd8d9a27d612b87e293e704e456149ed812e03224f1c05917351b36123827f0d9a10e415e49e1887209fc12382bc8d9b095c2ac86cc856b0ad419446cd8d9a078458f881d137f11043b346cd84fe091c15185ed0cc220741c086cd100926f60d2820504ed26ee4cb87008d9b0a1c23cc39b0d9911d6040847908ea1eba4dcc351098111d63d8847508721e344dbc27f04c20a824bec66309b511d623a897c92d311144b444758842153423a8516936b15344f8497d8f1a1eb413f897d0ae21eb43a684410f1a09fc294497d934e25f43ce49b38a32144c20f8662934f09fc4d0c5710701263e27a84da88f31ec404087af131e153423c499d887214a24c7c78d04fe1eb412382a30bda19844c7874d132f1104294498f8f1a09fc3d68247054617b4330838112f61e724bec39b014e0d361a685de92f70e6c4bd4483851a029c0d34199890606624bdc28d0d9911e6322847589e61ea2040c7b3104a209c4bd87e704fe11e4413808112f61f9c4c784750ed625f44c9c27f0aca15c63348571054111d63f3842104fe0a843a085eb0baa10bc28a87cd09ca093423a498f8fce209c410827f054217b4330838112fb0e6c404497b84ae2092040c08110490e9602083a48c7f10fc1a3863f07011b360538104870310fc2944081904e1f9c13f838104ae020423cc4390a5219a42b887410dc210bc3e640818fce095c3a084210d9e1454272842f0f9a1b8412685eb0bda175433084750ed6159440483530512217c10781e9005e020407a83008103083c08280fd007a028404044758d9e217c0f1826b04e207ac111813702721dfc23c81d708ea0732283c2b707c90e06413855504ae0e04144820f02620412217c1e710bd0e063f382d70a32106420f87410a26139413f86d10d9a1b3c15085eb0baa217c0f181eb03ce0f043e68507049a088c59a813b070210bc4bc8b39167a183c40983cd09ab13545e4497986ae27324bbc117031125a604c818a88ef17242f5447388e611dc1e049158512041223cc28703ae04a40ba81a488eb11d423c83c08c3f0bac30f460987da1822157c2df055d16fe1f485be912b0f1c2ec465787aa195a2bfc35f0afd217e144820c833b0f6c0ce4233809e08ca036c03900d9160e02d8582816700e405945a1873a1682109c3f90425214e1708b98805300dc014439f850a0e7a3ddc5f30f7500be022802e8c3b019c30e47ed8cd215c40cf473984fa0a6a392c5770ddb15644f846e990a60e42370c24d054507160e681d1011a071236fc48709e214fa36dc4f30a25199e333833e8db30e6c08246d5869e177a33ec47b0b0e199e03089d88cc713c45ef4331809e0cc230fc3c9134a2e622dfc3c50b7d0bde04482f707b6267417e897686670f6c177861f00ce0b0c19982fd87260c0c17e465b924e277c0b089c28caf0804091465584021c222d1c5a3028908e611c8144828f08640a3431d863a118a30dc3d70072186a324c03907ae217a30dc991171a217a30cc3c913210bb6176831d177d04c602081308bdf0f6428785ee88ab011422a46158c8e13822f0c6490bc116f625683fb0b7904c61f081a102610206040802281b712b41ec80da88ab065c22a460d82b201e2304c3c502c2103a118c067046116f61ec842685f70f7c01f82fb0b7917be25484248bd311fc0e645e5870603f22ecc3eb082116f618e82c08b77058c03d43b18ad60ec22dcc21b0e09114e4ca89908897112c22983c08b43153c296459d8a9e16161ce85848b2b175c2f7418d86ae0dba0c4c18d04ba06222c3c34f0c19161614885308b030e7429643ab84fa0eaa0e9c4f30a85073e0e9826d039d15fe074837c8afb153427986448aef13cc26d45738b9206c22b3c403029d157e0b7860689d30d7c06944ab80be2e6a24dc309012911561f08130889b05bc007443d844e170c0c3412f94e62c7c1f0812e87eb13d42a143d187c214d21d5c16f03150e7e222852a86c3159c2f2432d88aa) (ReplayFast.packedGroup 6 0xd443fb882108f2202431f84090e810d4613f82a10a4602041d0828708f2147431381f300c60d5413f85ed0be219842c686ed069a0d441c087c30e5a1fac1268409069227c426d8509165d0d461aa827f0fe21cec3e38803049a01cc1a28351019214a4160831316450ed62ac84508743148c0f98063010205d40eb83a10fee0a1c23c8809068a09fc15082870bda17c4330858d0a5210e43a081a700e627b21d0c51d052e11f41d0805e810310bc04042178a42105a102c5a50b920814113416b87362012040c2170efe067c2f885c1042e148c0f9820f022e02040b5421f80ae02120b5c7cd0fee1d04126813900e605aa10bc42f076a085c13f82a10bda1714330821f051210641c080b10e8e1dcc220839b020a025c158c977041d087e10b827f054217c42c685ed0cc20ed429181f300c60a2410f8381132e1d5c3ad8349073617d210fc27f054217ac2d287790f8e1d94084816f043e0ac223ac44102de061a1dac42f076910660588778876b085c13f82a10bda1984294843910be09c40ef84830b6617841c08418842f11ec10b42b782722712121c28704ee08240938176842f10bc10b400b8a9a002a10bc24304fe0a8415b854d042d0ade144827f0bda17144fb834f06060e6c23b421f843e089a121c3b5048613cc15b80b10eed0ade12184eb09e613c42a684e50eee0adc2f587c504fe0a6c143824d0cfe0cb42b08545078209ac09442b78e6a1f1412fc5d50b9204e412684c484871dec13f82a109ca0adc3e485eb0baa217c0f182070e7906b612f81ad044506660318475048602040cc84bc8abb263c3764537850a17140c58969012e1f6c14486d8897b10bc25e87250fbd133605b85fa899307a45bc44bd8ee202c425e84c908da1dc43dc871903be08d409c8ab7158206dc10e85d10b520422264c7b9046a132225ec3b5099a1ee43f184f1029e12f2266c55909e61f7a264c537097b1dc438c81df13e50d46093820e85972b6c52782191661090e031824301020b2c4dc89f085970b2c3f1424380c61aa4040835108f61f8c210854d0c8a1b7c25e84eb0659018e23a808100c6090c1a8847b09920b2c266453d81621dba165c47b06a2076416544cd8512130c0828667083b0c0c20e44c988ea06640318287010211ec1a884c90842153416584bd0a8a065c135820889930b1c40b44c5840e097c0d844c38736107224cc1a90962068a23bc66702090ac60cf816f0ae617aa121c0630102090c15884db052e11f423b876713262014243c3030736132202fc1d700bd11de0eb8175085a100c1c542b1833210bc23a424380c626d40404063833211d4040824300c61564158821688c3037c07e42b18ab20ac40ef845195ea0ade3e4824d0e790ac62ac881d08a207743f6827f0702131416b84670c820f0c1f082b707b20ac2228c1e7050e0832094c1290411018e121819908ea02040318217076a13cc27884f5102a11440ee827f054217b4330814f1376265c3a385c70ea511461da853903be0ed427a827f054217b433084f309e220541c0814f08320a1c28e8b81090e11842288662876b06cc2a342178a8a06ce13582630419018e04084750332090c10b853b0a6e11b413f83b503ba018c15085f10ada06cc28a8407093208d422087470ea6171c38041b3836604dc2f041b38eca1de40b7819f08ee06ca1dac53b0a6e11b413f851d076a018c15085ed0be219842b683810a2a101c24c81df046a10e420c8487899a120a20cc7c30ee6171c396406383ce08fc11e83ff00c6054220bc17904ed0ed6143846d0ef2067c2f585c9076a077c11a85e0876b079c11e8137036605b413b4217842e0ee41da89b2842f09fc20c81dd0c82085c58f84410e8e02c419e89e4842f11b43b28779016205bc0da85cb0ba2173c24084870ac616a42f8841702121ce42ae8217052a1f1a20cc51d050e146420c85130a7a13ac26145e18ef21f1c39d85c7827215961268ab689872e0424083c08487020437684c3010211d40cc84db0486078427a84f1052e1412283c27104ce06e2282c38b099b09c4133820c898b26fc58f44c389160202225c5e1005110de34583c0856329cc57a8afd163202cc01c81650561105e36183c0875b11043ad424384860e8621c89b68487090c1a6c129041d090e24589f10ab2147414b8287170225f40ba808d860e10da02fc175050e10b40e883ad034a0444046805f024e2de4115c1e9004507ae1268af483770a1c5bc8b8103d60f020ccc47501021b341158199037607640dd82430eaa1dc42af87db06a60d340dd847b0eaa1dc42af87db06a61304181866705de0ab2121c47b0eaa1dc42af87db06a6090c0ec83530d52147426284170896161c32284cd073603ca121c1d9098508160d8821f021106ee0dd82050e3211f43aa824704861f6c4dc835308fa12f421087e284870a5c28e844501321594303865f0cca05b412f85d50b1a171c14482770312079c3dc84db09ca088c28381590156030a0ddc3a1037611f414b8755048e1f6c2b2865f0baa136c27282530f72181c0b6825f048607321d0c47d0eaa14143ed83530982105c14b82890736094c1c5810504e202941d082108a0b11f414b851d05120d4426084170c0e05b44d5838a833327840cc434d89520d320ddc1bb06a60d361cd828901f604141938300840b)))) (q (q (q (ReplayFast.packedGroup 6 0x218205dc477097a02ec05f8984811715242c2407182a20e7400c828b018e07cc02f82530ee21d5435386ab0f721c640ec810502de04e404b80b10362172c2e885a90ade042406180e301c201c42d9808b0c7628520a8c289018e006402f82530ee21d543f287b90e3205bc14280b108a204e40d885c30b9625a429b87db08820e6c3f082b10fcd031e063834d050e15240a8430784fa0a82112c33f060e08921a6c585018f017c0634317852a0fd2063c3170fc21dc405880190eaa1f94220816f03e6066429b87d50b16169c1a481090906031a18bc7e500321d543b882870abe1f6c1cd8289056319f4082428780be1f9a09fc13f027a0d8212dc4010a05090e2e4825b036908a60b28abc83cf24e44958165127506ee1c6838906dd054602f87e2816f02dc5368229128902de05b816102ce2952094c62f0c49049e05d893e81d72524561815914e502de496815b126d02361ff848c81032adc0d78af08033017c4fa81b300310176196808d0781006602f89f500ba017c3548019016e079c0a681290101039e02f89f4816f2e8c02ec05f13ea017c00c805d085a122c3f3405d816e00642428489062e09cc02e40b7803205d40ea805f0d5202d405b81268103189c28f8521078101761a681ba8033017c4fa801880af02044a440198562017c00c8151085e1dc438c814f09560fec05884348033017c15880190f72079c11d871901ea08ac07580e70485006602f877105620a1c38c81390162270c23c8a150032017402b8461147d0066143809313b2068c16787dd00322afc1b58ab8897b249c4b880c113b504a61438128886b249c21a89d6890f20d445c8169118105464f1805903ce054223bc927124a02f44a0443582d2277a115c8b91146057441a4127850e083c10681270455037e06f893c883b04e43e34417884a26641fb854087570fdc281435180ae021400980b8862f0a1c1048195031e2e820a8c151080603d411f42b183be017c3f387df0afa1f8a12ecac9127a058c531425b88da151211ac05d0125071611a85670a81068602c88608337261c4a180bb13b9062e1b28b2a82db1dcc09c87c281570a5427f80aa82d7029c1cd85de81bf24d40ad896680c7018c3e540dd84fe149a062c4ff0a8d02ae23d85468103262405d89e480bf020412b80c500be0a2c06e80df0ed609f41ce853501560ac206fc05f0516020412b839d041e04140d0853481bb15244f8405f81ba017c41380c513e2017c06f8827018a020412b854d03c20c5a06fc05f018a1b24413808104ae0d3424584db0cc60c5c107819702f503160408257085e020412b8289018a0e742c2820f020a14d42a48097034210e43e6877f06a21daa062c08100be209c3e5877d018a096c3b440c580be1df4144825708f20d3405880df02d60314231843502d9031602f828908f2201c3be80b101be05ac40f83470f96095c0c5809704ba03120c5c28903162dd20b5c7cb0e7e09340b540df80be1df4058828908f2201c12b87cb0a9a207c1a3825d018e01a407e80df021216942f586e10e7d05b63e5885f041e09ac0cb85470e7e159c0b6418b869a1b243e5827104da05e41048663031e151c39f823502db018c2b24081810203760f3825310bd02ae2e284168103209404089f10755020620e8289073a041404b805f0756020406e8557052e066c24584db038a11dc2f685c5015614d43b3843905120e74082809704fa062c0f0816d071502ae27e8403015511de150827d0ecd02ae23b80ab03c2073a23bc5f10b1a031440a834710010716245848683370a241ce810501460a5c264817505122e041ce848b038a066c29a441d80be0eac20e8081810227c4412417b82f602321d5c3ab08ee0a241ce8105012e1f2440e877b0ca209740628347100a11e43b3825b84fa05bc12d82a084bb16242c685a50b9217c408482a30542086412e81b085630a241ce8105012e10e4158448381be072223bc05f10450eae02f8823010216121a8c27d02de0eac22885c284b711442f5416b8efa018c39f83510bd60a6c12e825b036217342eb816b044511460588204839b136c1c58403039910763768826876b077c57a435184be05ae272864481bb147428d8826810320942a5882280e7115c29940638e7e04e43be405f8a4607cc031808104ae091c13f805f0ab20a8c2f6866100e6077c0f0897b13e220841c0880880e710ac58c80fb12922c4c17587f280bf148c0f980630102095c123828900be0a8c2f8858d00e611fc0b587f70ed61d0406e89930156161c404416b84a6095c22840738102091c29181f300c6017c15185f10b1a0a2412b84c303b2041407d8097083a05ac1a887f70aa61d04039894886a311ec333416b86821944062405f84ae091c13f816b08fe0a7c2f68661104a147414b805e82d7091c15185f10b1a0a2412b865102d507ae058870282d71cf43f980dd80e6030c0638097068a05ac0824081885e148c1a880dd010207841da83170aaa1f340f58740862f0a5c24584db09e2141206ec42f01b907a61a282a9062d0376040835108ee1b3c3b58993101211fc144839b020a029442f826b04e207a426680d997460752002c0dd000a036223bc9f10a9a11463b38993100a27c42a6847d090d105e2f682a087430934352405f933a017a1a8c28704fe148c0f980630742) (ReplayFast.packedGroup 6 0x29fc284850d083e0f741ec83db076e02cc130824f166a046c1ed850d0a122cf41458b2a84c3083c3cc804903ce0ac43c987490f2204ee221826081670edc1ed83d907ba107c1e1850d0a12083c229841d01661c1c228824d0f0102ce20e85090a1a107c1ee83d907b60edc107845301661c3c1248b2b167229fc21f84410c3502ce20e83b70a12143420f83dd07b20f6c10784530786093c5958b3d167229fc15284d7087e10ec08580b30bf2185c5d18ac90276106220ec41f0839116e26c805088a7114c27a87d888a71c5c3c587b704962cd459c818b087e1f443e7839306da0d5c3e9445196562ce453f843f088200e422944198832107627c84f50fdd10663de84f30f81105e1c18ba314a2086456e43b78a1a0f7410783b68317062c59e43b787b60dd420d83b70e1a1e3c284850d07b61e8c20c841703162cd220cc41b076e1c343c78419082f09343c484f90f550ede1db83db06e90ede284841b07b216041db84170e361cc426c841d0e26092420c441d89f21cda20bc41b0fc2142428683dd049e105c20cc5090a1a2cf220bca7f040228821dbc41b103d0dde1bb8954876b0ed449a815712990ed630e825c84c309845b443958072055c1ca8ae50b620d945de82b2872b04940ab81fd15c90dde546816316550c9e0068b4316b20c5c01c8365132a0aca18bc00d16b207f459842c596722abc0ab8ae2851f187427c8ba285170d943004279966a2a940b1896284cf2e34159426196be0d945a54237935a060a06cc26704c6107c19b80d903aa13e430e41f184f611043dd41eb84fe1104130830683cf0a3c23041d3806a195a0bdc48502f50506015800c817b02f40a041d1854a15e20e2c95105b6257a0dbc257041d06ce1c7833e82f310141e0416b864e05aa02ec2e315cd007e1e0817900b9005600f801501510666087819883630b8c59f4199822606920c8c3e108d10026170800882fb0a2c29a416d873a14d2009c55313a22eb2008c013002202e20b5c3df058902b607c80ac829f016c01e8084825f086403a411d823a053c097815b02ce079a0a7c11d02d2057c0f3412f925e058452b411d823a04bc0ab816303cd04be56381591295047653d8a5f02ba24ca079c37701e5018e08a820a80af116c1a7816a80a309fc2b880dc80930e54296404780320144023829509060a5c0ef84510b0a014402b8047052e077c14a86df029e012408e897b025e2b0c07d806302da25241a38161161618fc1aa8283033104be38c870b0e7e1cb413d89a0823b01240288047052e077c08e8ac301f62524075816101362c6208ec7190e1609ec097405780a2011c14a8483052e1f8439d87ad0ef2106420e87c704f60a6c2f585c904be06dc272846d0a7d01260288047052a120c14b83b4808f015c02381b300a21474024828d170227c40ef81c50a8a150c236848109ca08dc08e8af504b225ec331850d026603ec1f18375067a196c0d8853d095609fc0c88416808f015c028851d00920a344f881df0a860c5c1db822f008e2bd44f2847708e9015e02887190e16015c38882490e6a27c40e981df08a1015e2b48734809307840be81d1009209e4148812f036601444f881c50a862bd412c850d026611ac0968013002200f405c805682fb0124148805113e2151418b846d091104be38c870b0e021cfc150812f0bd9012625e80510a3a07440f089f1038a15142a1846d090208dc0be812d009206cc57a81f104b10126385870103d61c0c024873e82fb004c00a817d139d12f602889f10a8a0c5c23682370911074602887e10e761eb43b2824f0e7217ac4f887790832074208ec77908321cec20e87c70f5a06dc0f2811d040d12ae0588770846f0e74298418d872e0632023c047046d12263288488893f0ffc1e04489903a1ebc3b3877b0092208a241c1b30e221c2c1248718883b1de420e873a882f1f6c3ce82430ff10ede56183b715ea03ec0758949082e058458c43b782ae057c5398417163107c6286813381f602da00dc13300360edc0f8441787ba105a23cc01f003602e223bc24f0fc511d6058876c88c3117c297445d82322992228c25915e90e0626781f0848709fc12485f3064901462c287e710421d0400c87b3049e09ec14d85ed0cc2209c1c0880912f607843d987410ed604644108051104d04be3308441025e14941008a1e83030a040c081fd03ea090a13ec27b04fa1d32200c4ed09ee0cb21d6c40113350a160b782810ac507e63308525036b17142b181f9030d0126220816f050a01240da85cb0b8a198423a81f90a5501c603888070ed2110c40f407180e210fc1d6407180e21d9221ac1e505361654111442f87c2118a08bc117093d0ffe010801d01710fd627a8546874713fc569439989a20d7c0f843618fc60d843e4436f83ca080a19cc4c7067212fa094c12908910d8612487ae869b163c15142b18732117429640c5852a0312143c3f90781094e19288128487179c334852483a305bc12141cd8082072e1ee813280a311040974045808a01420d9c1b30f0e093c3dc41b3849609343c641b181621df20c1c4e30746137a093c983024e275a073c03b0b3501c6222880280bf060c292401980be1f8c00c80e700e20a1c4da81e081cf039c217885f036601c402f87e7091609c40e6415193d61492071c3e108c9031e0e881cb07fe)) (q (ReplayFast.packedGroup 6 0xb2c41f828b10760bb40a988410c5e10c42f184cb1089054e09d83fd10862efc185802f02fe0f8c165883f04ea09a41768153034e21040ed863c838f071c16f82e305ae053c41e41c785960b5c0e3814f107d0b2e08783dd04cd0b1619b8866858300b44b941798a42147c0bc42b38c5a135422342b18a42146c461831d1179096e28f851d04b50ab641d828b85ca20f2143c3c5078e244c17688f484bb0fb4027825d117509e65c180d484cf148428f828684c301040ca89d481c712cc071425d84ba0f24208425d8c52290c0e442518626264211bc2eb1155089619b8864841f22a445382ed115d079e25288b681c7148428d80e282f70ff409d817a83b7148428d848f09222104071c19701c5073619a884283930b8c56241c785c223ea0d0c3c5092210320c5c18b11be0b6c476419d85ca22fa0c5c2df05ca23720bdc33511b905261fe88c48277148428f810f07c60f02097c3cd06ca0c3415540d986ca0f4c27040d587da1042066c3ed0b450166066803501aa16440e38b730b620e9c091402580b2009401f850d05ae1792012c059002e01241fb82d7084e00142868509004a04ec01e808909da13e4239822507820364256817b00210366107837516162bf416b82d916c2288c552841703fa0dac3c1402585ae0a3c02c812f05ae00f401280d882830da438440d980920fdc21384b9000a14241c18b21158629cc523821901b104be02483f705ae109c25c8509025d016602483f705ae109c28482a700b204ec25c812f825e2bf41708b12825f01241fb8427097204ba09dc13b12aa258c16c895c827704ec17382e1168504ee5a382dd16a5016628483f70092001415382d7084e0b0c16083930276258c5b0890506660e0c56e8a5102ba08640a481410682177c5898059154a00ac03a4149895a2c4a09dc2d7054e04ec17381418282012416083f7084e14241a78b0a8283012416182c107260fdc21380050a1a14240ce84ad11f22d642ef8383066601641658adb028200340ae80748277012416182c107260fdc21380050a1225bc4248333070624f44948055043204bc0ce80db0946177c4b6805907e224d40fe815704a2164c327412f8a122522083c67f07421aa206cc15700e9026e33c867b049219da03bc15715850016284850d11b6001403b82f7129901de28681c9000a0bbc1c1406d8056183202cc195005d0016286850915ea14242868b2b166a2cf406c894d10a6180c2bd802d00b2041c59880051492013403d8077017e03044f4898b0c562b240ac8a7f032a26f2002c5090a1a041c5988b2b166a2cf406c894d10a6180c2bd802d00b20e0c21089c91592013c0028b3b067a27a405f8076800b013c5958b35167a214c2ff8b950bf22dcc0c583f100da29fc04d81f3000a288204dcb31166a062c595809b039a065c4c582ad06ea2ce418784930ff5041e02483f709720bcc213406d82b201b40a2817f0356076a06cc0590a12143459a818b16562cf402483f715ea03641bd8b3081b30dfc1e9860f17260aac56c830d061e00e459c898b026229fa02cc50d0a122cac59a804907ee0b5c16c8b3105e22bd2024c0d90166016402483db07ba107c28683f70a120e0c044812f09f2068409d82d9001a00e408382cb00ea2d6209dca4b159a1c4410c8b2a825f04bc0f380b2825f01641ed83d907ba1434284812f0bba16b40a48b39155e2d2c09d8b68829302cc284850d07860f741ed804900b2036409785dd0b5a2bf416c8a730072048409189890b060c5a097c3f70166022427c81a1083e0e0c02c83dd0a1a14245618a4715ea29cc590821903fa094206cc50916260fdc059808909f2068420f838300b201241db83db07b2106c1ee850d03be078415380d9004a00ec1568149025e2cb20a4c34906861b5a097c00d16a229340978ace827700e407240b387b614240598b470a1202cc4b185090a1a107c0598b3500b20f740168aa516c201d410a84168167016402483b707b60f641ee841f0786143428480b3027605244b78935129a00e41b281fd046e03920a4c5090a1a0f0c20f83dd07b60edc024805907b202cc4aa813b85c22a345a68b2b005607f409180750b5616bc10a8b730c8e13741d4838317462b342ad8a4a823726b409140b3816625ac1708b4a816702cc1708b2b169a2a341c1802b149601d410a821917462b32059c441087e24d44b7895506ca192401c826680b301241ed83dd083e14341fb8509020e01641bb827905c20ed449a84f902ae0974033886080b31424059810707ba0fdc552815700b22b72059c10707b60f741fb850901662a340ab8059159902ce05983b70276110421f810700920f6c1ee841f078614341fb850905b20c9c04484f903420e5453183830b060cdc19a811b1302270451e8055156600cc10c81af07e20acc5be814882770f641ee850d07ee1424162805980b204ec4304107809214242868b3507b62cac16c841f16620cdc1c189e9020e292209dc4f9011102ce284841b016604ea0f3c41b03c203640ef413b808e1be206cc17507b20f742c1833501b206a2092c0390249046e5468ab506ca2a92059c3d90a121602024c3d9083e142405980490b021f5a024c0b3076e0f6c1ec841f0a12046c393804903ce0ac438f86fd02761c7208dc5090a1a107c1ee83d907b60edc0598261049e) (ReplayFast.packedGroup 6 0x4a401b80d791660e241c6836d11560d940f387fa806f0fb4001802f006e26942ed4037805e00dc4d2802f05560bbc43c4029800e000c1a08129005e20fc4218839061a21140bd80d70c462e4c014417b907e0fb41f58833108e019c3218155090e038e180871c800f060c1f483c50006124c2188341025200bc0bd80070b7e188c310862d0c6a038c42e8261109e0c4431e817f0b6a11c2071c471035606bc11888a6800f00bc001818307d206440178003000e038c5c9806510fd038e071812e800f000c18683e9078a00bc4808007055606f65c98190800f0c3415283e9078a124c218802f0b7e188c5c982b3000e25ca0bdc49308da10e41a08389071a22ec26088c7061a05ec45f41918c46035a0c1c90b00062384186834102520e241c688fb06da14741b287fe82f70db40b4c3650ff502b6287842480d712ec143400380d6000c16580ad0a36147448780af89761552035c2cb1182000e001806b02f62392035c003015a01ac17a81cc80d7000c056806b066a2464057848f050e2472057c16911620fb40574169974608bc48d83eb015f187c47f408782c2013c066406b800602b419a88d702d2146c28e806b091e155448e406b805e23fc48c80af10a5000e056800309220fa417a806b117620d445f861f118d01ae056806b05ea0fa40018491010e060c5c9819100060f1401781bd02d2103c3148a4311ce0f140178251005e00b430c830b02d20724025885904c2219a0dec8cd11a201944394191815a000c035849107d20bd40438183172610c40178191119a214c4684191878a101c28d816903221d0c3a284bb0a3106461c6838906da2e4c0e384bb0d060b6a0c1c3e9092210c41e2802f0c4618dc207860902d2083c452408780060f1401780871072000c1e2802f07120e345c989cb04a220a40ca846b107a07cc422836503060db41558445109212ec3b0406b85ea0fa40018491086200bc0c886230c422e4c5b98635037a083c0358839108a00a6014882c841f18cc118406b972600bc0358233114e22cc014886e80d7000c1f4802f058a01ac0868161009e193c10a8b9307d21244218820f04b6142c0e3420f878a101c10784cb17921a1434184bb0a21083e19b8868837b00bc41a81c11146058412e419180060f14017840a82a7182445140e39726188c2df406b866e216a001c2cb041e0cd40a980e311c624441f4800311c623f4035887c8007038c17a8841005a00bc10d8161115e2e8c10a822f1226000c0de88fc82a709d413782790322228c0b0815305eb0bd40a74279917609e41e4802f118a0fa42084279805e188c5c988c302622134019861906160c5c25788ca838309d41378191973e08c2056c129015a0ccc47840ad8322237416588ef079200bc05688f3062616fa056c0ad119e0b2c477819111ba0f2401785210a3a0ff41c98327091e123445e819503822144454827904a10c9e16588ef015a233c1c988f511ba00bc2098623172600a443b40ad859623bc47a802f015a22a45d18067042a08bc47b832711e6190c45e43278922139a056c8f5032202b446e43138c462e4c128832710a102b6189812b059623bc1e4802f04ea0e3c139838d021e21dc0148b930c4616fc06a88f302c222f441d833d032a016c04a80ac86270b2c47783ed021a0f24152802f0a420e3c28f8389021e0eb41e088f710ee0ff4265802916da23ca0c8c2cb11de04a4017837710a2064447888f511ba0f241288b930c460c4c46785bf11e60dfc1c9c16902be22f441d86e511510646290851b03210c4e46e8313072623741c4851b071a23b41b683650ff90e4e46e83c904a22e4c31185bf11e60c4c1c4838d11f20e4c28588f711da0db41f58365081611043ac43938eba110445e84a510150dde16588ef11ba04a4017813108d623c40f988f506ee21dc1b5802908960dec2ff84cb0c8e23dc47c81830a1610fc220875c86ff23d446e83890a360e34476836d06ca1cac37f84450e650dee1e4802908962e4c1d4808686ef11ac1b1c26904e60832199c19711790c9e0ca88bc863b06540f043178a42146c21741978a42146c1f0819708d10bde47e81310dd10946019825085e70c3418782f190fa04c442542ef86ca21fa176c6e511750b6e34084d50e610b5e253808c8563147c28e8403045e140a145c7270e3e136438342878a3614742aa408d8a4214740e0808c82a7054c420422581f2212210dc8d502d22102107c90701c623020e3c8eb120a2e64490415381c620d2094c38f07120cac0988328805f0b5c017814f02a500be01782cb038e238416b804580fa2efc1c68638805f071c16b82e905d6086c094840902c2237c290838f0712043c01783e3008a04ec5df807d02fe05e41d681f307fa0c2c1b1820f116a22c431e88b30c62132c30a4129821e237c01783e302762efc0bf817907ce0ff4185812911fe04ec1f383e3044a10340d0848f0562115447e4225977e0c2c017817f0c4618843168b730466089421884910891089611288f108aa22f2112c2ed044904a610788b10862124409481a08437071c14388de83b7086c38a4153859620fc0a983c71089054e165883f055a076c1d781c710720b5c03e8363008a07cc0a986310c8e138442241db821e071c41c83e302f220cc086813b07fa210c1c48521071e0eb442383e705ae))) (q (q (ReplayFast.packedGroup 6 0x941fc850f071e0e241c68bd3085617bc1b68329096e22fc45e88c31176231c18682d906ca1fa2019c06f00d9009625a8286800b009400188a1071a00140198037121e056c45b861d0b320df201bc881000a248c00188a104d20e2428d8273071a0fe44908211040200dc475837306d61e9c34b826707b2245c482803989960f5406c87a50c96106c2b587a30882049201bc88100062284490820104e609a410885210a3e0e241c683db078224141b883690d2d00ce4828005124609bc139838d006623ac01b888b06fa187445b824504421ef416f82e1121e02244244037806623ac012803705c2089201bc03311d60e241c6892106da0d9438f4033800a00cc20283f9121e00dc01c82eb01ea212201cc005006610141fc8037116e013401c8848806f248c48788b7111608842cf888080670014491800311420e34019890f079600dc2ec862116e60154445837d1576187445b4055800a00cc01b802500722124026831b116d013600188a11246243c1e585d9005618a452189a8807303e40124037800a248c019890f07d600941c682eb05ca212447c805b066a0bec19b82d5123a245c435837d0342166431088b716e606bc02981448067148428f83db138e0f0416a801705860e245b84005804a091c1c1888b0066243c00282b1025222dc02a803717a608544828003114223ac1eb81d1110100de01282470066243c00282b1116e241400188a1007205645e98849119623ac01b80e2807300941238033121e00144828003114209a41c48273071a2f4c475836d1242220410880390ca900ce012803301f62122019c025120a0e0c4458003114200ac1758167009a01ec52186290796035445b806702a9009600188a111b6046c4248163025a009448783cb0066096c1c1890511160bac0268147051e22da019c0251246145c096811b1746236c00188a11092058c0ed88b6804b236c00188a1023621240b1826904e6241401289231242082c28981fd09961a742cb8033116e23ac1ed8178804b04b446d80031142148428f826904e60fdc0948049004a0f04490820b03fa1a52096c11b1092000c45088db0056058c10a8075124104a628f851d0755046e02d8269071225d408240e784d20e24073810481c70b6447c40b388560fdc059842681af119c1ef832a818304640c440bd82d614d204ec0df02b2059c56f40798c9a01e40ab8228810f000c44b889306ca2272034c27500d101e655b815b15d901a600181a480730d9401c406588b21682025c4570b4101161488104807b09fc17c403986ce28a201bc2ff097210aa019c3d50072046c06c402f809602fc174807880530134014402d8796103a014c02b0b75001e39e881d08121fca001c00302760b24022800380060d04016823100ce06f416588c1021e00b40bc83c3174600a4165800700d2000c1a08129005e125c45d830d05822e4c31180e3090e08bc46483eb081500b601688bb000600a40178007059600b4460849705822e4c3118152805b00a41658007000600bc01988e1005a0f3c18689910bfa182c01b851b0a3a0d2c2478555121d00de165800700060d0409480bf0182218c1308854806700a40038003068204a401785210a3a125c1e28033114e058430480870c4206ac5b980370622213c1d282610766217411988e5091a129447540378596001c0348003068204a401780e28067000c0148497000e0d04094802f061a0b045c986230c1222cc0198183115500ce1f480d7116100a6165800700060d04094802f005200cc4718907005a0c3c42b8913006e22bc1f68161009e230c1308865017e01e4521862912fd00de01980371222019c32188c2806f00cc4618033000600dc457823108da0d040d940378066000c01488e3061e215c1658907000e00b41a08129005e058404e886504c2230a019c02900060d040948131032e00cc187884c8067000c1a08129025d00a600380690596000c1a083010596001c0018341025200bc1c7871d0052065c4838161115e08c40338643037e0cfa014c2cb000e043c46088c302c20f840bc88a2800f0b2c00183410252001c01480331082065c41a403380ca05244618065028205240198857017a244448983c900b600f4001802f0c860654457812d006e07cc1bd82f2817b123c18e88c2806701940a0814911fa148448883fd12260d940dd83c900b6000c1a08129005e1474019830f0ca62e4c3118169091e1234461833d0356190c43288af00a602f20b4c02f08160fb40c888ae8293000c1a081290a42147c08783e1032e05241e041418a42147c08788e311ca0f841fe83c080cb000c1a0812900ca238c097c197117501961f48003092a00bc1e4840b0c462e4c329812f00ca0bc2097c38f07120e3417b4029800e000c1a08129120e065c4604007800600bc00380290282238448588fb025e17fc5ca80f501f6221c43d88d303fe2eda0a0c16911ca239c1c4838d11be0db417688a701f623340af88cd04d209cc43a820d03fe05020b4c00300b60d040bd823102d206f632181b3837e06ca0b4c8c702f60e341c4836d00060c3424b8439068204a40de84c102d223fa0dec19106d60d9443c4191846211fc3fd417b800600bc0bd88a307da231c45f8183837a04ba0bdc02f02f622c407a80fb1112184c46b417b80060c3424b83c50682) (ReplayFast.packedGroup 6 0xae27f84da805311f42a34025873a0112007c175013e02d424d400985520c52002c0470ce100060078009080e0004002828f0a2900160008005000609cc134820b00621e5a002c00f00120014012802b05d60b7c41c8029117500ae46f82e3006620f2012c005000200240078037009a0444012817907be23f40158033805222fa015c003112e059402d883d066a00ac47f80e507d22f040d0402585ca0bac019803900b6009445e4039866a210c01488c4806704440bc83df05d600cc4208029118500ce1f482e505d600dc026800304e609a410583c70a3600cc02d883102ca07f40d086230b5a048408f882902fe20d418f84bb007100ce0148033117900de01b80291171013648082e5009a211447a8033838200a628d851d015e0092007c009000200cc0298029006e003c422804d85d6240201bc8d105d620da014c2371065003e001827304d2082c014826f001e20c40fe804f070608ec41782190e09003e001827304d2082c01482eb112e00ac00780e500c216ac1c18b730bee2212019c033000a013425284bb0962002413a838f04de0e24029818b007e087c0ea803703b2029c197405380020024014800304d209cc10480310e0d00a6001805300522242029c00302ca057c446404d81ea000413782730476000c1348209090622e2019c287000900a60b2815b1149002600080310011003e46881fd12010026007800907120e3401483db007e00ca014c00f000a00a425b80090856142400080e7009a036c1c6838906da000c139826904160e3c28d851d00aa014a026c27304de08f400182690416021c02c806106ca2364459804d123d0186139826f047a2344455804d12050166139826f047a2334453804d11d101563d187a7087e1e6c057832880a70e341c4836d000609cc134820b11fa23544718913113622bc1b281570e1100e601c80530e9610fc3a74053888a11043cf40398f421d4422187b48013003c0028029096e000400182690712146c139838d001220dc418883d0166211c105884503fa013c1fd85bd084e21041ed836d10720d9401c87a6809f211c0018831106e09bc1398833047a01360ab85b88013003c014800500020022019c3710585002625b8009068200cc02682e705ba084c46f404d800609cc134820b071e0e241c6821301b60db4194804f02c60564452808d0099013e28d87230e4e0a2c38e843f122500ce001889705ce0d04001838f07120e3410980db06da224c043832911360c343f440098006146c28e8009015e0032004c4b70426002428d851d02c602bc4674009800609cc134820b0a36147402780af11da23d400488dc8053003c014800500020d8c1c4838d0066014c1ed836d117e231c017883511760d941708792809f0e341c4836d0a362364027828a80a714241b1826f04e6099c088823d022222e4115809a80670014000838d06c60e2401983db06da10ac25a88bf118e22f401788bb106a0d941738792809f234446682e1106d00ce13383bb085100be00188b9111e07f44634029801e0004002826f04e603d4017803b0b3608ec0148031071a0df4001827304d2082445c826f04e608ec44188c9043a1e12018c0030062224444e81ff10d900c64cf81fd040221ca016c3d9005900be1c48ba4805b12a423240298a1204a2007c8c10006226400088d3000a003c41f8163005600a4456804f005a243403f80310b6d00b64568003113200ac46981630706221c10c8075121500a60018899107e00ac4698163005a221c01780290aea00c62d680e5121500be41f806b11de0b9c47d402d8222000c44c883f0056234c0b1810b04d209cc1c18179121a0f0c47d802d05c20b9c47088ef07be0b5c105890b0a2a241c48481fd01ca132c34f83ef08620ec2016c8d30006226413482730416242c28a81fd0f2d003e00188990002234c002806b01ea21ec44381fb001e0096372804c801f22b40ab80588003003c0128005000201ac460400f80020014016800f114600bc13a826f071a18741be8b9f045a16ca017c50b0561003e007851d02b603ec41a88bf05d61ca2016c00500d60002007c00300d6223a000c055006601b40008067000605840b3888c800303ec0368033000a009402a802f000620d441d8833108620c41f684950796056c01686230c4216b45b9863500a620ac0308031012e01ec00081230646003c0378142801f0a0409e81e508de10cc218800e80f7000c418815b07da00b431185ad006201841e580cd00df06ac4ec4031800620c4290838f0712146c414803102420c8c420817f0962035c2324053835e014c066406d804a01b401280550006226445681590066019e28e872880670094033402f805e230445e819d005e2304001888f0796228c0ad83ed0822231c31185ad03a621c2017c51b0a3a12942a8850b01f626bc00185210a3a0ff424681ab00ce00cc0178847106220ac41983eb0796014c0ad8238805f01bc1e5802b02ce01ec310802f16e60cc4454407b81aa10441f588b4805f18843148b7314860cc4017885a80df000c446889d113e058419889a3112900ce001889911de22b4486886307e6014c41f8159017e00ca033c06711de23ec173806d81f620fa033c0fb00b70ab417482eb11d90156033861d071a16640aa837c809b06cc118403787120e3420a4025800a)) (q (ReplayFast.packedGroup 6 0x92018c1750061006e00d80c680470e0401140bd809e108a05dc2cd084900c60a5803104ed02be0a680ae806307bc0a68030816b14741c840b384e2034c0bb40af8a020902056c33d0189029e01a808d81e2023204ac277012a0e041be40a585a62762050c1a707c2068a04ac38d073209da00bc017006a025202dc05b0702085a04ec2eb05be253a03ec07d060a06a2028c28d00a1021e279857f051a03bc03c82d300a1020e0ef80ba80db13dc0364079870a0df2036c4ed0039019600181a8803b007403f406185a6005a01cc0ed007101460828035813e00d2025c57f001e00d401240478b0a01fc22c85568053075c0ba829708fa00a406284fd071500e60748016804705dc13b400b8046002c01c804b102d00e63ef86f300321ea4011800b0072014440b88010de61d8c04c80230016168421c804680a309ec2e285ed0536093c39a404781821cd201cc065102d008e011881a806b028c00b402380161bcc0238549102d007622f844f0039002e40c86f300161f7c40d80190f5209fc15085ed0cc20c944068023136a205a011c4db09ca27c4245829700321ea440a85590aba269c27584f10f8a20044e6837500da0d6c15d82b9026e008c030400b8fbe1ddc3798079103602c400c87a904fe0a842f585ed0b4a1754330800b08f601444db8109064a1f141e684d7102e203412481e501c208142a689cd050a05c40b986450dbe0dd41ac876309ca00041f181ad00722acc01a8a2680f320540f589a70ec625ec40040398072088a03bc18f032609da039c51f019d00e601c807280df09fc14d85ed088205bc03b81f0801711ec0058816806300840184067844e045c101406380420202030c06103a9016e27b84ed0039016627f8028809b156402340398d8e016435c80390d961aac026845b0d3501661cb8b710d7d014e1ce851b06060e441af82d3004a02840528016809f0f6403f404d803219ca022c51b010e009201cc5850a921b4201bc555008d00ce148839d017a0092018c17504ca07b40d280810082005a017c4590a96160200fc7af1022136441140018002007a016c0010801008e00084cc80430004196401d80020f0200bc02300030004088867f021e014c03c801700ce008400e8263005a0004088867f021e014c03c8031022a093c01b804d0d3900861538038803b00b4000867f021e014c019801d004219b41278a6500b22bca00ec031003a155428e800100a619fc019811101662e0401b82970a76011200ec001022219fc087805300f2013c0198017003a1084042802f0d31013e33a80210002043c088867f00a601e401883bb07721094250803313a22e042a9805b052a00dc022c68f07fe01ba019c10f00a6018a017c67f000204440878039009e07f4022402d8002044433f810f00a601e40188115005a098c14682890d121a4c08c8a65006e0134357402d80a604541068001022219fc087805300f200c433780210d62027434483bd005a029c25a8693005e04645c08a6514aa00dc0ae86af00660a4c49683ff0105029e000810f022a1ab4220820b15de29bc58d81fd0d25027633780210002044433f810f00a601e401883bd0772044c0cc81a30952029c231405380a6019e08a810f05120842029c0310cfe043c088800101f602dc02984b50a1e0eec2f7807f04b20004018855300b602cc33a83ff01fe02ea018c67f000200c2002c09d01be298c0b08aaa800302bc35980af00ce001405681d7016a1b04002834f0606019c23f800103860cfa05ac68d13261ada000c39b07760ee400b83bf022a0b1c00081b905fa03fc1618930815f001403389f1096204541dd851d07720efc14b81b9015a075c1de810301fe1b54354843713261ad2056c0ad0d91001600280ad0aaa14740338297015e0782033c06703bd02ce28e8295170102be1468b8080cf019c05986c480cf076405686b30da6067c2f68661136e10e4057810100ce1a8419286bb16e21b02059c57d0d7902be089810f051a06a2056c0210ce100e6088810f0071026e28a84b70a2502360f684e8811313bc0f7823e810f0d5c18c818c8103075c5bf407f852205b2036c27b00d901ee07783a280530a5c014406184da0182034c26900d101de14081b480eb06140c04073821a04fa036c2490869007e239801e80c309d42834055858e0182029c3bb077202b2010c6cf0042014c2c084590009014e2a486c48063044408780eb01f60152010c017004200940548303020203fc1dd83b900ea01cc22b854f069e19ac018806d0c22014c214406d804a005c01080a900ea00c407f807300ee1284088810f00d901de1de83bb07720efc24f85868063005c0108025015203fc0398031003a12942c381c30171014e02980bc80eb0784088810f00ea01b6036867e80eb00c403a829705261a1c1dd83b9084a043c00c868b0d32001408381190a1e299203ac025020203fc00b802101520c0c01883bd0776161429a83211362199a01bc0370d260934348406f8102275a036c13300f101ae126829e806709540194067822a043c5c5406180020bf202dc2970222044c2f440598402286202ac111021e29cc03b8af480a70d4c15a4045808a24b2027ca71157e05644a3404d8a1208f2022c15d14a900e6532893f02b22ada01bc24b049e1a8a019c0ef170d00c628d82911701) (q (ReplayFast.packedGroup 6 0x3dc1238001003e00440078013002a005c4b282e512b5005e17582e716a900564b08b5b05d22d42009c0130fa9003e2ac84af0976003c00b834f003e00540098b17128e0bac5884017863e009a007c01f001e0d3c00a89ef053e17b4330804d00260cdc0cd80bf05d6251a00ac7550dd61f9406887da801f025c1a0801f0fc627bc14f85ed0be219842c6804d001e004e3ab87950fea017c3df40118016085402c823103b22c5c50e8a45157e03642cf4007801625e400385570026001c2ab8003004a0a441ce80fb00fe036c0b5801506021fca007c0bf01920bac1718af8800f000c012829113a203dc000800b000e0634022807b15a6010c29c800e800f152c070800707f202f2003c0e10006009403f816b0a96002c000804101f60964003802b00210056069809d002a030416e8b44802b0ba40d8401183c208c405b80bf0e41000e063800b12f2000c00f87e3007a208a001c58500060044009c4a900fd0046001842b0016000c02780ba80070384001803b0cb9003e00a80a9011e0252001c291073a002c0018357059e063407e80430072024405a80128007002c001836101de03f2001c03301c2003c2a5800309761fdc069809d16660b8c592400380020384020800f073a146c005800301fa03bc1bc8ba308fe0e4419d81ce801f000402081e1000e003c599894b05c22c9a001c0c703b2000c49f805d001d00363aa86eb0f1a1c643ed8119068a0032007c7d50eae1e5406f87208007031c57640018016003c146800300220004279806d0df600dc01681d7010201a408080f2800300440ba800b001e0a34169801703ae006c02380e9006a0284082838503ae05d423f82d100020e2c13584d280370a3412a80ef014e0a4c057808900c5005e0078011002e006c01b86fa803715dc005401780160b4c02580118006003c146800b002211e400b84f300da13e437d8299006e00b400d80ed046a276403280228037002c007801709f2000c03684f30df600dc14684790532016c02b802d070200444bc82c7057e0d4407e80490a160ce403b83e4802f000c008800b001e0a3405282cf05a602e40498309003600740148037002e03dc28985150396126200bc28d002d00a637186eb00621be200ec51b073a0e44168835d0039006e146800b0006003c05282cf058e0044169809300fa15f4056801b01ee0b4424181df01060284213401b8016000c14680a5002f01e40824005903e201c1a3849c8007003c146800b0052018403584f90df600dc0168051000605d40eb801a8007014401480610016003c03584f90df60a3414c8659000603dc07a80e9006a016c167810500920e1c2418073002e04ac08e873f0e221c2c121872e80070144035800b001e13e40308299005e196401486fb006e00b427684f709ca038401f82470a1625e428680fb00020214001812b00ce0014067400392f6139414680b3057e0f94001827703c6019e043806704fe0a6c2f585d50efe1f34103874080cf019c3be40858ee21e343f287b90fba1c6409c80b109b2274a01fc05100d6002c007806100521bec01b802d09da13dc07080fd00020124042814f007e0f92043c0b10efd020e5768a1915ce0abc575406b80520184005800f00a201ac37d8037008e03dc07a80e9006a120c04d812680e71dc43dc871901620ada023c00b00a2011a035c0ef008d018607080290016003c279808700a2011c07a80e912f600d42be872506aa020c37186eb00e61be2028c2d30015006e04080e7034a028c00d80e909d1006e0eb826b003500be1c2802e809b1b8c06686f8808f0df403c802f86be0142014c00b001e0e7403682d30afe0142007c0470052154c017800b0dee0134007836112f2007c12c8b3c8053011c017800b00521c92023c047005e002c26d84fd09f60072017c6f7005e013402b806080cf1ec43e5873f04f601aa030c8250dee00bc026800b01560b1c3f183610ef6096414680b1054617ac2f685d30cc20184167801f01ba2cf457987b10f9612c413d81e500cd018615185f10b1a17b4330809701460d340618979057e007c06e8b2905ba1fd2017c97b008e1f8c017806106c2002c37b8025012e0b1c046877310061fac0588349069902363bd881d01620d1c1a6406180160094051809f011a018206ac0d51326116c3fc40d588b61d7a02fc28300be0a72068c44501322632066c3250de101ce14186f50dde038c373403188b61bc2010c2830a461f8401b87dd0eaa0c940b7844101aa197c06885cb019a1ee2007c28d001e11fc0eb8175052601cc072814d006200840d240e7851a00d45bf40e583ae10b2071c43f04920af203bc00300ed006e138801a81c30b1c005405380a6002a06fc24f08b9036e29884af0a69036655f894702c22c5a06bc54d04ae1b6a066c0cd08da279a03ac28100e9017e0f282810bda017c2e9836e80bf17ac2f682270cc2017a06ac28303f101d60b7844101aa07d403a844c81ab10f40fb8151030d034e069809d81aa027406040d585b20b94173895281a707144ab40cf8e16079438840c7818e1eba004c34300110106148839d07a20102066c29507e9031e23b873c80d7097c2f5806a81832d045a782e112b102fe4a28afb05c22c3202cc56900b21562018c0030061005e0bb801680b713e402d4041826a0104012403b8076) (ReplayFast.packedGroup 4 0x80190de6000437b86fb000e1be437580d7000a000c37b80010df6035c00280070df21bac4bd81eb0db9001e000839d02fa245437b8131036d001600080190de9000e4d386ee8003002c002800700021bac02a86f900621b8a000c00b12f2002400387e50f1a0004001800b0fce15f42bb877101620082004c00b12f2000400389ef0006002c006857d0aee0a842f6866100120a842f68661001e00440f587ac80230c943ba880f00ea01ba007c2a10bd617243be80b102de279c102846d018a1f2a006c0070002003a003c053000b002c4bc8007005203840038001000a1d543c687dd0faa1f943ed84d9013211141cf80cb03d1001607080070016000c00080050afa0034183874d01aa1da2007c9ef054200362f686610f66094c413400593de0d542338071006e15dc0ee82a116062c3c2f8856d000a2c5417287570fea264c3f54005880e26dc00240098e9a1da4192875e800f000c2ce80e1000201041aa8007001a1f52003c0010006038413e82a10bda1814045807f08722084404881300121fda001c825000e000c005856904b1001e00180fb048e000400580070ab2154c0708979003e003c25a84a1096e0314009894716220b9c583400f81c2001c2a9800301f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19911 : (runProg 6 (evenMask 217) (s19911,get4 s19911 0) p19911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h31 h47 h60 h64 h74 h76 h78 h80 h84 h99 h103 h108 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u47 (R u45 Z2297 45) 47)
  have u37 := (R u47 (R u45 Z2303 45) 47)
  have u61 := (R u47 (R u45 Z2304 45) 47)
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u48 := (R u47 (R u45 (R u15 Z2386 15) 45) 47)
  have u43 := (R u47 (R u45 (R u15 Z2395 15) 45) 47)
  have u63 := (R u47 (R u45 (R u15 Z2398 15) 45) 47)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s19911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5802 u43 43) u48 48) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1327,(R (R Z7203 u24 24) u74 74),Z1327,Z1327⟩,(R u113 (R u99 Z2615 99) 113),Z3639⟩,⟨⟨(R u76 Z176 76),(R (R Z6232 u64 64) u74 74),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u29 Z1505 29),Z7523,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u103 Z2827 103),(R Z4297 u84 84)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z6644 u108 108) u122 122),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R Z1870 u108 108),(R Z7661 u24 24),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3045,(R (R (R Z5322 u48 48) u84 84) u112 112)⟩,⟨⟨Z1101,(R Z6958 u64 64),Z1101,Z1101⟩,(R (R (R (R Z2267 u12 12) u43 43) u48 48) u60 60),Z3382,Z5588⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5865 u48 48) u63 63) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1380,(R (R Z7247 u64 64) u74 74),Z1380,Z1380⟩,Z2671,Z3793⟩,⟨⟨(R u78 Z282 78),(R Z6400 u64 64),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R Z7548 u108 108),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,Z2871,(R Z4466 u63 63)⟩,⟨⟨Z906,(R (R Z6708 u64 64) u122 122),Z906,Z906⟩,⟨Z1966,(R (R (R Z7686 u24 24) u64 64) u122 122),Z1966,Z1966⟩,(R u109 (R u93 Z3151 93) 109),(R (R (R Z5377 u48 48) u84 84) u112 112)⟩,⟨⟨Z1140,Z7054,Z1140,Z1140⟩,(R u49 Z2491 49),Z3428,Z5623⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6012,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1410,Z7324,Z1410,Z1410⟩,Z2749,Z3829⟩,⟨⟨Z366,(R Z6472 u24 24),Z366,Z366⟩,⟨(R Z1761 u97 97),(R Z7576 u24 24),(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2889,(R (R Z4690 u43 43) u63 63)⟩,⟨⟨Z957,(R Z6821 u24 24),Z957,Z957⟩,⟨Z2030,Z7742,Z2030,Z2030⟩,Z3259,(R (R (R (R Z5411 u48 48) u63 63) u84 84) u112 112)⟩,⟨⟨Z1181,(R Z7094 u64 64),Z1181,Z1181⟩,(R u113 (R Z2521 u97 97) 113),Z3512,(R Z5671 u63 63)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z6144 u108 108),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z7499,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,Z2779,Z3874⟩,⟨⟨(R u15 Z524 15),Z6548,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1833,Z7625,Z1833,Z1833⟩,(R Z2970 u60 60),(R (R Z4832 u43 43) u72 72)⟩,⟨⟨Z999,(R (R Z6866 u108 108) u122 122),Z999,Z999⟩,⟨(R u109 Z2128 109),(R (R (R Z7831 u64 64) u108 108) u122 122),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3320,Z5490⟩,⟨⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R Z7113 u24 24),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,(R u113 Z2555 113),Z3589,(R (R (R Z5743 u48 48) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5810 u48 48) u63 63) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1354 u74 74),(R (R Z7208 u74 74) u108 108),(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2647,Z3689⟩,⟨⟨(R u1 Z195 1),Z6280,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z7528 u122 122),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,(R u103 Z2832 103),(R Z4326 u96 96)⟩,⟨⟨(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),Z6660,(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7665 u24 24),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3083,(R Z5345 u84 84)⟩,⟨⟨(R Z1118 u24 24),(R (R Z6981 u24 24) u64 64),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u109 Z2316 109),Z3392,Z5594⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5956,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1391,(R (R (R Z7291 u64 64) u74 74) u122 122),Z1391,Z1391⟩,(R Z2678 u84 84),Z3799⟩,⟨⟨(R Z296 u72 72),Z6420,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1723,Z7555,Z1723,Z1723⟩,Z2877,(R (R (R Z4534 u48 48) u96 96) u112 112)⟩,⟨⟨Z927,(R Z6778 u64 64),Z927,Z927⟩,⟨Z1971,(R Z7694 u122 122),Z1971,Z1971⟩,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z5381 u63 63) u84 84)⟩,⟨⟨Z1146,Z7060,Z1146,Z1146⟩,(R u49 Z2496 49),Z3465,(R (R (R Z5638 u43 43) u48 48) u112 112)⟩⟩,⟨⟨⟨Z88,(R Z6028 u64 64),Z88,Z88⟩,⟨Z1414,(R Z7352 u64 64),Z1414,Z1414⟩,Z2757,Z3848⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z6488 u24 24),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u103 (R u99 Z1797 99) 103),(R Z7587 u64 64),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,Z2893,(R (R Z4702 u48 48) u112 112)⟩,⟨⟨Z962,(R (R Z6828 u24 24) u64 64),Z962,Z962⟩,⟨Z2049,Z7761,Z2049,Z2049⟩,Z3291,Z5433⟩,⟨⟨Z1191,Z7099,Z1191,Z1191⟩,(R u49 Z2525 49),Z3536,(R (R (R Z5699 u48 48) u60 60) u112 112)⟩⟩,⟨⟨⟨Z141,Z6164,Z141,Z141⟩,⟨(R u93 Z1488 93),(R Z7504 u24 24),(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2785,Z3879⟩,⟨⟨(R u76 Z542 76),Z6564,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1837,(R Z7635 u24 24),Z1837,Z1837⟩,(R (R Z3023 u43 43) u60 60),(R (R (R Z4853 u43 43) u72 72) u96 96)⟩,⟨⟨Z1009,Z6876,Z1009,Z1009⟩,⟨Z2152,(R (R Z7847 u64 64) u122 122),Z2152,Z2152⟩,Z3326,(R (R Z5501 u48 48) u112 112)⟩,⟨⟨(R u93 Z1286 93),(R Z7127 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u49 Z2576 49),Z3613,Z5754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5844 u48 48) u60 60) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1358 u74 74) u122 122),(R Z7213 u74 74),(R (R Z1358 u74 74) u122 122),(R (R Z1358 u74 74) u122 122)⟩,(R Z2652 u60 60),Z3732⟩,⟨⟨(R u65 Z227 65),Z6360,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z7540,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,Z2841,Z4422⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6676,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1940,(R (R (R Z7670 u24 24) u108 108) u122 122),Z1940,Z1940⟩,(R (R Z3099 u108 108) u122 122),(R (R (R Z5358 u48 48) u84 84) u112 112)⟩,⟨⟨Z1124,(R Z7037 u74 74),Z1124,Z1124⟩,(R (R u109 (R Z2328 u77 77) 109) u111 111),Z3412,Z5608⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5976,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1400,Z7310,Z1400,Z1400⟩,(R u49 Z2682 49),Z3814⟩,⟨⟨(R u15 Z308 15),Z6436,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1736,Z7562,Z1736,Z1736⟩,Z2881,(R Z4546 u96 96)⟩,⟨⟨(R Z932 u84 84),Z6798,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1976,(R Z7711 u64 64),Z1976,Z1976⟩,(R Z3207 u122 122),(R Z5399 u84 84)⟩,⟨⟨(R (R Z1169 u24 24) u31 31),Z7066,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,(R u49 Z2505 49),Z3495,(R (R Z5645 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6072,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z7382 u64 64) u108 108),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,Z2770,Z3854⟩,⟨⟨(R u65 Z447 65),(R Z6508 u108 108),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z7606,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,(R u113 Z2939 113),(R (R (R Z4707 u48 48) u63 63) u112 112)⟩,⟨⟨(R Z985 u84 84),(R Z6841 u108 108),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z2062 103),(R (R Z7800 u108 108) u122 122),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R Z3312 u96 96),Z5441⟩,⟨⟨Z1198,Z7103,Z1198,Z1198⟩,(R u49 Z2529 49),Z3542,(R Z5710 u96 96)⟩⟩,⟨⟨⟨Z153,(R (R Z6188 u24 24) u74 74),Z153,Z153⟩,⟨(R u93 Z1493 93),(R (R Z7509 u24 24) u122 122),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2810 u39 39),(R (R (R Z4030 u48 48) u72 72) u112 112)⟩,⟨⟨Z554,Z6612,Z554,Z554⟩,⟨(R u99 Z1848 99),(R Z7639 u24 24),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z3030,(R (R (R Z4884 u48 48) u72 72) u112 112)⟩,⟨⟨(R u29 Z1056 29),(R Z6889 u24 24),(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R (R (R Z2185 u74 74) u108 108) u122 122),Z3339,(R (R (R Z5537 u48 48) u96 96) u112 112)⟩,⟨⟨Z1304,Z7148,Z1304,Z1304⟩,(R u49 Z2588 49),Z3617,(R (R Z5779 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5855 u43 43) u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1368,(R (R Z7227 u24 24) u74 74),Z1368,Z1368⟩,Z2662,Z3767⟩,⟨⟨Z263,Z6380,Z263,Z263⟩,⟨(R (R Z1604 u79 79) u96 96),Z7544,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R (R Z2862 u24 24) u64 64),(R (R Z4450 u48 48) u112 112)⟩,⟨⟨Z894,(R Z6692 u122 122),Z894,Z894⟩,⟨Z1957,(R (R Z7677 u24 24) u64 64),Z1957,Z1957⟩,(R (R Z3104 u108 108) u122 122),(R (R (R (R Z5368 u48 48) u84 84) u96 96) u112 112)⟩,⟨⟨Z1135,(R Z7045 u74 74),Z1135,Z1135⟩,(R u109 Z2363 109),Z3420,Z5615⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5992,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1406,Z7316,Z1406,Z1406⟩,Z2734,Z3821⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z6452 u24 24),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1755,(R Z7568 u24 24),Z1755,Z1755⟩,Z2885,(R (R Z4655 u48 48) u112 112)⟩,⟨⟨Z941,Z6807,Z941,Z941⟩,⟨(R u103 Z2013 103),(R Z7726 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z3244,(R (R (R Z5405 u43 43) u60 60) u84 84)⟩,⟨⟨Z1175,Z7087,Z1175,Z1175⟩,(R u113 Z2510 113),Z3501,(R (R (R Z5658 u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6092 u122 122),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1461 u84 84) u96 96),Z7491,(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,Z2775,Z3861⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R Z6524 u122 122),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨Z1829,Z7610,Z1829,Z1829⟩,Z2965,(R (R Z4792 u72 72) u84 84)⟩,⟨⟨Z992,Z6857,Z992,Z992⟩,⟨(R u109 Z2115 109),(R (R Z7816 u64 64) u122 122),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R Z3316 u96 96) u112 112),Z5474⟩,⟨⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R Z7108 u24 24),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,(R u113 Z2549 113),Z3577,(R (R Z5716 u63 63) u96 96)⟩⟩,⟨⟨⟨Z164,(R (R Z6208 u74 74) u108 108),Z164,Z164⟩,⟨Z1500,(R Z7515 u108 108),Z1500,Z1500⟩,Z2820,(R Z4266 u84 84)⟩,⟨⟨(R u76 Z599 76),(R Z6628 u64 64),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1856,(R (R Z7645 u24 24) u108 108),Z1856,Z1856⟩,Z3035,(R (R (R Z4896 u48 48) u72 72) u112 112)⟩,⟨⟨(R u93 Z1077 93),Z6949,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u99 Z2230 99),Z3357,(R (R Z5577 u48 48) u112 112)⟩,⟨⟨Z1316,Z7165,Z1316,Z1316⟩,(R u113 (R u99 Z2604 99) 113),Z3632,(R (R Z5797 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5807 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1329,(R Z7204 u74 74),Z1329,Z1329⟩,(R u113 Z2616 113),Z3641⟩,⟨⟨(R u76 Z182 76),(R Z6248 u24 24),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u29 Z1507 29),(R Z7524 u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2828,(R Z4299 u84 84)⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z6648 u108 108),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7662 u24 24),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z3047,(R (R (R Z5335 u48 48) u84 84) u112 112)⟩,⟨⟨Z1102,(R Z6971 u24 24),Z1102,Z1102⟩,(R (R (R Z2268 u12 12) u48 48) u60 60),Z3384,Z5591⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R (R Z5866 u48 48) u60 60) u112 112),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1382 u31 31),(R (R (R Z7277 u64 64) u74 74) u108 108),(R Z1382 u31 31),(R Z1382 u31 31)⟩,Z2675,Z3794⟩,⟨⟨(R u78 Z290 78),(R Z6404 u24 24),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R Z7550 u108 108),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,Z2873,(R Z4470 u96 96)⟩,⟨⟨Z907,(R Z6712 u64 64),Z907,Z907⟩,⟨Z1967,Z7689,Z1967,Z1967⟩,Z3158,(R Z5378 u84 84)⟩,⟨⟨Z1142,Z7055,Z1142,Z1142⟩,(R u49 Z2492 49),Z3430,Z5634⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6016,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1411,(R Z7335 u24 24),Z1411,Z1411⟩,Z2750,Z3830⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z6476 u24 24),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1762 u97 97),(R (R Z7577 u24 24) u64 64),(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2890,(R (R Z4694 u48 48) u112 112)⟩,⟨⟨Z958,(R (R Z6822 u24 24) u108 108),Z958,Z958⟩,⟨Z2042,(R Z7747 u64 64),Z2042,Z2042⟩,(R Z3260 u111 111),(R Z5413 u84 84)⟩,⟨⟨Z1182,(R Z7095 u24 24),Z1182,Z1182⟩,Z2522,Z3527,(R (R Z5675 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6148,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1484 93),(R Z7500 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2781,Z3875⟩,⟨⟨(R u15 Z529 15),Z6552,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1834,(R Z7626 u64 64),Z1834,Z1834⟩,(R Z2972 u60 60),(R (R (R Z4833 u48 48) u72 72) u112 112)⟩,⟨⟨Z1003,(R (R Z6868 u64 64) u108 108),Z1003,Z1003⟩,⟨Z2136,Z7835,Z2136,Z2136⟩,Z3323,(R (R (R Z5494 u43 43) u48 48) u112 112)⟩,⟨⟨Z1254,(R Z7114 u24 24),Z1254,Z1254⟩,(R u113 Z2558 113),Z3591,(R (R (R (R Z5744 u48 48) u60 60) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5811 u60 60),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1355 u122 122),(R Z7209 u74 74),(R Z1355 u122 122),(R Z1355 u122 122)⟩,(R Z2649 u60 60),Z3691⟩,⟨⟨(R (R Z218 u13 13) u37 37),(R Z6292 u64 64),(R (R Z218 u13 13) u37 37),(R (R Z218 u13 13) u37 37)⟩,⟨(R u93 Z1533 93),Z7529,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u103 Z2833 103),(R (R Z4350 u48 48) u112 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6664 u122 122),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1924,(R (R Z7666 u24 24) u64 64),Z1924,Z1924⟩,Z3085,(R (R (R Z5347 u48 48) u84 84) u112 112)⟩,⟨⟨(R Z1119 u24 24),(R Z6991 u64 64),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u109 Z2322 109),Z3393,(R Z5598 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5960,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1393,Z7307,Z1393,Z1393⟩,(R Z2679 u84 84),Z3800⟩,⟨⟨Z300,(R Z6424 u108 108),Z300,Z300⟩,⟨Z1733,(R Z7556 u64 64),Z1733,Z1733⟩,Z2878,(R (R (R Z4535 u48 48) u96 96) u112 112)⟩,⟨⟨Z928,Z6793,Z928,Z928⟩,⟨Z1972,(R Z7696 u64 64),Z1972,Z1972⟩,(R (R Z3183 u46 46) u61 61),(R Z5383 u84 84)⟩,⟨⟨Z1148,(R Z7061 u108 108),Z1148,Z1148⟩,(R u49 Z2499 49),Z3488,(R Z5639 u43 43)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6036 u74 74),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1415,(R Z7361 u64 64),Z1415,Z1415⟩,Z2763,Z3849⟩,⟨⟨Z406,(R (R Z6492 u24 24) u64 64),Z406,Z406⟩,⟨(R u103 (R u99 Z1798 99) 103),Z7589,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,(R u49 Z2895 49),(R (R Z4703 u48 48) u112 112)⟩,⟨⟨Z979,Z6833,Z979,Z979⟩,⟨(R Z2053 u39 39),(R Z7762 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z3292,Z5434⟩,⟨⟨Z1195,(R Z7100 u108 108),Z1195,Z1195⟩,(R u49 Z2526 49),Z3538,(R (R Z5700 u48 48) u112 112)⟩⟩,⟨⟨⟨Z147,(R Z6168 u64 64),Z147,Z147⟩,⟨(R u93 Z1489 93),(R (R Z7505 u24 24) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2786,Z3881⟩,⟨⟨(R u76 Z546 76),(R Z6568 u64 64),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1838,(R (R Z7636 u24 24) u108 108),Z1838,Z1838⟩,Z3026,(R (R (R (R Z4854 u48 48) u72 72) u96 96) u112 112)⟩,⟨⟨(R Z1010 u24 24),(R Z6877 u64 64),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z2156,(R Z7848 u64 64),Z2156,Z2156⟩,Z3328,(R (R (R Z5502 u48 48) u63 63) u112 112)⟩,⟨⟨(R u93 Z1287 93),Z7129,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u49 Z2577 49),Z3614,(R (R Z5756 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5846 u48 48) u63 63) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1359 u74 74) u122 122),(R (R Z7214 u64 64) u74 74),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,(R Z2653 u60 60),Z3756⟩,⟨⟨(R u65 Z232 65),Z6364,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1590 93),Z7541,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2843,(R Z4426 u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6680 u122 122),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1943,(R (R (R Z7672 u24 24) u64 64) u108 108),Z1943,Z1943⟩,(R (R Z3101 u108 108) u122 122),(R Z5359 u84 84)⟩,⟨⟨Z1132,(R Z7039 u74 74),Z1132,Z1132⟩,(R u109 Z2360 109),Z3413,Z5610⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5980,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1401,Z7312,Z1401,Z1401⟩,(R u49 Z2694 49),Z3816⟩,⟨⟨(R Z323 u39 39),(R Z6440 u122 122),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1737,(R Z7563 u64 64),Z1737,Z1737⟩,Z2882,(R (R Z4550 u63 63) u96 96)⟩,⟨⟨(R Z933 u84 84),Z6800,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u103 (R u99 Z2004 99) 103),(R Z7712 u108 108),(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,Z3208,(R Z5401 u84 84)⟩,⟨⟨(R (R Z1170 u24 24) u31 31),Z7082,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,(R u113 Z2506 113),Z3496,(R (R (R Z5646 u48 48) u63 63) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6076 u108 108),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u76 Z1442 76),Z7390,(R u76 Z1442 76),(R u76 Z1442 76)⟩,Z2772,Z3855⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z6512,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z7607,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,(R Z2942 u122 122),(R Z4730 u63 63)⟩,⟨⟨(R Z986 u84 84),Z6842,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2068,(R (R Z7802 u64 64) u108 108),Z2068,Z2068⟩,(R (R Z3313 u96 96) u112 112),(R (R Z5449 u48 48) u112 112)⟩,⟨⟨Z1199,(R Z7104 u122 122),Z1199,Z1199⟩,(R u49 Z2530 49),Z3564,(R (R Z5711 u43 43) u96 96)⟩⟩,⟨⟨⟨Z160,(R Z6192 u74 74),Z160,Z160⟩,⟨(R u93 Z1495 93),(R (R Z7511 u24 24) u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u103 Z2816 103),(R (R (R Z4031 u48 48) u72 72) u112 112)⟩,⟨⟨(R Z564 u79 79),Z6616,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u99 Z1850 99),(R (R Z7640 u24 24) u122 122),(R u99 Z1850 99),(R u99 Z1850 99)⟩,Z3031,(R (R (R (R Z4889 u43 43) u48 48) u72 72) u112 112)⟩,⟨⟨(R u29 Z1057 29),(R Z6903 u74 74),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R (R Z2187 u74 74) u122 122),Z3351,(R (R Z5554 u48 48) u112 112)⟩,⟨⟨Z1307,(R Z7154 u108 108),Z1307,Z1307⟩,(R u49 Z2590 49),Z3618,(R (R (R Z5780 u48 48) u60 60) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5856 u43 43) u48 48) u63 63) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1369,(R (R Z7230 u24 24) u74 74),Z1369,Z1369⟩,Z2665,Z3769⟩,⟨⟨(R Z268 u14 14),Z6384,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),(R Z7545 u64 64),(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,(R (R Z2864 u24 24) u64 64),(R (R Z4451 u48 48) u112 112)⟩,⟨⟨Z897,Z6696,Z897,Z897⟩,⟨Z1961,(R (R Z7679 u24 24) u122 122),Z1961,Z1961⟩,(R u109 (R u93 Z3141 93) 109),(R (R Z5369 u84 84) u96 96)⟩,⟨⟨Z1137,(R Z7049 u74 74),Z1137,Z1137⟩,(R u109 (R u78 Z2364 78) 109),Z3422,Z5618⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6000,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1407,Z7318,Z1407,Z1407⟩,Z2736,Z3823⟩,⟨⟨Z354,(R Z6456 u24 24),Z354,Z354⟩,⟨Z1756,(R Z7570 u24 24),Z1756,Z1756⟩,Z2886,(R Z4670 u63 63)⟩,⟨⟨Z945,Z6812,Z945,Z945⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z7729 u64 64),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,Z3246,(R (R (R Z5408 u48 48) u84 84) u112 112)⟩,⟨⟨Z1177,(R Z7088 u108 108),Z1177,Z1177⟩,(R u113 Z2514 113),Z3503,Z5665⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z6120,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u29 Z1469 29),Z7493,(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2776,Z3866⟩,⟨⟨(R Z483 u12 12),(R Z6532 u64 64),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1830,(R Z7611 u64 64),Z1830,Z1830⟩,(R Z2967 u60 60),(R (R (R Z4793 u43 43) u72 72) u84 84)⟩,⟨⟨Z993,(R Z6860 u122 122),Z993,Z993⟩,⟨(R u109 Z2116 109),(R (R Z7820 u108 108) u122 122),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3317,(R (R Z5476 u48 48) u112 112)⟩,⟨⟨(R (R Z1250 u72 72) u84 84),(R Z7110 u24 24),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,(R u113 Z2551 113),Z3581,(R (R (R Z5720 u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z6212 u74 74),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 Z1501 29),Z7516,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u103 Z2821 103),(R (R Z4270 u84 84) u96 96)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z6632 u108 108),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1857,(R Z7646 u24 24),Z1857,Z1857⟩,Z3037,(R (R (R (R Z4897 u48 48) u63 63) u72 72) u112 112)⟩,⟨⟨(R u93 Z1083 93),Z6951,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u99 Z2235 99),Z3359,(R (R (R Z5578 u48 48) u60 60) u112 112)⟩,⟨⟨Z1321,Z7168,Z1321,Z1321⟩,(R u113 Z2605 113),Z3633,Z5798⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5808 u48 48) u60 60) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1335,(R Z7205 u74 74),Z1335,Z1335⟩,(R u113 (R u99 Z2617 99) 113),Z3672⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z6268 u108 108),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u29 Z1509 29),Z7525,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u103 Z2829 103),(R (R Z4303 u60 60) u84 84)⟩,⟨⟨(R u78 (R (R Z722 u74 74) u77 77) 78),(R (R Z6652 u64 64) u108 108),(R u78 (R (R Z722 u74 74) u77 77) 78),(R u78 (R (R Z722 u74 74) u77 77) 78)⟩,⟨(R u109 Z1905 109),(R Z7663 u24 24),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3049,(R Z5340 u84 84)⟩,⟨⟨Z1114,(R Z6974 u24 24),Z1114,Z1114⟩,(R u109 Z2314 109),Z3385,(R Z5592 u43 43)⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z5867 u48 48) u60 60) u63 63) u112 112),Z35,Z35⟩,⟨Z1388,(R Z7285 u74 74),Z1388,Z1388⟩,(R Z2676 u84 84),Z3795⟩,⟨⟨(R u78 Z291 78),Z6408,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7551 u64 64) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2875,(R (R Z4494 u48 48) u112 112)⟩,⟨⟨Z908,(R Z6719 u24 24),Z908,Z908⟩,⟨Z1968,(R Z7690 u108 108),Z1968,Z1968⟩,(R (R Z3180 u61 61) u64 64),(R (R Z5379 u60 60) u84 84)⟩,⟨⟨Z1143,(R Z7056 u24 24),Z1143,Z1143⟩,(R u49 Z2493 49),Z3460,(R Z5635 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6020 u122 122),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1412,(R (R Z7340 u24 24) u122 122),Z1412,Z1412⟩,Z2754,Z3843⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z6480 u24 24),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1763 u97 97),Z7580,(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2891,(R (R (R Z4698 u48 48) u60 60) u112 112)⟩,⟨⟨Z959,(R Z6823 u24 24),Z959,Z959⟩,⟨Z2043,(R Z7748 u108 108),Z2043,Z2043⟩,(R Z3261 u111 111),(R (R Z5415 u60 60) u84 84)⟩,⟨⟨Z1184,Z7096,Z1184,Z1184⟩,(R u49 Z2523 49),Z3528,(R (R (R Z5693 u43 43) u48 48) u112 112)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z6152,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u93 Z1485 93),(R Z7501 u24 24),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2782,Z3877⟩,⟨⟨(R (R Z536 u12 12) u43 43),Z6556,(R (R Z536 u12 12) u43 43),(R (R Z536 u12 12) u43 43)⟩,⟨Z1835,(R (R Z7631 u64 64) u122 122),Z1835,Z1835⟩,Z2999,(R Z4839 u72 72)⟩,⟨⟨Z1004,(R Z6871 u122 122),Z1004,Z1004⟩,⟨Z2150,Z7844,Z2150,Z2150⟩,Z3324,(R (R Z5499 u48 48) u112 112)⟩,⟨⟨(R u29 Z1255 29),(R (R Z7117 u24 24) u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2574 u122 122),Z3594,(R (R (R Z5745 u48 48) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5838 u43 43) u48 48) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1356 u74 74) u122 122),(R Z7210 u74 74),(R (R Z1356 u74 74) u122 122),(R (R Z1356 u74 74) u122 122)⟩,(R Z2650 u60 60),Z3725⟩,⟨⟨(R u65 Z221 65),Z6352,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z7530 u64 64),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,Z2835,(R Z4366 u63 63)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6668,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1936,(R (R Z7667 u24 24) u108 108),Z1936,Z1936⟩,Z3087,(R Z5348 u84 84)⟩,⟨⟨(R Z1121 u24 24),(R Z7028 u122 122),(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u109 Z2323 109),Z3395,(R (R (R Z5603 u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5964 u74 74),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1394,(R Z7308 u24 24),Z1394,Z1394⟩,(R Z2680 u84 84),Z3811⟩,⟨⟨(R u15 Z302 15),Z6428,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1734,Z7559,Z1734,Z1734⟩,Z2879,(R Z4538 u96 96)⟩,⟨⟨(R Z930 u84 84),(R Z6794 u24 24),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1973,(R Z7705 u108 108),Z1973,Z1973⟩,(R Z3205 u122 122),(R (R (R Z5385 u48 48) u84 84) u112 112)⟩,⟨⟨Z1161,Z7062,Z1161,Z1161⟩,(R u49 Z2501 49),Z3489,(R (R Z5643 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6056 u24 24),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1418,(R Z7370 u108 108),Z1418,Z1418⟩,Z2764,Z3850⟩,⟨⟨(R u1 Z408 1),Z6496,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u99 Z1799 99),(R Z7596 u64 64),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u113 Z2933 113),(R (R (R Z4705 u48 48) u63 63) u112 112)⟩,⟨⟨Z980,(R Z6838 u64 64),Z980,Z980⟩,⟨(R u103 Z2057 103),(R (R Z7767 u64 64) u122 122),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3295,(R (R Z5438 u48 48) u112 112)⟩,⟨⟨Z1196,Z7101,Z1196,Z1196⟩,(R u49 Z2527 49),Z3539,(R (R (R Z5701 u48 48) u63 63) u112 112)⟩⟩,⟨⟨⟨Z148,(R Z6180 u74 74),Z148,Z148⟩,⟨(R u93 Z1490 93),(R Z7506 u24 24),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2787,(R Z3998 u72 72)⟩,⟨⟨(R u76 Z547 76),(R Z6604 u108 108),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u99 Z1845 99),(R Z7637 u24 24),(R u99 Z1845 99),(R u99 Z1845 99)⟩,Z3028,(R (R Z4865 u60 60) u72 72)⟩,⟨⟨Z1042,(R Z6880 u64 64),Z1042,Z1042⟩,(R (R Z2183 u108 108) u122 122),Z3335,(R (R Z5516 u48 48) u112 112)⟩,⟨⟨(R u93 Z1292 93),(R Z7145 u108 108),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2579 49),Z3615,(R (R Z5776 u43 43) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5853 u43 43) u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1360,(R (R Z7215 u24 24) u74 74),Z1360,Z1360⟩,(R Z2654 u60 60),Z3763⟩,⟨⟨(R Z244 u77 77),Z6372,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1592 93),Z7542,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2846,Z4430⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6684,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1945 u37 37) u46 46),(R Z7673 u24 24),(R (R Z1945 u37 37) u46 46),(R (R Z1945 u37 37) u46 46)⟩,(R (R Z3102 u108 108) u122 122),(R (R Z5360 u60 60) u84 84)⟩,⟨⟨Z1133,(R Z7040 u74 74),Z1133,Z1133⟩,(R u109 Z2361 109),Z3417,(R (R Z5612 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5984 u24 24),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1403,(R Z7313 u108 108),Z1403,Z1403⟩,(R u113 Z2708 113),Z3818⟩,⟨⟨(R u103 Z342 103),Z6444,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1749,(R (R Z7565 u64 64) u122 122),Z1749,Z1749⟩,Z2883,(R (R Z4602 u48 48) u112 112)⟩,⟨⟨Z934,(R Z6805 u64 64),Z934,Z934⟩,⟨(R u103 (R u99 Z2009 99) 103),(R (R Z7717 u64 64) u108 108),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,(R Z3209 u122 122),(R (R (R (R Z5403 u43 43) u48 48) u84 84) u112 112)⟩,⟨⟨(R (R Z1172 u24 24) u31 31),Z7084,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,(R u113 Z2507 113),Z3498,Z5648⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6080,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u76 Z1449 76),(R Z7489 u24 24),(R u76 Z1449 76),(R u76 Z1449 76)⟩,Z2773,Z3856⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z6516,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z7608,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,Z2952,(R (R Z4789 u72 72) u84 84)⟩,⟨⟨Z988,(R Z6847 u64 64),Z988,Z988⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z7805 u122 122),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,(R (R Z3314 u96 96) u112 112),(R (R (R Z5459 u48 48) u96 96) u112 112)⟩,⟨⟨Z1200,Z7105,Z1200,Z1200⟩,(R u49 Z2531 49),Z3572,(R (R (R Z5712 u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z6196 u74 74),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1497 93),Z7512,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2817,(R (R Z4038 u60 60) u72 72)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z6620 u122 122),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u99 Z1851 99),(R (R Z7642 u24 24) u64 64),(R u99 Z1851 99),(R u99 Z1851 99)⟩,Z3032,(R (R (R Z4894 u48 48) u72 72) u112 112)⟩,⟨⟨(R u93 Z1070 93),Z6946,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R (R Z2188 u74 74) u108 108) u122 122),Z3352,(R (R Z5567 u48 48) u112 112)⟩,⟨⟨Z1309,(R Z7156 u108 108),Z1309,Z1309⟩,(R u113 Z2602 113),Z3619,(R (R Z5781 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5863 u48 48) u60 60) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1370,(R (R (R Z7235 u24 24) u74 74) u122 122),Z1370,Z1370⟩,Z2666,Z3773⟩,⟨⟨Z270,(R Z6392 u122 122),Z270,Z270⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),(R Z7546 u108 108),(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,(R (R Z2866 u24 24) u64 64),(R Z4458 u60 60)⟩,⟨⟨Z904,(R Z6700 u64 64),Z904,Z904⟩,⟨Z1962,(R Z7680 u24 24),Z1962,Z1962⟩,(R u109 (R u93 Z3147 93) 109),(R Z5373 u84 84)⟩,⟨⟨Z1138,(R (R Z7050 u74 74) u122 122),Z1138,Z1138⟩,(R u109 (R u78 Z2365 78) 109),Z3425,(R (R Z5620 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6004 u108 108),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1408,(R Z7319 u64 64),Z1408,Z1408⟩,Z2742,Z3824⟩,⟨⟨Z357,(R Z6464 u24 24),Z357,Z357⟩,⟨(R Z1759 u97 97),(R Z7572 u24 24),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2887,(R (R (R Z4674 u43 43) u48 48) u112 112)⟩,⟨⟨Z953,(R Z6817 u64 64),Z953,Z953⟩,⟨(R u103 (R u99 Z2022 99) 103),(R (R Z7731 u64 64) u122 122),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,Z3255,(R (R (R (R Z5409 u48 48) u60 60) u84 84) u112 112)⟩,⟨⟨Z1179,Z7089,Z1179,Z1179⟩,(R u113 Z2517 113),Z3505,(R Z5666 u43 43)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6132,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1470 29),(R Z7494 u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2777,Z3868⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z6540,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1831,(R (R Z7617 u64 64) u108 108),Z1831,Z1831⟩,(R Z2968 u60 60),(R (R (R Z4808 u48 48) u72 72) u112 112)⟩,⟨⟨Z997,(R Z6862 u64 64),Z997,Z997⟩,⟨(R u109 Z2121 109),(R Z7825 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3318,(R Z5478 u60 60)⟩,⟨⟨(R (R Z1251 u72 72) u96 96),(R (R Z7111 u24 24) u108 108),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,(R u113 Z2552 113),Z3582,(R (R (R Z5733 u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z6216 u74 74),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u29 Z1502 29),Z7520,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2822,(R Z4274 u84 84)⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R Z6636 u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1860,(R (R Z7651 u24 24) u64 64),Z1860,Z1860⟩,Z3042,(R Z5317 u84 84)⟩,⟨⟨Z1091,(R Z6952 u108 108),Z1091,Z1091⟩,(R (R Z2238 u108 108) u111 111),Z3363,(R (R Z5579 u48 48) u112 112)⟩,⟨⟨Z1322,(R Z7174 u74 74),Z1322,Z1322⟩,(R u113 (R u99 Z2613 99) 113),Z3635,Z5800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5809 u48 48) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1344,(R Z7207 u74 74),Z1344,Z1344⟩,Z2628,Z3677⟩,⟨⟨Z194,Z6272,Z194,Z194⟩,⟨(R u93 Z1531 93),Z7527,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u103 Z2830 103),(R (R Z4310 u63 63) u84 84)⟩,⟨⟨(R u47 (R u15 Z742 15) 47),Z6656,(R u47 (R u15 Z742 15) 47),(R u47 (R u15 Z742 15) 47)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7664 u24 24) u122 122),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z3051,(R Z5342 u84 84)⟩,⟨⟨(R Z1117 u24 24),(R (R Z6975 u24 24) u108 108),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u109 Z2315 109),Z3386,(R (R Z5593 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5868 u48 48) u63 63) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1390,(R (R Z7289 u64 64) u74 74),Z1390,Z1390⟩,(R Z2677 u84 84),Z3797⟩,⟨⟨(R u78 Z293 78),Z6412,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1712,(R Z7554 u122 122),Z1712,Z1712⟩,Z2876,(R (R (R Z4533 u48 48) u96 96) u112 112)⟩,⟨⟨Z926,(R Z6736 u24 24),Z926,Z926⟩,⟨Z1969,Z7691,Z1969,Z1969⟩,(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z5380 u84 84)⟩,⟨⟨Z1145,Z7058,Z1145,Z1145⟩,(R u49 Z2494 49),Z3462,Z5636⟩⟩,⟨⟨⟨(R Z87 u74 74),Z6024,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1413,(R (R Z7342 u24 24) u64 64),Z1413,Z1413⟩,Z2755,Z3847⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z6484 u24 24) u122 122),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z7582,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,Z2892,(R (R (R Z4699 u48 48) u60 60) u112 112)⟩,⟨⟨Z960,(R (R Z6826 u24 24) u122 122),Z960,Z960⟩,⟨Z2046,(R (R Z7753 u64 64) u108 108),Z2046,Z2046⟩,(R Z3263 u111 111),(R (R Z5426 u48 48) u112 112)⟩,⟨⟨Z1186,Z7097,Z1186,Z1186⟩,(R u49 Z2524 49),Z3531,(R (R Z5698 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z6160 u122 122),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u93 Z1486 93),(R Z7502 u24 24),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2784,Z3878⟩,⟨⟨(R u76 Z541 76),(R Z6560 u122 122),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1836,(R Z7633 u24 24),Z1836,Z1836⟩,(R (R Z3021 u60 60) u63 63),(R (R (R Z4844 u48 48) u72 72) u112 112)⟩,⟨⟨Z1005,(R Z6873 u64 64),Z1005,Z1005⟩,⟨Z2151,(R Z7846 u122 122),Z2151,Z2151⟩,Z3325,(R (R (R Z5500 u48 48) u60 60) u112 112)⟩,⟨⟨(R u93 Z1281 93),Z7120,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2575,Z3596,(R (R (R (R Z5746 u48 48) u63 63) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5843 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1357 u74 74) u122 122),(R Z7211 u74 74),(R (R Z1357 u74 74) u122 122),(R (R Z1357 u74 74) u122 122)⟩,Z2651,Z3726⟩,⟨⟨(R u65 Z226 65),(R Z6356 u24 24),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1535 93),(R Z7539 u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2840,(R (R Z4402 u48 48) u112 112)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6672 u64 64),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1937,(R (R Z7668 u24 24) u108 108),Z1937,Z1937⟩,Z3096,(R Z5353 u84 84)⟩,⟨⟨Z1122,Z7029,Z1122,Z1122⟩,(R u109 Z2325 109),Z3397,(R Z5604 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5968,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1395,Z7309,Z1395,Z1395⟩,Z2681,Z3813⟩,⟨⟨Z303,Z6432,Z303,Z303⟩,⟨Z1735,(R Z7560 u64 64),Z1735,Z1735⟩,Z2880,(R (R Z4542 u60 60) u96 96)⟩,⟨⟨(R Z931 u84 84),Z6795,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1974,Z7706,Z1974,Z1974⟩,(R Z3206 u122 122),(R (R (R Z5398 u48 48) u84 84) u112 112)⟩,⟨⟨Z1167,Z7064,Z1167,Z1167⟩,(R u49 Z2502 49),Z3493,(R (R (R Z5644 u48 48) u60 60) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6064,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1424,(R Z7376 u64 64),Z1424,Z1424⟩,Z2769,Z3852⟩,⟨⟨(R u65 Z446 65),Z6504,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u99 Z1800 99),(R Z7605 u108 108),(R u99 Z1800 99),(R u99 Z1800 99)⟩,(R u113 Z2934 113),(R (R (R Z4706 u48 48) u63 63) u112 112)⟩,⟨⟨(R Z984 u84 84),Z6840,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 Z2059 103),(R Z7797 u108 108),(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z3301,Z5439⟩,⟨⟨Z1197,Z7102,Z1197,Z1197⟩,(R u49 Z2528 49),Z3540,(R Z5708 u96 96)⟩⟩,⟨⟨⟨Z151,(R Z6184 u74 74),Z151,Z151⟩,⟨(R u93 Z1492 93),(R Z7507 u24 24),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R Z2809 u63 63),(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R u76 Z548 76),Z6608,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u99 Z1847 99),(R Z7638 u24 24),(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z3029,(R (R (R Z4871 u48 48) u72 72) u112 112)⟩,⟨⟨(R u29 Z1044 29),(R (R Z6882 u64 64) u122 122),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R Z2184 u74 74) u108 108),Z3337,(R (R Z5527 u48 48) u112 112)⟩,⟨⟨(R u93 Z1293 93),Z7146,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2586 49),Z3616,(R (R Z5778 u43 43) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5854 u43 43) u48 48) u60 60) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1363,(R Z7219 u74 74),Z1363,Z1363⟩,Z2660,Z3765⟩,⟨⟨Z247,(R Z6376 u108 108),Z247,Z247⟩,⟨(R u93 Z1594 93),(R Z7543 u122 122),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2852,Z4442⟩,⟨⟨Z883,(R Z6688 u64 64),Z883,Z883⟩,⟨(R Z1947 u37 37),(R (R Z7675 u24 24) u122 122),(R Z1947 u37 37),(R Z1947 u37 37)⟩,(R Z3103 u108 108),(R (R Z5363 u84 84) u96 96)⟩,⟨⟨Z1134,(R (R Z7041 u24 24) u74 74),Z1134,Z1134⟩,(R u109 (R u78 Z2362 78) 109),Z3418,(R Z5614 u60 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5988,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1404,Z7314,Z1404,Z1404⟩,Z2731,Z3820⟩,⟨⟨(R u103 Z345 103),(R Z6448 u64 64),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1750,(R Z7567 u24 24),Z1750,Z1750⟩,Z2884,(R Z4618 u63 63)⟩,⟨⟨Z936,(R Z6806 u24 24),Z936,Z936⟩,⟨(R u103 (R u99 Z2010 99) 103),Z7725,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,Z3242,(R (R Z5404 u43 43) u84 84)⟩,⟨⟨(R (R Z1173 u24 24) u31 31),Z7085,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,(R u113 Z2508 113),Z3500,(R Z5653 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6084,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u76 Z1455 76),Z7490,(R u76 Z1455 76),(R u76 Z1455 76)⟩,Z2774,Z3857⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z6520,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1818,(R Z7609 u122 122),Z1818,Z1818⟩,Z2953,(R (R Z4790 u72 72) u84 84)⟩,⟨⟨Z991,(R Z6856 u108 108),Z991,Z991⟩,⟨(R u109 Z2110 109),Z7810,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z3315 u96 96) u112 112),(R (R Z5468 u48 48) u112 112)⟩,⟨⟨Z1231,(R Z7107 u24 24),Z1231,Z1231⟩,(R u49 Z2532 49),Z3575,(R Z5715 u96 96)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z6204 u74 74),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z7514,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R u103 Z2819 103),(R Z4262 u84 84)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z6624,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u99 Z1854 99),(R Z7644 u24 24),(R u99 Z1854 99),(R u99 Z1854 99)⟩,Z3033,(R (R (R (R Z4895 u48 48) u60 60) u72 72) u112 112)⟩,⟨⟨(R u93 Z1076 93),Z6948,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u99 Z2229 99),Z3355,(R (R (R Z5572 u43 43) u48 48) u112 112)⟩,⟨⟨Z1311,Z7161,Z1311,Z1311⟩,(R u113 Z2603 113),Z3620,(R (R (R Z5782 u48 48) u63 63) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5864 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1374,(R (R (R Z7237 u24 24) u64 64) u74 74),Z1374,Z1374⟩,Z2668,Z3774⟩,⟨⟨(R u78 Z281 78),Z6396,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z7547 u108 108),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,Z2870,(R Z4459 u60 60)⟩,⟨⟨Z905,(R Z6704 u122 122),Z905,Z905⟩,⟨Z1963,(R (R Z7681 u24 24) u64 64),Z1963,Z1963⟩,(R u109 (R u93 Z3150 93) 109),(R Z5375 u84 84)⟩,⟨⟨Z1139,(R Z7051 u74 74),Z1139,Z1139⟩,(R u49 Z2490 49),Z3427,Z5621⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6008,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1409,(R Z7320 u24 24),Z1409,Z1409⟩,Z2748,Z3827⟩,⟨⟨Z360,(R (R Z6468 u24 24) u108 108),Z360,Z360⟩,⟨(R Z1760 u97 97),(R (R Z7575 u24 24) u122 122),(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2888,(R (R (R Z4675 u43 43) u48 48) u112 112)⟩,⟨⟨Z954,(R Z6818 u24 24),Z954,Z954⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z7741 u108 108),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R Z3258 u111 111),(R (R (R Z5410 u48 48) u84 84) u112 112)⟩,⟨⟨Z1180,Z7093,Z1180,Z1180⟩,(R u113 Z2519 113),Z3506,(R (R Z5667 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6140,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1477 29),Z7495,(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2778,Z3873⟩,⟨⟨Z512,(R Z6544 u108 108),Z512,Z512⟩,⟨Z1832,(R Z7622 u64 64),Z1832,Z1832⟩,(R Z2969 u60 60),(R Z4831 u72 72)⟩,⟨⟨Z998,(R Z6863 u108 108),Z998,Z998⟩,⟨(R u109 Z2122 109),(R (R Z7826 u64 64) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3319,(R (R Z5489 u48 48) u112 112)⟩,⟨⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R Z7112 u24 24),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,(R u113 Z2554 113),Z3585,(R (R (R (R Z5738 u43 43) u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z6224 u74 74) u122 122),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u29 Z1504 29),(R Z7521 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u103 Z2823 103),(R (R (R Z4294 u48 48) u84 84) u112 112)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z6640 u108 108),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1863,(R (R Z7660 u24 24) u108 108),Z1863,Z1863⟩,Z3044,(R Z5320 u84 84)⟩,⟨⟨Z1095,Z6957,Z1095,Z1095⟩,(R (R (R Z2266 u12 12) u43 43) u60 60),Z3373,(R (R (R Z5580 u48 48) u63 63) u112 112)⟩,⟨⟨Z1323,(R Z7202 u74 74),Z1323,Z1323⟩,(R u113 Z2614 113),Z3637,(R Z5801 u63 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19911 ok19911)
