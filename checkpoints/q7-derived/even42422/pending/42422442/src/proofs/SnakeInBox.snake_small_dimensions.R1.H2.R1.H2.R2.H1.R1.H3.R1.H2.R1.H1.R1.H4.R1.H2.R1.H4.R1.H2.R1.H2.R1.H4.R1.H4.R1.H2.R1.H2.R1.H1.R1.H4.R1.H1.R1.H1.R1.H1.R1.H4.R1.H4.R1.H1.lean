import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s39646 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 134152230699056) (lf 57349)) (node (lf 10478164998020038606860) (lf 1008913530995081268) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056347) (lf 7527172396562072010796) (lf 2056347) (lf 2056347)) (node (lf 1826911) (lf 747687708499165220) (lf 1826911) (lf 1826911))) (node (node (lf 13356032135) (lf 3342675) (lf 8560081975002093977638) (lf 13356032135)) (node (lf 26940786663461) (lf 1144030862041055299) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681115941660810297348) (lf 112163071557696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 114359611818052) (lf 16443580645) (lf 16443580645))) (node (node (lf 1215988393071165446) (lf 3473791) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 6936768500368374268044) (lf 8264852999531353325596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 1130538755527983112) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735147) (lf 140746616209416) (lf 8523735147) (lf 8523735147))) (node (node (lf 7822230220957885309074) (lf 1008913529518686238) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702859460757) (lf 9371909846634584522782) (lf 134702859460757) (lf 134702859460757)) (node (lf 47834326425623) (lf 137998641954836) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711438234930348092) (lf 9529917454) (lf 1711438234930348092) (lf 1711438234930348092)))) (node (node (node (lf 1138823) (lf 3457321) (lf 15972810820) (lf 1138823)) (node (lf 999903581552459926) (lf 12215148598) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058221) (lf 7822239241346715402292) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 1153011674963247140) (lf 17114587295) (lf 17114587295))) (node (node (lf 11342520453) (lf 3375457) (lf 9445795912016963928112) (lf 11342520453)) (node (lf 31339370061833) (lf 17046683715) (lf 31339370061833) (lf 31339370061833)) (node (lf 4899528773) (lf 139651399532616) (lf 4899528773) (lf 4899528773)) (node (lf 16040927463) (lf 1044943975603830854) (lf 16040927463) (lf 16040927463))) (node (node (lf 14027202697) (lf 918823944382414872) (lf 14027202697) (lf 14027202697)) (node (lf 855780697633505422) (lf 7896017197248293535772) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 12322920488879407054918) (lf 85221546852364) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7852433461) (lf 9445480638052814864392) (lf 7852433461) (lf 7852433461))) (node (node (lf 118207768879251) (lf 900827139132686376) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 98967321215016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839167561) (lf 1130493676490096662) (lf 5839167561) (lf 5839167561)) (node (lf 8658083937) (lf 9932668948) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 2483134469) (lf 3178809) (lf 129757942218856) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 1144019866924638272) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 112162266251316) (lf 12819292319) (lf 12819292319)) (node (lf 827427) (lf 1130537658029604902) (lf 827427) (lf 827427))) (node (node (lf 13624254603) (lf 3342697) (lf 1153030364848504900) (lf 13624254603)) (node (lf 1044928033423917192) (lf 9371702677753190219800) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436416009) (lf 698134917183275016) (lf 5436416009) (lf 5436416009)) (node (lf 1621353596925313064) (lf 1062977065811017832) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 7748434236364146507923) (lf 878288799225069596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581233) (lf 9371900838335818137628) (lf 1581233) (lf 1581233)) (node (lf 5839167571) (lf 1130485979371716622) (lf 5839167571) (lf 5839167571)) (node (lf 13798732086116386390102) (lf 8560181037701221892104) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7896026205551489900690) (lf 878301994438541356) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339772813337) (lf 7896107275837910876200) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827037) (lf 1130537656955863062) (lf 1827037) (lf 1827037)) (node (lf 3326211) (lf 891795194289520662) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 9002758795676143108132) (lf 4764803079)) (node (lf 30239321546759) (lf 963882483530252364) (lf 30239321546759) (lf 30239321546759)) (node (lf 1153027620231151792) (lf 7896125297933001785398) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925283) (lf 1130537658700693552) (lf 1925283) (lf 1925283))) (node (node (lf 112710479093899) (lf 3309943) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926672416811) (lf 7822320290746845429784) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980235) (lf 85221278416904) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 6124994647185017716744) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235091) (lf 10469531676) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 9371756724247253647390) (lf 1482805) (lf 1482805)) (node (lf 102762974726246480931749908) (lf 1071941932995690510) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9372058511608756486326) (lf 129751768203276) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 84122707067016) (lf 13087637548) (lf 84122707067016) (lf 84122707067016)) (node (lf 417835) (lf 7527082324569524437036) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 13959913552) (lf 6510321749) (lf 6510321749)) (node (lf 3162383) (lf 135250937036836) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155655) (lf 3522847) (lf 13288128568) (lf 155655)) (node (lf 990878240020267148) (lf 13087703092) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575917) (lf 7822338316140471222316) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 90170355810340) (lf 6510338079) (lf 6510338079))) (node (node (lf 9740061028098481635332) (lf 3178841) (lf 1062940778772758566) (lf 9740061028098481635332)) (node (lf 31339370061863) (lf 14362001475) (lf 31339370061863) (lf 31339370061863)) (node (lf 6912925767) (lf 116561118134336) (lf 6912925767) (lf 6912925767)) (node (lf 16443547813) (lf 129752774836292) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171591) (lf 711652308504789016) (lf 1171591) (lf 1171591)) (node (lf 8707709974640019669132) (lf 6715371533333206204444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 1130481581190922252) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139654017663206) (lf 8560027915313891016712) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1237015) (lf 1144001175226966046) (lf 1237015) (lf 1237015)) (node (lf 1098981675319574676) (lf 6641602578033813061672) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804116164807) (lf 1130517865612050452) (lf 135804116164807) (lf 135804116164807)) (node (lf 14093889002893308969054) (lf 129751902421006) (lf 14093889002893308969054) (lf 14093889002893308969054)))) (node (node (node (lf 1204363) (lf 3211569) (lf 114362497499206) (lf 1204363)) (node (lf 319523) (lf 1144014369366499382) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 7527136372163099492404) (lf 1564735) (lf 1564735)) (node (lf 12987084341976450695248) (lf 137999849816102) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 110512261111941) (lf 3539297) (lf 1062958370958917688) (lf 110512261111941)) (node (lf 89464347826477860678582308) (lf 6715317487938654404632) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57729796874311) (lf 117661435084876) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 1071965573368102982) (lf 16577847527) (lf 16577847527))) (node (node (lf 114361021612172) (lf 954870333587488792) (lf 114361021612172) (lf 114361021612172)) (node (lf 1071961176731336846) (lf 7822239228152575868956) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1712209) (lf 891797947766325260) (lf 1712209) (lf 1712209)) (node (lf 134706483601589) (lf 936823494652919816) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100615582834823) (lf 963862685005930536) (lf 100615582834823) (lf 100615582834823)) (node (lf 100617327796375) (lf 7527091329569755938856) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839069209) (lf 1130500273559961622) (lf 5839069209) (lf 5839069209)) (node (lf 17249067233) (lf 134150351650836) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 130857722298476) (lf 4630814725)) (node (lf 99517145063557) (lf 954873085252239432) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325151) (lf 117659824472116) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 138000520904752) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957888523) (lf 3309933) (lf 1153051255569743940) (lf 24740957888523)) (node (lf 3020251147) (lf 9371720692151699734552) (lf 3020251147) (lf 3020251147)) (node (lf 114912455614601) (lf 698139315229851656) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241481) (lf 1130537662458789992) (lf 15638241481) (lf 15638241481))) (node (node (lf 46731190509587) (lf 878296495806578716) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466419) (lf 6346436652957855711262) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 792718756098211854) (lf 14295916691) (lf 14295916691)) (node (lf 13798732086115580952630) (lf 8560226073697495678984) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1253401) (lf 900814488306475052) (lf 1253401) (lf 1253401)) (node (lf 35737953542185) (lf 112161460944936) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810587) (lf 11141341222) (lf 1810587) (lf 1810587)) (node (lf 3514795) (lf 1153003976569421846) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617434119) (lf 3211591) (lf 1044925280483213348) (lf 2617434119)) (node (lf 10847144904496058220550) (lf 13691805772) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 581699) (lf 116560447045686) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 138001997414456) (lf 1876069) (lf 1876069))) (node (node (lf 13758472325) (lf 3219847) (lf 13758472325) (lf 13758472325)) (node (lf 59926672416805) (lf 9371864807339775852568) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551710789) (lf 891797947497889800) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315693613) (lf 90169080578056) (lf 7315693613) (lf 7315693613))) (node (node (lf 86321931657349) (lf 774706001822973982) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638464533) (lf 9371765731446508404766) (lf 31339638464533) (lf 31339638464533)) (node (lf 134154714497172) (lf 1130485979774369812) (lf 134154714497172) (lf 134154714497172)) (node (lf 17248985321) (lf 738667309266403340) (lf 17248985321) (lf 17248985321))) (node (node (lf 10268868744) (lf 878301994975412276) (lf 10268868744) (lf 10268868744)) (node (lf 1548459) (lf 7084369473998944649260) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 15838961772) (lf 6241820749) (lf 6241820749)) (node (lf 3162391) (lf 11140628518) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 286739) (lf 3260709) (lf 15972810808) (lf 286739)) (node (lf 1302559) (lf 900819985864613942) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 7896161321232462676012) (lf 4094074909) (lf 4094074909)) (node (lf 1040479) (lf 891802896575283236) (lf 1040479) (lf 1040479))) (node (node (lf 9740205152083657170950) (lf 3342681) (lf 9002902911963730853926) (lf 9740205152083657170950)) (node (lf 57728185999399) (lf 1144031966183538774) (lf 57728185999399) (lf 57728185999399)) (node (lf 118210990497927) (lf 139650862661696) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 134150821412932) (lf 7047274567) (lf 7047274567))) (node (node (lf 11879440525) (lf 819738698689306648) (lf 11879440525) (lf 11879440525)) (node (lf 11879637135) (lf 8264898035527627112476) (lf 11879637135) (lf 11879637135)) (node (lf 7449747527) (lf 1130485979237498892) (lf 7449747527) (lf 7449747527)) (node (lf 16577896691) (lf 6494001586253917896712) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836387863) (lf 810740302842593320) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772796951) (lf 7822194198753371848744) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116066455) (lf 1071941933398343700) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358953199) (lf 792711603501269006) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1597587) (lf 3195187) (lf 134153707094086) (lf 1597587)) (node (lf 1368227) (lf 918839882200670272) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 105565196386356) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095056) (lf 1130512369261789222) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 110512261243017) (lf 3260771) (lf 1098992666072973368) (lf 110512261243017)) (node (lf 128104984289447) (lf 7895909108658213191704) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259986953) (lf 117661971955796) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 1153059506604736582) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 1008913529116033048) (lf 1543675923) (lf 1543675923)) (node (lf 167129056116776) (lf 7896071240443822080028) (lf 167129056116776) (lf 167129056116776)) (node (lf 53331750395977) (lf 1130531059214909452) (lf 53331750395977) (lf 53331750395977)) (node (lf 1103514964915290292) (lf 1152996279987929096) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171532435) (lf 11275624488) (lf 118208171532435) (lf 118208171532435)) (node (lf 855784546461073558) (lf 7379562412976084877352) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510157849) (lf 1130512368188047382) (lf 6510157849) (lf 6510157849)) (node (lf 141304291655872) (lf 96767089967126) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 135255903092846) (lf 10000375941)) (node (lf 125906229502117) (lf 13422362691) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288241712) (lf 139650057355316) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876163) (lf 1130512369932877872) (lf 1876163) (lf 1876163))) (node (node (lf 9887652997285959254020) (lf 3178869) (lf 9002947965552190685254) (lf 9887652997285959254020)) (node (lf 11611234443) (lf 7084369463003828371480) (lf 11611234443) (lf 11611234443)) (node (lf 114362699792520) (lf 10402988040) (lf 114362699792520) (lf 114362699792520)) (node (lf 1049465172316979368) (lf 1130537662727225452) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 29138736029701) (lf 878301993364799516) (lf 29138736029701) (lf 29138736029701)) (node (lf 92487031301390908245950482) (lf 92369580261406) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5704933445) (lf 85221681168398) (lf 5704933445) (lf 5704933445)) (node (lf 17114783975) (lf 9445831918823750402056) (lf 17114783975) (lf 17114783975))) (node (node (lf 1677910025) (lf 918841537910636588) (lf 1677910025) (lf 1677910025)) (node (lf 11511025036863824265240) (lf 8265105207707556298792) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1826971) (lf 458779) (lf 1826971) (lf 1826971)) (node (lf 3227913) (lf 96768029491236) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134560903) (lf 3375437) (lf 1062939679261229092) (lf 10134560903)) (node (lf 11342766215) (lf 963886874261880899) (lf 11342766215) (lf 11342766215)) (node (lf 1663171) (lf 123157516910646) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 138004279394360) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049477) (lf 3441021) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238059478307651596) (lf 123155503644696) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162573) (lf 1130531058946473992) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 9127362568) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108257235077) (lf 900806791725080606) (lf 117108257235077) (lf 117108257235077)) (node (lf 93089501971846011145191444) (lf 8265042151815214858270) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839151175) (lf 1130493676355878932) (lf 5839151175) (lf 5839151175)) (node (lf 17181884648) (lf 76970377805836) (lf 17181884648) (lf 17181884648))) (node (node (lf 221195) (lf 900818886352986164) (lf 221195) (lf 221195)) (node (lf 1564843) (lf 7896026213243641315372) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 16375832692) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 135251071254566) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 13288128580) (lf 1138821)) (node (lf 10551960982613777399822) (lf 954870335600754742) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 499741) (lf 123156845821996) (lf 499741) (lf 499741)) (node (lf 17114603743) (lf 1130533259848810532) (lf 17114603743) (lf 17114603743))) (node (node (lf 13490004103) (lf 3473755) (lf 1107982273275691056) (lf 13490004103)) (node (lf 57727649128485) (lf 15033983072) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486466154191170060422) (lf 8265105225299742343240) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 140747891277892) (lf 7449927719) (lf 7449927719))) (node (node (lf 14027202703) (lf 864780748853870616) (lf 14027202703) (lf 14027202703)) (node (lf 16040419495) (lf 7895981168451274506268) (lf 16040419495) (lf 16040419495)) (node (lf 7449698319) (lf 747682759690207244) (lf 7449698319) (lf 7449698319)) (node (lf 2007157) (lf 7674593206973476683784) (lf 2007157) (lf 2007157))) (node (node (lf 47832447049751) (lf 819747502097350696) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633258007) (lf 7379508369780556333096) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108003719927611542) (lf 1130538756333289492) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445881521099733975230) (lf 82473304375316) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1409359877) (lf 3522869) (lf 129756331606096) (lf 1409359877)) (node (lf 29140078370853) (lf 1008913531800387648) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581247) (lf 8265042163909842763828) (lf 1581247) (lf 1581247)) (node (lf 140752589652176) (lf 1062940781927301158) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 5033271307) (lf 3211625) (lf 1153051255569743928) (lf 5033271307)) (node (lf 128104447385737) (lf 6641584554839210524696) (lf 128104447385737) (lf 128104447385737)) (node (lf 7047028805) (lf 123159664394326) (lf 7047028805) (lf 7047028805)) (node (lf 1621353597059760168) (lf 1130533262801600592) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 12013707411) (lf 13087473688) (lf 12013707411) (lf 12013707411)) (node (lf 12953460909) (lf 112160655638556) (lf 12953460909) (lf 12953460909)) (node (lf 15101206733) (lf 1130534357749841932) (lf 15101206733) (lf 15101206733)) (node (lf 69826975162455) (lf 1062924286098440200) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 118209782210711) (lf 1144006672785104936) (lf 118209782210711) (lf 118209782210711)) (node (lf 1107989974220062870) (lf 105564391079976) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1549291054011318296) (lf 1130531059885998102) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3219847) (lf 129752439291926) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3547567) (lf 747687701855387684) (lf 1105927)) (node (lf 8412490009117514285188) (lf 954875282128011340) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806492703664571351088) (lf 105565330604086) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1892547) (lf 1062946279485440048) (lf 1892547) (lf 1892547))) (node (node (lf 10537246859) (lf 3211639) (lf 9445831952908610863174) (lf 10537246859)) (node (lf 15771984011) (lf 100065759117336) (lf 15771984011) (lf 15771984011)) (node (lf 1663051) (lf 747682759421771784) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 1153059509691744372) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980732527781374738436) (lf 954870333855924252) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 7084360459103108497438) (lf 12282388627) (lf 12282388627)) (node (lf 7852433477) (lf 936833944174329870) (lf 7852433477) (lf 7852433477)) (node (lf 16577781943) (lf 9395798028) (lf 16577781943) (lf 16577781943))) (node (node (lf 3825410069) (lf 1008913530458210348) (lf 3825410069) (lf 3825410069)) (node (lf 499739) (lf 9371954888128416448552) (lf 499739) (lf 499739)) (node (lf 2056395) (lf 1269828) (lf 2056395) (lf 2056395)) (node (lf 3522827) (lf 127554355527716) (lf 3522827) (lf 3522827)))) (node (node (node (lf 11208351879) (lf 3408207) (lf 9445624768634053771300) (lf 11208351879)) (node (lf 15503646887) (lf 14228414548) (lf 15503646887) (lf 15503646887)) (node (lf 46734412128261) (lf 7896107289032050409536) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 138005084799032) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980775231620) (lf 3359103) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 6715326497336932417564) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827885064449117683724) (lf 1130534357481406472) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307833036972) (lf 129751499767816) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 117110136348821) (lf 954849988058832926) (lf 117110136348821) (lf 117110136348821)) (node (lf 99517816152213) (lf 9371864810638310735902) (lf 99517816152213) (lf 99517816152213)) (node (lf 7986667591) (lf 1130500273425743892) (lf 7986667591) (lf 7986667591)) (node (lf 2056427) (lf 9003074034455920082956) (lf 2056427) (lf 2056427))) (node (node (lf 1269899) (lf 954862082686738484) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 7822284272944942678060) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 16846340214) (lf 15101304989) (lf 15101304989)) (node (lf 3473693) (lf 108863462883376) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 135251742343216) (lf 155653)) (node (lf 85837127663780156267462668) (lf 12080021539) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150015983770) (lf 7822320301741961707564) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338135) (lf 1130494776941264932) (lf 6510338135) (lf 6510338135))) (node (node (lf 7305658333200028598407) (lf 3375445) (lf 91264028966950) (lf 7305658333200028598407)) (node (lf 31338833174565) (lf 1144030866671910996) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115943859833552900) (lf 9371864829330008408128) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 138002668585028) (lf 15638241445) (lf 15638241445))) (node (node (lf 10671480971) (lf 3506559) (lf 10671480971) (lf 10671480971)) (node (lf 8707709976289488486564) (lf 86871887822876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472298815690) (lf 1153006725885853704) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 8523735143) (lf 6125057697579801018376) (lf 8523735143) (lf 8523735143))) (node (node (lf 7822230218758660702340) (lf 10940039198) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 123155906297886) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003799) (lf 891797948303196180) (lf 65426781003799) (lf 65426781003799)) (node (lf 1711438234393477180) (lf 9530015758) (lf 1711438234393477180) (lf 1711438234393477180)))) (node (node (node (lf 1204359) (lf 3244331) (lf 16375513156) (lf 1204359)) (node (lf 999903581552459918) (lf 12214362166) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685058205) (lf 8264961099116549947444) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 792724804284579878) (lf 1843297) (lf 1843297))) (node (node (lf 13490004101) (lf 3408225) (lf 129749620391992) (lf 13490004101)) (node (lf 57728186064937) (lf 17047249022) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729259987013) (lf 7896161338824648720460) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 1130531063107223622) (lf 16577798375) (lf 16577798375))) (node (node (lf 96766553849992) (lf 918817891968114712) (lf 96766553849992) (lf 96766553849992)) (node (lf 1071961176731369638) (lf 98966515908636) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 12322848423588385046542) (lf 137998104985612) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 13724904574675183108148) (lf 792708304966385672) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 87421443301511) (lf 918841537642201128) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104703966975552176150) (lf 9371756729744811786280) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839167513) (lf 747682760361295894) (lf 5839167513) (lf 5839167513)) (node (lf 8658083905) (lf 108861583835156) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 4630618117) (lf 3211577) (lf 130857453863016) (lf 4630618117)) (node (lf 99517413531813) (lf 918844280247222339) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325175) (lf 7896161325630509187124) (lf 17114325175) (lf 17114325175)) (node (lf 942183) (lf 1107976778201088038) (lf 942183) (lf 942183))) (node (node (lf 13624270987) (lf 3178861) (lf 1044949469739221060) (lf 13624270987)) (node (lf 1044931881915957384) (lf 6715389545532692463640) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 57729796874249) (lf 1130480481410842632) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 1130533264412213352) (lf 15638257865) (lf 15638257865))) (node (node (lf 1220629) (lf 756694358065217564) (lf 1220629) (lf 1220629)) (node (lf 11879686313) (lf 117658213859356) (lf 11879686313) (lf 11879686313)) (node (lf 102158438002440724053245970) (lf 10403037198) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13798732086116386390070) (lf 8707754990291166740488) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 7896026202252887867526) (lf 864785697394393132) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558569) (lf 109962437656616) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810643) (lf 1130538756467507222) (lf 1810643) (lf 1810643)) (node (lf 3350935) (lf 1062931982679736342) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543626759) (lf 3293509) (lf 9445480653445977653284) (lf 1543626759)) (node (lf 56628540153895) (lf 13690830883) (lf 56628540153895) (lf 56628540153895)) (node (lf 140750441922736) (lf 112162400469046) (lf 140750441922736) (lf 140750441922736)) (node (lf 1990851) (lf 10402431032) (lf 1990851) (lf 1990851))) (node (node (lf 112711552835723) (lf 3342711) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926403964965) (lf 109961363914776) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772246155) (lf 137997836550152) (lf 15772246155) (lf 15772246155)) (node (lf 7315742797) (lf 7305586267904576503816) (lf 7315742797) (lf 7315742797))) (node (node (lf 99516339626131) (lf 13087506460) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638579221) (lf 7527091324072197799966) (lf 31339638579221) (lf 31339638579221)) (node (lf 134155184283858) (lf 1130534357884059662) (lf 134155184283858) (lf 134155184283858)) (node (lf 17249001717) (lf 130851279847436) (lf 17249001717) (lf 17249001717))) (node (node (lf 10268885140) (lf 1144008874291871788) (lf 10268885140) (lf 10268885140)) (node (lf 11584834534455200006170) (lf 7822230229749414133804) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321741) (lf 16846028880) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 140748495257636) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548871) (lf 3178789) (lf 13959299128) (lf 548871)) (node (lf 990895282651873428) (lf 1144013269854871604) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575901) (lf 7896125292435443646508) (lf 4362575901) (lf 4362575901)) (node (lf 778327) (lf 137999715598372) (lf 778327) (lf 778327))) (node (node (lf 9740205143286557491204) (lf 3211609) (lf 1098969576328593446) (lf 9740205143286557491204)) (node (lf 26940786663433) (lf 14362894422) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839052807) (lf 9371900858127027437632) (lf 5839052807) (lf 5839052807)) (node (lf 1892455) (lf 138004547862596) (lf 1892455) (lf 1892455))) (node (node (lf 1302671) (lf 756694357796782104) (lf 1302671) (lf 1302671)) (node (lf 8707709976289488437388) (lf 7084306414808068325404) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097464460) (lf 698139315498287116) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1990771) (lf 8707601867903835865096) (lf 1990771) (lf 1990771))) (node (node (lf 17044108140563) (lf 774711505823563816) (lf 17044108140563) (lf 17044108140563)) (node (lf 1098977826827436180) (lf 7084324435803647606824) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 118211661586583) (lf 1044920335634071572) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093889002893308837950) (lf 130851414065166) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 1335435) (lf 3244337) (lf 127556637229126) (lf 1335435)) (node (lf 352291) (lf 1144021519950659638) (lf 352291) (lf 352291)) (node (lf 4362592311) (lf 7822284277342989189172) (lf 4362592311) (lf 4362592311)) (node (lf 141302345490641) (lf 91269867536422) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 11342651529) (lf 3162467) (lf 1098987168514752568) (lf 11342651529)) (node (lf 92919941079177) (lf 7084252369413516525592) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453641) (lf 9371909871923351961676) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 1130534361642156102) (lf 16040911047) (lf 16040911047))) (node (node (lf 114361021612168) (lf 963853888912908312) (lf 114361021612168) (lf 114361021612168)) (node (lf 1071961176328683662) (lf 100066027552796) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5436448841) (lf 1130512367516958732) (lf 5436448841) (lf 5436448841)) (node (lf 16443547861) (lf 1044909887320424456) (lf 16443547861) (lf 16443547861))) (node (node (lf 118207768879239) (lf 963877533915988008) (lf 118207768879239) (lf 118207768879239)) (node (lf 135801968418983) (lf 7896026211044618059816) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510256201) (lf 137998776074262) (lf 6510256201) (lf 6510256201)) (node (lf 17249067201) (lf 135249863294996) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 9463472261) (lf 3506491) (lf 134156257230956) (lf 9463472261)) (node (lf 125906229469349) (lf 963880277192015939) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 9371909858729212428340) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 96767425675312) (lf 1892581) (lf 1892581))) (node (node (lf 42333143932939) (lf 3342701) (lf 1153055653616320580) (lf 42333143932939)) (node (lf 7181017131) (lf 7084360455804573614104) (lf 7181017131) (lf 7181017131)) (node (lf 128106595147913) (lf 1130484879457419272) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241449) (lf 1130538761970434152) (lf 15638241449) (lf 15638241449))) (node (node (lf 15944596496389) (lf 810737553593761820) (lf 15944596496389) (lf 15944596496389)) (node (lf 3691421747) (lf 7084306415907579953182) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 1130500273023090702) (lf 16309215443) (lf 16309215443)) (node (lf 17114783987) (lf 9445669789237164769288) (lf 17114783987) (lf 17114783987))) (node (node (lf 31337759301653) (lf 900827139401121836) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542169) (lf 7896161319033439420456) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827027) (lf 16845684774) (lf 1827027) (lf 1827027)) (node (lf 3547567) (lf 9445624760937472376854) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 3260743) (lf 1062939679261130788) (lf 4764917767)) (node (lf 88859811120682653817520134) (lf 1144026466477916236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 614467) (lf 9371900852629469298742) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 114359611818040) (lf 7315726437) (lf 7315726437))) (node (node (lf 11611119757) (lf 3375485) (lf 11611119757) (lf 11611119757)) (node (lf 59926672416781) (lf 7896161310237346398232) (lf 59926672416781) (lf 59926672416781)) (node (lf 42336231399437) (lf 1130512367248523272) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 91268592222216) (lf 7315497005) (lf 7315497005))) (node (node (lf 99516339658901) (lf 810734798842003486) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864357) (lf 7896071241543333707806) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364884) (lf 10403086356) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140753999134952) (lf 8707601870102859120652) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1269787) (lf 864790095440904244) (lf 1269787) (lf 1269787)) (node (lf 1548443) (lf 7379517379178834346028) (lf 1548443) (lf 1548443)) (node (lf 761941) (lf 16846258284) (lf 761941) (lf 761941)) (node (lf 3211543) (lf 114360350015526) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548883) (lf 3309861) (lf 16375513144) (lf 548883)) (node (lf 10551816850382935736334) (lf 900827140072210486) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 499765) (lf 116559775957036) (lf 499765) (lf 499765)) (node (lf 778271) (lf 1130512369127571492) (lf 778271) (lf 778271))) (node (node (lf 9740205152083657170948) (lf 3359067) (lf 8707908129171172032550) (lf 9740205152083657170948)) (node (lf 57727112241161) (lf 15033172003) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575462789314) (lf 7822338331533634011208) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274535) (lf 138005084799044) (lf 7047274535) (lf 7047274535))) (node (node (lf 14026924173) (lf 819744752580083736) (lf 14026924173) (lf 14026924173)) (node (lf 16040468647) (lf 92369446043676) (lf 16040468647) (lf 16040468647)) (node (lf 5436399631) (lf 10403020812) (lf 5436399631) (lf 5436399631)) (node (lf 16443662515) (lf 747672308692598792) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447000599) (lf 810740296400142376) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772698647) (lf 8264916056523206393896) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951430) (lf 1130534358286712852) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310388959) (lf 1152999578522812430) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 135253218738246) (lf 7158066364012550996100)) (node (lf 1400995) (lf 954868679756505152) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 9371810779537410097204) (lf 8523341879) (lf 8523341879)) (node (lf 140752589668572) (lf 936839992360697894) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 7379454317793297612932) (lf 3309923) (lf 1153035862406725688) (lf 7379454317793297612932)) (node (lf 128104447402121) (lf 85772107743256) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436416069) (lf 9371909876321398472788) (lf 5436416069) (lf 5436416069)) (node (lf 15503777959) (lf 1044949473161969744) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422740499) (lf 10200834072) (lf 3422740499) (lf 3422740499)) (node (lf 167130062790700) (lf 105563585773596) (lf 167130062790700) (lf 167130062790700)) (node (lf 1513262256791060552) (lf 1062934733606715404) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2023543) (lf 891787497708224520) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 11274838056) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220161190) (lf 7527136365566029725736) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1549291054145634376) (lf 936833944711200790) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3162371) (lf 10066788374) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074117765) (lf 3473729) (lf 140753461313646) (lf 11074117765)) (node (lf 125906229436549) (lf 13423370312) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806492703664705601592) (lf 7822284278442500816950) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876131) (lf 936845489918836784) (lf 1876131) (lf 1876131))) (node (node (lf 9887797112474035109892) (lf 3195253) (lf 9445669823322025230406) (lf 9887797112474035109892)) (node (lf 15772000427) (lf 7527091320773662916632) (lf 15772000427) (lf 15772000427)) (node (lf 127556839325832) (lf 16845438984) (lf 127556839325832) (lf 127556839325832)) (node (lf 1925227) (lf 1130537662861443182) (lf 1925227) (lf 1925227))) (node (node (lf 46732801155093) (lf 900827138327379996) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405043) (lf 7527046288075924013086) (lf 12282405043) (lf 12282405043)) (node (lf 7852433491) (lf 137998239301646) (lf 7852433491) (lf 7852433491)) (node (lf 17114783959) (lf 90169349013516) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410071) (lf 954857689941966892) (lf 3825410071) (lf 3825410071)) (node (lf 11511056563710617518104) (lf 117659019165736) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1728715) (lf 1269816) (lf 1728715) (lf 1728715)) (node (lf 3260681) (lf 11006312484) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208302727) (lf 3457357) (lf 1098968476817063972) (lf 11208302727)) (node (lf 15503532199) (lf 963886881576763476) (lf 15503532199) (lf 15503532199)) (node (lf 1728707) (lf 139650191573046) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 138004547862584) (lf 7852630117) (lf 7852630117))) (node (node (lf 112710479093893) (lf 3473789) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739125925) (lf 139648178307096) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 1062934733338279944) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833233612) (lf 108860778528776) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 117110136316053) (lf 900827138461597726) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593337380) (lf 109961766567966) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7986667603) (lf 747682760227078164) (lf 7986667603) (lf 7986667603)) (node (lf 17181868264) (lf 1062926485121597452) (lf 17181868264) (lf 17181868264))) (node (node (lf 1286299) (lf 900827139937992756) (lf 1286299) (lf 1286299)) (node (lf 1564827) (lf 100067101294636) (lf 1564827) (lf 1564827)) (node (lf 761885) (lf 16846323828) (lf 761885) (lf 761885)) (node (lf 3375389) (lf 140748629475366) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 13959299140) (lf 1204357)) (node (lf 86441664369572064459407374) (lf 963870386754863158) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 139649520484396) (lf 12953559221) (lf 12953559221)) (node (lf 15101321375) (lf 1071946881670430756) (lf 15101321375) (lf 15101321375))) (node (node (lf 92919001325703) (lf 3490139) (lf 1153018270220484656) (lf 92919001325703)) (node (lf 31338833158153) (lf 1144037461594194016) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575395639430) (lf 117661166649416) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 140754333728836) (lf 7986798663) (lf 7986798663))) (node (node (lf 11879424137) (lf 864774695835664408) (lf 11879424137) (lf 11879424137)) (node (lf 12819161231) (lf 94568469331996) (lf 12819161231) (lf 12819161231)) (node (lf 7449862215) (lf 1130494775330652172) (lf 7449862215) (lf 7449862215)) (node (lf 7852679253) (lf 8560036922513145774088) (lf 7852679253) (lf 7852679253))) (node (node (lf 84023517546404981246148614) (lf 878301994170105896) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 7822230227550390878248) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553853078) (lf 10403102742) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445881521099197104318) (lf 90169885884436) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 130855843250256) (lf 2483101701)) (node (lf 29139809902597) (lf 12886237248) (lf 29139809902597) (lf 29139809902597)) (node (lf 12953575583) (lf 109963242962996) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 1130533259983028262) (lf 843877) (lf 843877))) (node (node (lf 2885804043) (lf 3228009) (lf 1153055653616320568) (lf 2885804043)) (node (lf 128104984289417) (lf 7084306412609045069848) (lf 128104984289417) (lf 128104984289417)) (node (lf 4899512329) (lf 9371954913417183887446) (lf 4899512329) (lf 4899512329)) (node (lf 13282128667113555558440) (lf 1071971070926241872) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14161191059) (lf 1144003925751349272) (lf 14161191059) (lf 14161191059)) (node (lf 1450157) (lf 9371864809538799108124) (lf 1450157) (lf 1450157)) (node (lf 15101206729) (lf 1130537656284774412) (lf 15101206729) (lf 15101206729)) (node (lf 69826975162423) (lf 1098953083654275080) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 118209782145159) (lf 1144021519011135528) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653868811560468630) (lf 9371810772940340330536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 1130533258909286422) (lf 778333) (lf 778333)) (node (lf 3260675) (lf 135249997512726) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 747687702660694052) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 954875276826345539) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115624304816) (lf 7896107283534492270646) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892515) (lf 1130533260654116912) (lf 1892515) (lf 1892515))) (node (node (lf 11610988683) (lf 3228023) (lf 9445831958406169002064) (lf 11610988683)) (node (lf 1417261) (lf 9371765728147973521432) (lf 1417261) (lf 1417261)) (node (lf 630859) (lf 1130494775062216712) (lf 630859) (lf 630859)) (node (lf 15906726059) (lf 8707493781512778776584) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840614172431630340) (lf 963877533110681628) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16308953267) (lf 7527082316872943042590) (lf 16308953267) (lf 16308953267)) (node (lf 5704818709) (lf 1044920335231418382) (lf 5704818709) (lf 5704818709)) (node (lf 16577650871) (lf 108861046964236) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825410057) (lf 11543085091) (lf 3825410057) (lf 3825410057)) (node (lf 516147) (lf 139649252048936) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 2056260) (lf 1663131) (lf 1663131)) (node (lf 3195149) (lf 129753378816036) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 8707908128071660404772) (lf 13355835527)) (node (lf 15503515783) (lf 14227767363) (lf 15503515783) (lf 15503515783)) (node (lf 97926681115943860034904130) (lf 109964048269376) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564517) (lf 138005219033144) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 103915460010125) (lf 7084261378811794538524) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 1098963530357309448) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1067481769849749676) (lf 130851011411976) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136283269) (lf 963859941058854942) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322573477) (lf 116558836432926) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839052823) (lf 85222083723284) (lf 5839052823) (lf 5839052823)) (node (lf 8658002029) (lf 82472901722126) (lf 8658002029) (lf 8658002029))) (node (node (lf 1286173) (lf 963869282075574307) (lf 1286173) (lf 1286173)) (node (lf 2056371) (lf 7896071249239915102252) (lf 2056371) (lf 2056371)) (node (lf 14832804045) (lf 17180917787) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 114361021104176) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 548869) (lf 3473695) (lf 140749300564016) (lf 548869)) (node (lf 103914386137229) (lf 12080930868) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548349) (lf 7896107278036934131756) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 792723704772952100) (lf 794719) (lf 794719))) (node (node (lf 1122313) (lf 3424597) (lf 936839987327336486) (lf 1122313)) (node (lf 22542605918217) (lf 1008923977362178134) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 7896161332227578953792) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 127553751547972) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171595) (lf 3539327) (lf 1171595) (lf 1171595)) (node (lf 8707655931444491223180) (lf 6346436651858344083484) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 990906280989769868) (lf 1153059502443986952) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114718443) (lf 738665109437841416) (lf 17114718443) (lf 17114718443))) (node (node (lf 7822230220957683957892) (lf 10603749406) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 846776247694688404) (lf 9371954882630858309662) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 65426780905495) (lf 1130512368053829652) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711431637323710524) (lf 108861181181966) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1335431) (lf 3391789) (lf 16509747268) (lf 1335431)) (node (lf 8191210140077751713934) (lf 13087719478) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12684992669) (lf 100067638165556) (lf 12684992669) (lf 12684992669)) (node (lf 8657838175) (lf 1130500274633703462) (lf 8657838175) (lf 8657838175))) (node (node (lf 92919001325701) (lf 3490145) (lf 134148203774008) (lf 92919001325701)) (node (lf 57727649128457) (lf 6198808653873847435288) (lf 57727649128457) (lf 57727649128457)) (node (lf 40136939708425) (lf 116561923440716) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 1062958374113345606) (lf 15638257863) (lf 15638257863))) (node (node (lf 114358739894408) (lf 954852741401444376) (lf 114358739894408) (lf 114358739894408)) (node (lf 1071953479747289230) (lf 9371756723147742019612) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 12322920488879407054862) (lf 85221546950668) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443662549) (lf 8560081958509419560968) (lf 16443662549) (lf 16443662549))) (node (node (lf 100615985504407) (lf 954855490918711336) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407757334) (lf 7084369471799921393704) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510272585) (lf 1130494776001740822) (lf 6510272585) (lf 6510272585)) (node (lf 70927023611969) (lf 114359142055956) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483200005) (lf 3277113) (lf 135255500439656) (lf 2483200005)) (node (lf 95119098552453) (lf 918844288233209928) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564831) (lf 116560312827956) (lf 1564831) (lf 1564831)) (node (lf 843843) (lf 1130538757541249062) (lf 843843) (lf 843843))) (node (node (lf 7453250302387237781643) (lf 3195245) (lf 1153035862406725700) (lf 7453250302387237781643)) (node (lf 1044931881915941000) (lf 7895981166252251250712) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7047028745) (lf 698136016694919176) (lf 7047028745) (lf 7047028745)) (node (lf 15638257833) (lf 1071984265065775208) (lf 15638257833) (lf 15638257833))) (node (node (lf 15944596496403) (lf 878294296783290396) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953460909) (lf 123155772080156) (lf 12953460909) (lf 12953460909)) (node (lf 14430150867) (lf 16845488142) (lf 14430150867) (lf 14430150867)) (node (lf 13798732086116386258998) (lf 9002902895471056437256) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 7896026205551489900678) (lf 864785690951942188) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953558553) (lf 9371846801737359360040) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810635) (lf 11007123492) (lf 1810635) (lf 1810635)) (node (lf 3449251) (lf 1098960780235571222) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617368583) (lf 3342661) (lf 792723698129174564) (lf 2617368583)) (node (lf 10846928731713944436742) (lf 13691543628) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 140750441906352) (lf 9371864823832450269238) (lf 140750441906352) (lf 140750441906352)) (node (lf 1990819) (lf 16844881976) (lf 1990819) (lf 1990819))) (node (node (lf 10537246853) (lf 3449251) (lf 10537246853) (lf 10537246853)) (node (lf 59926403964941) (lf 7896125281440327368728) (lf 59926403964941) (lf 59926403964941)) (node (lf 1053954476615417994) (lf 85221278515208) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315742765) (lf 8707538817509052563464) (lf 7315742765) (lf 7315742765))) (node (node (lf 117108525670547) (lf 1144021518205829148) (lf 117108525670547) (lf 117108525670547)) (node (lf 64324987412517) (lf 8264961087021922041886) (lf 64324987412517) (lf 64324987412517)) (node (lf 120960574963860) (lf 1130537656418992142) (lf 120960574963860) (lf 120960574963860)) (node (lf 16577896681) (lf 135249326424076) (lf 16577896681) (lf 16577896681))) (node (node (lf 84122707067016) (lf 1144008871808360492) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564861) (lf 7896017206044386557996) (lf 1564861) (lf 1564861)) (node (lf 794717) (lf 15570526312) (lf 794717) (lf 794717)) (node (lf 3195157) (lf 96768163708966) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 15570108472) (lf 155659)) (node (lf 990895282651873420) (lf 1144021519816441908) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 532541) (lf 112161729380396) (lf 532541) (lf 532541)) (node (lf 8523604055) (lf 90170355908644) (lf 8523604055) (lf 8523604055))) (node (node (lf 9740205152082650513412) (lf 3277145) (lf 1153012772662345766) (lf 9740205152082650513412)) (node (lf 57727649128487) (lf 1144031964036055126) (lf 57727649128487) (lf 57727649128487)) (node (lf 98531217821732469624815622) (lf 117660629778496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 130852286480452) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671480967) (lf 774708756306296856) (lf 10671480967) (lf 10671480967)) (node (lf 11879669927) (lf 7822176177757792567324) (lf 11879669927) (lf 11879669927)) (node (lf 1062970472298815628) (lf 1130484879725854732) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 7986913395) (lf 9002749773083725561864) (lf 7986913395) (lf 7986913395))) (node (node (lf 17044108140551) (lf 878296496611885096) (lf 17044108140551) (lf 17044108140551)) (node (lf 1098981675319459988) (lf 7379472340983537303592) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804653068487) (lf 1130531059751780372) (lf 135804653068487) (lf 135804653068487)) (node (lf 14093889002892771967038) (lf 135249460641806) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 1597579) (lf 3309873) (lf 129755660517446) (lf 1597579)) (node (lf 417827) (lf 900825483422752832) (lf 417827) (lf 417827)) (node (lf 4362592287) (lf 7896071253637961613364) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474257) (lf 137999849914406) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13490135177) (lf 3195235) (lf 1153030364848504888) (lf 13490135177)) (node (lf 128104447402149) (lf 7526974227183351070744) (lf 128104447402149) (lf 128104447402149)) (node (lf 7047028807) (lf 123158993305676) (lf 7047028807) (lf 7047028807)) (node (lf 16040911015) (lf 1130537660177088582) (lf 16040911015) (lf 16040911015))) (node (node (lf 114361021595784) (lf 963877532842246168) (lf 114361021595784) (lf 114361021595784)) (node (lf 1450033) (lf 7527136358968959959068) (lf 1450033) (lf 1450033)) (node (lf 6510223437) (lf 936833944040112140) (lf 6510223437) (lf 6510223437)) (node (lf 16443547829) (lf 1062924286098341896) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782161559) (lf 1008913530189774888) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 8264961092519480180776) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510256153) (lf 137998776172566) (lf 6510256153) (lf 6510256153)) (node (lf 141304358772929) (lf 140747421515796) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 135255768875116) (lf 10000343173)) (node (lf 125905424130181) (lf 963880284506996808) (lf 125905424130181) (lf 125905424130181)) (node (lf 70922862534705) (lf 123157382692916) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925349) (lf 138000521003056) (lf 1925349) (lf 1925349))) (node (node (lf 42333143932933) (lf 3285391) (lf 8560226107782356140102) (lf 42333143932933)) (node (lf 10994736873683535806474) (lf 7822230218754297856024) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107132035209) (lf 698140414741495816) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 1071986464089030764) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 29139004497941) (lf 878300893853155356) (lf 29139004497941) (lf 29139004497941)) (node (lf 7717953587) (lf 7527028273677414498334) (lf 7717953587) (lf 7717953587)) (node (lf 14430134419) (lf 85221681070094) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 8707908112678497615880) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910037) (lf 918828887084204067) (lf 1677910037) (lf 1677910037)) (node (lf 31339638497305) (lf 8265096200508301541416) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827019) (lf 11812429872) (lf 1827019) (lf 1827019)) (node (lf 3178761) (lf 9445669796933746163734) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 1098968476816965668) (lf 4765048839)) (node (lf 10847144912192639614982) (lf 1144026463994478659) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 680003) (lf 117659958689846) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 138002668585016) (lf 7852597349) (lf 7852597349))) (node (node (lf 13758603405) (lf 3391869) (lf 13758603405) (lf 13758603405)) (node (lf 59926403915789) (lf 116558433779736) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 936833943771676680) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 96766150443016) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117108525703317) (lf 878301993499017246) (lf 117108525703317) (lf 117108525703317)) (node (lf 64325255864341) (lf 105563719991326) (lf 64325255864341) (lf 64325255864341)) (node (lf 134155184283796) (lf 16845537300) (lf 134155184283796) (lf 134155184283796)) (node (lf 17181884660) (lf 747674508521160716) (lf 17181884660) (lf 17181884660))) (node (node (lf 237595) (lf 864790088998453300) (lf 237595) (lf 237595)) (node (lf 2056381) (lf 7527091331768779194412) (lf 2056381) (lf 2056381)) (node (lf 6241820701) (lf 15973179502) (lf 6241820701) (lf 6241820701)) (node (lf 3277079) (lf 127554489745446) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 16509747256) (lf 77978150488493595035746308)) (node (lf 10551960965571011592206) (lf 918834384642531382) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 9371900847131911159852) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 1044925283906158628) (lf 8523603999) (lf 8523603999))) (node (node (lf 10268778631) (lf 3391835) (lf 891809487940681776) (lf 10268778631)) (node (lf 31339370061861) (lf 15033720928) (lf 31339370061861) (lf 31339370061861)) (node (lf 963880284776317062) (lf 112163608428616) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986864231) (lf 135250333057092) (lf 7986864231) (lf 7986864231))) (node (node (lf 11879440521) (lf 819738699561877528) (lf 11879440521) (lf 11879440521)) (node (lf 16040583345) (lf 9371702679952213475356) (lf 16040583345) (lf 16040583345)) (node (lf 7449747471) (lf 738675560435449868) (lf 7449747471) (lf 7449747471)) (node (lf 16577880275) (lf 747672309497905160) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650327059) (lf 878300894658461736) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424767508519) (lf 94569274638376) (lf 65424767508519) (lf 65424767508519)) (node (lf 999917328870719638) (lf 1098963531162615828) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445881521099734106334) (lf 1152999578522910734) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1089541) (lf 3391797) (lf 140750776959046) (lf 1089541)) (node (lf 1466531) (lf 963875879145463872) (lf 1466531) (lf 1466531)) (node (lf 8523341855) (lf 7822320306140008218676) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214564942032) (lf 1044926383417786406) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1138699) (lf 3342691) (lf 1062977062656868408) (lf 1138699)) (node (lf 97318121808009) (lf 7822131139562495524888) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874309) (lf 123159530176596) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1130531063778312272) (lf 1908841) (lf 1908841))) (node (node (lf 5570224147) (lf 10939990040) (lf 5570224147) (lf 5570224147)) (node (lf 167130062790696) (lf 9371810766343270563868) (lf 167130062790696) (lf 167130062790696)) (node (lf 123709085556937) (lf 1130533258238197772) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826975260727) (lf 936823494653018120) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 100615985488007) (lf 13087604776) (lf 100615985488007) (lf 100615985488007)) (node (lf 1107989974220161174) (lf 7896071247040891846696) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1549285556453179416) (lf 1130517865746268182) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3187075) (lf 108861718052886) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3506497) (lf 135256305746036) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 1144024264971190339) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806492703664705601584) (lf 7896071254737473241142) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1925351) (lf 1044931880975925296) (lf 1925351) (lf 1925351))) (node (node (lf 9887797121270128132100) (lf 3277173) (lf 8707908146763358076998) (lf 9887797121270128132100)) (node (lf 1400971) (lf 7822239225953552613400) (lf 1400971) (lf 1400971)) (node (lf 1044949476249747592) (lf 738675560167014408) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449976939) (lf 1108016360619688046) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004465157) (lf 918820090991370268) (lf 29139004465157) (lf 29139004465157)) (node (lf 12148170899) (lf 94568603549726) (lf 12148170899) (lf 12148170899)) (node (lf 5704933397) (lf 891797947900542990) (lf 5704933397) (lf 5704933397)) (node (lf 17114783927) (lf 96766418878476) (lf 17114783927) (lf 17114783927))) (node (node (lf 31337759285257) (lf 963864884029186092) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511056563710483300376) (lf 9371909852132142661672) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 2056403) (lf 2056248) (lf 2056403) (lf 2056403)) (node (lf 3293449) (lf 108862657576996) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3490125) (lf 1153011673150816292) (lf 13355786375)) (node (lf 100616656707719) (lf 1008922877850550356) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412161093) (lf 7527172407557188288576) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 130852286480440) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552835717) (lf 3506557) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 6198817663272125448220) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947140) (lf 1130533257969762312) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307833233580) (lf 114358336749576) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 99516339626117) (lf 918821190502998046) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593337364) (lf 7822338308443889827870) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839151127) (lf 1130494775867523092) (lf 5839151127) (lf 5839151127)) (node (lf 2089211) (lf 1098955282677432332) (lf 2089211) (lf 2089211))) (node (node (lf 1302683) (lf 918833290969448500) (lf 1302683) (lf 1302683)) (node (lf 2056383) (lf 7379562415175108132908) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 16509747227) (lf 15101305045) (lf 15101305045)) (node (lf 3391773) (lf 11811618864) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 15570108484) (lf 1335429)) (node (lf 855771350710796430) (lf 963870381587324982) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559213) (lf 7084369478396991160372) (lf 12953559213) (lf 12953559213)) (node (lf 17114587351) (lf 1098968479434702884) (lf 17114587351) (lf 17114587351))) (node (node (lf 110511187370119) (lf 3539291) (lf 9002902917461288992816) (lf 110511187370119)) (node (lf 57728185999397) (lf 1144037463741677664) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 123158724870216) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 936857584546742342) (lf 7986798631) (lf 7986798631))) (node (node (lf 14026907785) (lf 900809545872900120) (lf 14026907785) (lf 14026907785)) (node (lf 16040386703) (lf 7084360458003596869660) (lf 16040386703) (lf 16040386703)) (node (lf 6375923727) (lf 792718755963994124) (lf 6375923727) (lf 6375923727)) (node (lf 7852679221) (lf 8707610875103090622472) (lf 7852679221) (lf 7852679221))) (node (node (lf 87421443301523) (lf 864783498371137576) (lf 87421443301523) (lf 87421443301523)) (node (lf 93694038668630720082395158) (lf 7896017203845363302440) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 16845553686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9408965512754617893054) (lf 96766955749396) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 135253889826896) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 12885450816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114341567) (lf 7822338320538517733428) (lf 17114341567) (lf 17114341567)) (node (lf 942181) (lf 1071947981182058534) (lf 942181) (lf 942181))) (node (node (lf 80396297311661228071944203) (lf 3260777) (lf 936857579513495620) (lf 80396297311661228071944203)) (node (lf 792726454291169416) (lf 8264898033328603856920) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 57729259970569) (lf 139652339056726) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282128667113555558440) (lf 1130537660848177232) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013723795) (lf 1143997876692082712) (lf 12013723795) (lf 12013723795)) (node (lf 12953460905) (lf 7896161312436369653788) (lf 12953460905) (lf 12953460905)) (node (lf 123159329734856) (lf 1130538755796418572) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826975031351) (lf 1152996279988027400) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6715326495144419672198) (lf 810742501865848876) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558581) (lf 7527172394363048755240) (lf 35737953558581) (lf 35737953558581)) (node (lf 761931) (lf 1071941933532561430) (lf 761931) (lf 761931)) (node (lf 3285391) (lf 7305658333195195957270) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 3195205) (lf 8560036937906308562980) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 954875284275494988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151792) (lf 109963377180726) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990891) (lf 1071953478740197424) (lf 1990891) (lf 1990891))) (node (node (lf 13758472331) (lf 3252619) (lf 13758472331) (lf 13758472331)) (node (lf 26941055131685) (lf 7822284261949826400280) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167996939) (lf 792718755695558664) (lf 5167996939) (lf 5167996939)) (node (lf 16040943819) (lf 81372987424776) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321931657363) (lf 1008913529384468508) (lf 86321931657363) (lf 86321931657363)) (node (lf 16308920467) (lf 8264952079822667284510) (lf 16308920467) (lf 16308920467)) (node (lf 7852433429) (lf 1130531059349127182) (lf 7852433429) (lf 7852433429)) (node (lf 140204310421687) (lf 114358605185036) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10330428896601853558792) (lf 11544059948) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516139) (lf 7084360466799689891884) (lf 516139) (lf 516139)) (node (lf 9224371956932425629850) (lf 13288824902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244301) (lf 130852890460196) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3244369) (lf 9445795905419894161444) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 14228676692) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926090784102505085681668) (lf 7822338327135587500096) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 108862053597252) (lf 6778560549) (lf 6778560549))) (node (node (lf 2080497675) (lf 3408255) (lf 2080497675) (lf 2080497675)) (node (lf 130304812884133) (lf 7379409283991684235292) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939107644646129676) (lf 1130537656016338952) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307430383788) (lf 134149546344456) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 6641530511650192507012) (lf 963857187447791646) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322573461) (lf 8265105202209998159902) (lf 134702322573461) (lf 134702322573461)) (node (lf 7986667543) (lf 137998641856532) (lf 7986667543) (lf 7986667543)) (node (lf 7852630109) (lf 9445408583757311688718) (lf 7852630109) (lf 7852630109))) (node (node (lf 10478020865789331144716) (lf 963869282075697204) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1400987) (lf 105564659515436) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 17181139072) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 127555160834096) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 557112) (lf 90119)) (node (lf 846763051944411276) (lf 12080144436) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575925) (lf 109962706092076) (lf 4362575925) (lf 4362575925)) (node (lf 8523620447) (lf 1130500274499485732) (lf 8523620447) (lf 8523620447))) (node (node (lf 40134926082057) (lf 3424599) (lf 1044926379994841126) (lf 40134926082057)) (node (lf 57727112241189) (lf 14362632278) (lf 57727112241189) (lf 57727112241189)) (node (lf 5839069255) (lf 8265096213702441074752) (lf 5839069255) (lf 5839069255)) (node (lf 15906676901) (lf 138004279394372) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671480967) (lf 734172511369134104) (lf 10671480967) (lf 10671480967)) (node (lf 8707709976289488486540) (lf 6641584557038233780252) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027697804) (lf 698136016963354636) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114718439) (lf 738665110243147784) (lf 17114718439) (lf 17114718439))) (node (node (lf 7822230220957885309060) (lf 1144003926154002462) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1098981675319574692) (lf 139648580960286) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103367511432038389123694614) (lf 936833944576983060) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089087) (lf 114358739402766) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597575) (lf 3457325) (lf 17180917828) (lf 1597575)) (node (lf 303139) (lf 1144014371850010678) (lf 303139) (lf 303139)) (node (lf 864795044384964764) (lf 9371765743541136310324) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 8657838161) (lf 91269867438118) (lf 8657838161) (lf 8657838161))) (node (node (lf 110511187370117) (lf 3514795) (lf 140746078847032) (lf 110511187370117)) (node (lf 57728185999369) (lf 6641530511643681980440) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436416071) (lf 9371900864724097204300) (lf 5436416071) (lf 5436416071)) (node (lf 15638257831) (lf 1130533262130511942) (lf 15638257831) (lf 15638257831))) (node (node (lf 936845489046913160) (lf 954846689523949592) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1071961176731369614) (lf 7084369465202851627036) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 12322920488879004368910) (lf 137998105083916) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16443662517) (lf 74771354550280) (lf 16443662517) (lf 16443662517))) (node (node (lf 118208171548823) (lf 954870334661230632) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730988573316399126) (lf 7379517376979811090472) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510272537) (lf 792718756635082774) (lf 6510272537) (lf 6510272537)) (node (lf 8657838145) (lf 129752305074196) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 140753058660456) (lf 4630683653)) (node (lf 125905692598437) (lf 954873083104755784) (lf 125905692598437) (lf 125905692598437)) (node (lf 2089151) (lf 9371900851529957670964) (lf 2089151) (lf 2089151)) (node (lf 942147) (lf 96767425577008) (lf 942147) (lf 942147))) (node (node (lf 1155085) (lf 3244397) (lf 1062977062656868420) (lf 1155085)) (node (lf 1400875) (lf 94568200896536) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 1130481580922486792) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608430249) (lf 1130534363923857512) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 29139004465171) (lf 774708756574732316) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460905) (lf 139648446742556) (lf 12953460905) (lf 12953460905)) (node (lf 16309199059) (lf 738675560569667598) (lf 16309199059) (lf 16309199059)) (node (lf 13798700558169410289718) (lf 9445624753240890982408) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7896026205551422750854) (lf 900814494413422636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772715033) (lf 7822338313941447966760) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056413) (lf 16845668388) (lf 2056413) (lf 2056413)) (node (lf 3482023) (lf 1107967979624529942) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764852231) (lf 3162439) (lf 90164517339172) (lf 4764852231)) (node (lf 10847144912192706764834) (lf 13690830915) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 565315) (lf 7896161326730020814902) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 108862053597240) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11610988677) (lf 3187075) (lf 11610988677) (lf 11610988677)) (node (lf 26941055082509) (lf 112160387203096) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 137997836648456) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 9445408580458776805384) (lf 7315693645) (lf 7315693645))) (node (node (lf 117110136283283) (lf 774708756708950046) (lf 117110136283283) (lf 117110136283283)) (node (lf 64324987412501) (lf 100066161770526) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364884) (lf 1107970730014720014) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249001705) (lf 140746884644876) (lf 17249001705) (lf 17249001705))) (node (node (lf 10268885128) (lf 819754099167117364) (lf 10268885128) (lf 10268885128)) (node (lf 1548467) (lf 98967589650476) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 16846225512) (lf 6510321693) (lf 6510321693)) (node (lf 3277077) (lf 11140530214) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286731) (lf 3227941) (lf 15838576696) (lf 286731)) (node (lf 8117414155484147122316) (lf 864791194952532022) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 9371864818334892130348) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 137999715696676) (lf 6376054815) (lf 6376054815))) (node (node (lf 79791760605869319544422404) (lf 3293529) (lf 1153012772662444070) (lf 79791760605869319544422404)) (node (lf 31338833174537) (lf 1144031961552699459) (lf 31338833174537) (lf 31338833174537)) (node (lf 127008023060679) (lf 123158187999296) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 138004682096708) (lf 7986815079) (lf 7986815079))) (node (node (lf 9597722761) (lf 810737553325326360) (lf 9597722761) (lf 9597722761)) (node (lf 12819243175) (lf 7895963154052764991516) (lf 12819243175) (lf 12819243175)) (node (lf 7449747531) (lf 698140415009931276) (lf 7449747531) (lf 7449747531)) (node (lf 7986896979) (lf 9445471630853560107016) (lf 7986896979) (lf 7986896979))) (node (node (lf 30238650343447) (lf 810740295393411107) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 7527046293573482151976) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 1130533258775068692) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093884494345342271550) (lf 140747018862606) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1335443) (lf 3326257) (lf 130855172161606) (lf 1335443)) (node (lf 1351843) (lf 900827140743299136) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 8265006135112823734324) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564942032) (lf 891803996086911014) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13490266249) (lf 3228003) (lf 1062963868517138488) (lf 13490266249)) (node (lf 97318121824393) (lf 7822122132363240767512) (lf 97318121824393) (lf 97318121824393)) (node (lf 4899528713) (lf 139651667968076) (lf 4899528713) (lf 4899528713)) (node (lf 16577781959) (lf 1130538759688732742) (lf 16577781959) (lf 16577781959))) (node (node (lf 1204243) (lf 1008895936929988632) (lf 1204243) (lf 1204243)) (node (lf 35737416605737) (lf 7822284264148849655836) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510223433) (lf 1044920335097200652) (lf 6510223433) (lf 6510223433)) (node (lf 16443416757) (lf 1098953083654176776) (lf 16443416757) (lf 16443416757))) (node (node (lf 100615985488019) (lf 11274616867) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 100066832859176) (lf 135801968320663) (lf 135801968320663)) (node (lf 5704851481) (lf 891797948437413910) (lf 5704851481) (lf 5704851481)) (node (lf 17248821441) (lf 91269531746326) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 140753327095916) (lf 11074084997)) (node (lf 99517413499013) (lf 1008916280780783688) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806208975238779568176) (lf 9371954894725486215220) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 891809493645049904) (lf 1990885) (lf 1990885))) (node (node (lf 42334217805837) (lf 3482023) (lf 8707800060372300988486) (lf 42334217805837)) (node (lf 1417387) (lf 98966247473176) (lf 1417387) (lf 1417387)) (node (lf 127557309112518) (lf 1130485978969063432) (lf 127557309112518) (lf 127557309112518)) (node (lf 15638012073) (lf 1130534364192292972) (lf 15638012073) (lf 15638012073))) (node (node (lf 46731190542357) (lf 819744752848519196) (lf 46731190542357) (lf 46731190542357)) (node (lf 7717969971) (lf 8264898036627138740254) (lf 7717969971) (lf 7717969971)) (node (lf 1744981) (lf 137998239203342) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 9003074032256896827400) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301641) (lf 918828892922937388) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953443865) (lf 116559507521576) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056415) (lf 16845766704) (lf 2056415) (lf 2056415)) (node (lf 3211529) (lf 91270471270436) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3342663) (lf 1153011673150717988) (lf 9597689991)) (node (lf 12282306727) (lf 1144026468625399884) (lf 12282306727) (lf 12282306727)) (node (lf 1630403) (lf 9371909859828724056118) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 127553751547960) (lf 7047258181) (lf 7047258181))) (node (node (lf 13758734477) (lf 3416479) (lf 13758734477) (lf 13758734477)) (node (lf 90673421238059478307651620) (lf 117657945423896) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 1044920334828765192) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 9127264264) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516071190661) (lf 864777994370547742) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987297813) (lf 7822320294045380313118) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 738675560972320788) (lf 1761367) (lf 1761367)) (node (lf 16510779624) (lf 8707610877302113878028) (lf 16510779624) (lf 16510779624))) (node (node (lf 253979) (lf 900818892459933748) (lf 253979) (lf 253979)) (node (lf 1564851) (lf 7822239236948668891180) (lf 1564851) (lf 1564851)) (node (lf 761933) (lf 16846274670) (lf 761933) (lf 761933)) (node (lf 3326231) (lf 129753513033766) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 17180917816) (lf 1106053)) (node (lf 10551960982613777399830) (lf 954863187500105782) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 499757) (lf 117659287601196) (lf 499757) (lf 499757)) (node (lf 15101321431) (lf 1062939682415673380) (lf 15101321431) (lf 15101321431))) (node (node (lf 11342520455) (lf 3440987) (lf 1044931877552980016) (lf 11342520455)) (node (lf 26940786647049) (lf 15033172035) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035937878814244998) (lf 116561655005256) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927751) (lf 138005219033156) (lf 7449927751) (lf 7449927751))) (node (node (lf 14026924169) (lf 864774695634100248) (lf 14026924169) (lf 14026924169)) (node (lf 16040468623) (lf 7527046286976412385308) (lf 16040468623) (lf 16040468623)) (node (lf 5033746447) (lf 1130493675819008012) (lf 5033746447) (lf 5033746447)) (node (lf 9224480056519836713138) (lf 7305658325498614562824) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47830836371475) (lf 819747494782369827) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424767508503) (lf 6715425583125804515368) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553951382) (lf 1130537656821645332) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445881521099734106302) (lf 9445624756539425865742) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 872488965) (lf 3424565) (lf 127557308317776) (lf 872488965)) (node (lf 1351717) (lf 1008911880586788928) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 7896107282434980642868) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668560) (lf 1130531060959739942) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1006739467) (lf 3178857) (lf 1099008059235991608) (lf 1006739467)) (node (lf 128104984289445) (lf 86871619387416) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120437257) (lf 139652204838996) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621353597059760200) (lf 1062963871671484496) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10134659219) (lf 10201096216) (lf 10134659219) (lf 10134659219)) (node (lf 11879686313) (lf 109961632350236) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 1071941932861472780) (lf 14027432137) (lf 14027432137)) (node (lf 65428660084791) (lf 1044909887320522760) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 118208171532423) (lf 1144006675268616232) (lf 118208171532423) (lf 118208171532423)) (node (lf 1107986125593821334) (lf 8265006128515753967656) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1549291054145536024) (lf 1044920335768289302) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3195139) (lf 114359276273686) (lf 3195139) (lf 3195139)))) (node (node (node (lf 738671712145571973) (lf 3522881) (lf 140753998184566) (lf 738671712145571973)) (node (lf 8412526040113757855906) (lf 1144024269602144328) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806492703664705568816) (lf 8265006136212335362102) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1990887) (lf 1130531061630828592) (lf 1990887) (lf 1990887))) (node (node (lf 9887797121271134789636) (lf 3162487) (lf 9445795924111591833670) (lf 9887797121271134789636)) (node (lf 1925291) (lf 7896026202248525037592) (lf 1925291) (lf 1925291)) (node (lf 127557309112456) (lf 1130493675550572552) (lf 127557309112456) (lf 127557309112456)) (node (lf 16040960235) (lf 1130538762775740532) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801187861) (lf 954852741669879836) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308936883) (lf 6715425577628246376478) (lf 16308936883) (lf 16308936883)) (node (lf 46734814781461) (lf 1130512367651176462) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 9395699724) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677893641) (lf 1008900885470511148) (lf 1677893641) (lf 1677893641)) (node (lf 516157) (lf 123156577386536) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 557083) (lf 1728667) (lf 1728667)) (node (lf 3326217) (lf 114360215797796) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134610055) (lf 3359055) (lf 9002902910864219226148) (lf 10134610055)) (node (lf 12282290311) (lf 14227767331) (lf 12282290311) (lf 12282290311)) (node (lf 55531042086981) (lf 7822320312737077985344) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693605) (lf 138004682096696) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552966797) (lf 3539325) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577765) (lf 6641539521041959993372) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344237589254090412032012) (lf 1071941932593037320) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1067481769849749676) (lf 127552476479496) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108525670533) (lf 954852741804097566) (lf 117108525670533) (lf 117108525670533)) (node (lf 93091568025198314593222676) (lf 112160789856286) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6376054807) (lf 792718756500865044) (lf 6376054807) (lf 6376054807)) (node (lf 2056435) (lf 1152998479011184652) (lf 2056435) (lf 2056435))) (node (node (lf 1269907) (lf 954862087988478004) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 7527136367765052981292) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 16510050422) (lf 15101305037) (lf 15101305037)) (node (lf 3440925) (lf 11811717168) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 15838576708) (lf 1597573)) (node (lf 999886538786652302) (lf 1008913531129298998) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559197) (lf 7527091336166825705524) (lf 12953559197) (lf 12953559197)) (node (lf 14967038111) (lf 1130537657895387172) (lf 14967038111) (lf 14967038111))) (node (node (lf 10268778629) (lf 3318163) (lf 9445624775231123537968) (lf 10268778629)) (node (lf 57727112224777) (lf 17046986878) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 9371954905720602493000) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 1130517868967493702) (lf 6912794663) (lf 6912794663))) (node (node (lf 14027202701) (lf 900803493190197272) (lf 14027202701) (lf 14027202701)) (node (lf 16040583311) (lf 7822230220953321111580) (lf 16040583311) (lf 16040583311)) (node (lf 7449665551) (lf 1130500272888872972) (lf 7449665551) (lf 7449665551)) (node (lf 7852564533) (lf 9002758780282980319240) (lf 7852564533) (lf 7852564533))) (node (node (lf 100615582834835) (lf 900812295390167080) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855654) (lf 8264952085320225423400) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510272597) (lf 738675561106538518) (lf 6510272597) (lf 6510272597)) (node (lf 2105473) (lf 9932570644) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409392645) (lf 3506487) (lf 140751448047696) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 13087801408) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564855) (lf 7896125296833490157620) (lf 1564855) (lf 1564855)) (node (lf 827459) (lf 1098969578946330662) (lf 827459) (lf 827459))) (node (node (lf 9597722763) (lf 3309929) (lf 1062958370958917700) (lf 9597722763)) (node (lf 1044931881915957412) (lf 92369177608216) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7047094345) (lf 139653010145376) (lf 7047094345) (lf 7047094345)) (node (lf 1621353597059530792) (lf 1130538760359821392) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 14161207443) (lf 1144021517937393688) (lf 14161207443) (lf 14161207443)) (node (lf 1450153) (lf 116558702215196) (lf 1450153) (lf 1450153)) (node (lf 1728595) (lf 698139315632504846) (lf 1728595) (lf 1728595)) (node (lf 65427854778423) (lf 7674737322161552801800) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 7895918115861830975622) (lf 819749701120606252) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772813353) (lf 7822320299542938452008) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765570287955020955674) (lf 1130534358420930582) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3293443) (lf 792716001547780118) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 8707610890496253411364) (lf 2617319431)) (node (lf 1368103) (lf 963882476215304259) (lf 1368103) (lf 1368103)) (node (lf 140750441922748) (lf 7822338321638029361206) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925315) (lf 1130534360165761072) (lf 1925315) (lf 1925315))) (node (node (lf 95118293049483) (lf 3277175) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941055131661) (lf 105563317338136) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772262603) (lf 1130500272620437512) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 82472499068936) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190675) (lf 10940022812) (lf 99516071190675) (lf 99516071190675)) (node (lf 8929043885775664726162) (lf 98966650126366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 1130533258372415502) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310192311) (lf 127552744914956) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84122774184073) (lf 11543273516) (lf 84122774184073) (lf 84122774184073)) (node (lf 516123) (lf 7379508371979579588652) (lf 516123) (lf 516123)) (node (lf 1810525) (lf 16845946950) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 134151425392676) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355901063) (lf 3293523) (lf 792724797640802342) (lf 13355901063)) (node (lf 1384489) (lf 1144030864524427348) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 7896125303430559924288) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 138001997414468) (lf 15906709733) (lf 15906709733))) (node (node (lf 2080497671) (lf 3441023) (lf 2080497671) (lf 2080497671)) (node (lf 130303739076749) (lf 7822131141761518780444) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 1107970729612066824) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 135249057988616) (lf 1957999) (lf 1957999))) (node (node (lf 7822122132367603810436) (lf 1008893184392323102) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103915996881045) (lf 117658348077086) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426781003847) (lf 85222083821588) (lf 65426781003847) (lf 65426781003847)) (node (lf 1711438234930479164) (lf 90169483231246) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 10478164998020038606868) (lf 1008905283517022260) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056363) (lf 9371810775139363586092) (lf 2056363) (lf 2056363)) (node (lf 14832738461) (lf 17181925504) (lf 14832738461) (lf 14832738461)) (node (lf 3359007) (lf 129754184122416) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p39646 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x493e31082209183230440f5231902e48c2926c89f1039492e4369245a48a1ada924c5cd0a05491e33586bca48b227c45f5243a3b222da920c4670cf21564240459b8d9e13522ccc5990b96166a389c0810e2548fe2a28596a47b156c240523b80ba066c001808ea4730e6c91848c1909a230435c45858d3616142465237a42e018445f87d5811e0ee644f87d4876f0edc1f783b8808b089c0225231845248c23f1c8dd0fc548d600b81bea46708a4147826923e2023a918c69300d209aa249c46f092548be114813103960e4c135819b10361fb646687ec871b01ec24b438b871a0f9c1c5522d83de181c21a878b21de085a915c5f52453185c318515d81024572913c1a70c3e165a912c16d0bfa159a911c5350df148863d387a317b1487e2e385c108861e620e2c1db03ae3e7a0e0c1c5004607028d9c7552365487676e8efd06de3ba290dc22f00a6095290cd2191f3e074c7cc521983b207347d946fd826e05f237cc5f50c61193637e864d0df1209e4678826a42f1a4435e5215887e0ec2909c137037d484642688c0847b089c02082ed0479483e09b8182a41b05e41c4413f83ea04fc2ee46398f5e18de31c85c10c6d482e1d0920991fe20f6472883c841b07cc10652078c3618c22a3c5470e2d234e47488d2a40b1e44384520384660b440195201872a09aa8ffc43908b547f60128666a3f711a4036848ca3f3204446ac8cd11a947de1a98402a3eb0fac1fe8300a3e708c43568666a3e343f43e651ef811a203640691ed91d21f3a8f5c8bb1057237441551e98d7609a48f3d0fd116d4796046886790ce239c3e651e39cf20da46cb51e191e2221647288848e2b199c3bb87150bb9477e113914f04814776205845288ff119c23f51db901647664738866a3af475c8ec8fed05023f628ecc299051a3f3a8ebcfd11ffa0a1c7f251d5829e3e828e9c5c90bb614128e8c395174d473e113823ca39b119c33784b508fd035e06b87dd101d01161b48671008a08fa8e5c66f09721af240bc3d1102e239c42051c9826e05fa8e3c4db0bc613da8e2c62108921e6a880c4412201470e2fd8504a3831dd430e875f0f311f160f78431031e085a2dec4170dd61e0a27fc62908aa22944538854844307d411044f989f216f427f47b98f8a200a232cc8f0f4632fa0c3c1ed0aba07fa0c0c1810036061a231c46507ca118a3dbc0150f721eda272c6dd09c9126e03f849aa37f1dd43a587990b961c5a8dec6290f1a46ee47c88a0a24f0ce4893449b88de1644357849aa373111c3ce51b78d060ab436851b58ce208f28d9c4430f2d46c634686bea35f0d6c20151ad8bf614228d5c72f0edd46a623784c70d4a12628d3c353076522368d088428f7b1ef444685b4a32b07cc8ca479d8eea1e72422c8cd1089469617b86f6a28f15142ee4d63a34a1af2004c0090002451a3f2c8e90fc935866b18d610bb946968d088b8a347227c431514782b6451c2da51a191d220328cfc4c7233b1a948c84ae18ab62b828cdc1390805205602a838303051f0e3e18814818b07e40625199861e0c342015197919a22328cac5dd07da083a8c9c46f092946462378496a31f1aac8c2c6b306451c4e237918486f70dec34487130e611f2e40486290f9622a28c6c3e9064d45ee01481c68fff45ec3ff518b8dfe0c9a8c4c52321f71f1c402487ba1f621ea8c3c6d70e1146163598496a3071ac413e5181827a06f28bfc5350c6145f6212820aa2f723ec450517982ee0594019517782c205c4019420b8bfa082a8bac5fb0ac945ce0b48032a2e31abc8b7c46f093545b68aa8628a2d711bc359849aa2a707cc8a95169883e11828b3c5f70a6a14128b2c41d08bd458e42f87dd91ba1f728a8c1f322a121de47d88768fcf23343f348c791ba231a8b0c5f70a09451e8a387e490731f2c41c515f91d221728aec6b304f9456e00580010cea1bb423f9159918e237442f51578fea228a3e3c7c710f520964778824a2ab23b445147c58f8a221a8a9c5ff22a3107c106514f90c6227c409514d8d9e135a8a5c5b5229321748a3c8e9111503de2ff80f6a28b20dc47287f6a287069c0f347978eea1e5a8a0c6bd227f217447488b8a27b1b5c37a513b906e239447851398d521c2289bc2cf064544d616786f1048e0c0a899c239187544c632b865d0e1144be325864d0e1144b63e488f4a257031c370911ea25323e44755127883a116a892c3bb22470fdc1955121846608d4201511f859e0c1a882c42b220944768858452a23721443fac8ef0fe944668858450a22f090c2108300827f04fc110483591de20d288ac47108e61772889c1430e32159a888c353221f0b3c2108402a21b07b42f981fea21723b44285109884605ac22c5107841a08242118182a20b0d2c1d051038be61e02880c1f5034a088287fc80b21fb239c40b48ab920a114442bc7cb10ad1ed63da88ab0c9143ee4678900a1f3026c0d481e6a1ef04dc019422383ea088a87ac5450acd23b647788eca1e7213c878c8fb0ffd43be4818807914e201a47cc8fb11f143b60638306a1d7106c22d47fb91f223ec42740f783e603dc212820c8f931f243fd50e98c0a18a2105c1f302da082a22cc1f30415115e22c83d708ad439e0f685e7081607fa872c1ef0c1210b410b50e3816207a2870c4df0a05437e1e2842b08ad437636f83fd0bb9) (ReplayFast.packedGroup 6 0x4b9298ec1d3072e15f456b531ba2be4c6645c86bea62f11243108222a62b0e3c13553138bee140a988c8bf0d7d4c3e337826aa61b457c45c91ca82cf059c0a0530b8cda1af296fc04325bd4c2633c8480802b211400a5307883e1162982c35502814c0e11886ad04fa00cc980c35902814bfe2fd92fd8aca174c28252fb8b9a18c243ec87d10bd4be640485be8d8322dc35fc6c10c761afa962d2c51fad4bde03a9192a5eb01d447452f385661a9c36852f18c420892977c4e101894bb67088e130bb9449621f9124a5d7457c23e52e989de11fa973c67f0da1479e8f392e2a5cb01943498268a5c719bc35d52e1897e3f621b1c2df06c61eea96fc4ef23994b763b987110ee14b162898fd4a5870e042b152b78cda1b0295ac43f07654ab635086d10f5244ba94cc0d900654a0622092598c36088a91bc7af08c548ce3509186a38f17e4211820ca36b13bc021866f2282473289ac7a90c6d441e1c78760a20b17e410450dd8786317247dc66b0d711f9e3f3801491df1acc24c48e98d4a126242dc1cd10b5061e2f3818691cf01bc8c848e580be48ca46fc4b1246d23760f9910691b31a4c96148cf8cd64ada466c6932569205e02f8816916b1de486e48b380b64ab2458c39511b122be02f9298914f01a4940458588d21612452c06d24b1227e11391b4913b14b48e341ff83da07fa109c1ef042508660f782188483089c120423f844e08fa100c1ed0401080e0f6820283fb07b40fe447b88ce11ea23ec46708f9120e233848291370ef4882421b83de086a10bc1ef042d08560f7821484db08a4136426584520992246c4690919099e114826691330cdc89a485989724b1205ec8590179202642c88088ffb21643fe4831914e20c243ac8a71149213645388748f8321343e0482f909a20ba3ebc84d0fad1f6644f87d88f7f227c3df486d913e21b23efc89f0fbd21ce46788729043233c410483791ca20da411c8ef10451eee47787ba909323ec424483b91f620ea44ac8cd11bd0b3646e82cc90fb237443e435191d20d423edc8e90fb51ece47387b28c9322d4324489391661922440c8b10c9121fe45786488b7f22742df484b913216fa424c8930b7d20c644d85be904722542df45439102150a3ecc87f0a850f8e42583e28f7721241f1435190620d42166c823059902f63ec80bc802b1eec00a47b38f6600523dfc7bf00291f063e08014a51707cc94552db8d56124a96cc5f9240d49c62579270871b11bc1c645478eee151a11ec6770479139623884e4808b0a7402251278872449a8dbc6a7236d05060fb81408e2f1ddc38b47958eea1e523ccc7750f311e6e3ba879a840f07cc103420983e60822107c1f3041d0976117825c84b708bc12d4257845e095a12cc22f04b11b7e3bc86de893311bc24c435f846a0d7a12ac22f04a9087e0fa821e844b07d4112421d83ea0872881c4192205460e03e9182a5471abc95151c1888647028e2c77523894b5e1fb83f107654b562a28592a5a7067401952d1820600ca959c4b924dd09ae3498229256609aa1bec37d08050c2e337886325890c1618283e906154b3e3ad876ea59b050c0f152cba48245242dc52c980ea45ba91ec4b924794b1e3579190892b11bc2b78494a58b011c91e52c3851a47a2960c075257f1aac8c852bd8dae1bca888c43f22214aee3568708a5730d840c1481f909a207a95bc2a30d7549fe148927ea48b170c2c951e9845247a2431d24510c546e630e91b8a4df011c8e5913f247946f630391bc8fdf49bc3f752b585224804959d1e70d79460e11883af230548f6233866f24794ac688d844e912f11a444b516b810245aa240c46709014abe114826aa4ff08a4349927e912f15ec2464269845209a2443c5bf110e239444b52ad8d264a62060c0c10bb94aae03d916ea55319bc953c68d0d75481636b9204a4231f5c90886ba8b1b47b404745898b1a1622952c6a5093a4642951c46f00fe164424c522f80d248ba470c6a5092f11bc03a849691b30a3c02f869d11c122b6150844d07a5004634a86d50e8e236447188e9109a22b43f786490022066a950c6a10da14a7e15d86d0918b23a44624817851e0e5440b92008fc3239c3f0529d85d619d4279927c908f23ec42383e2a5371b2c333529984520a2c1345297909a1fba94ac67f012549661c9925890bb119c0ec885ca527119c42e529188de1a942658496a2bb08c48ae48e1a4021c343a3926f103d223e3ad83b68adb077c05945698ad2170c2b6485d8ab6011c2da888b111e23a444f885d11c2120431e8746a51f1074180528d8eb61662945c5fd04114a262e985cd0b254a1e1fb8320a50b0fa4190485b808e156c09884810336216c3f4c8e70fd14a0e1cb8746a503190431d927f872609aa900c229240149f636a86eca4f7196432d8032a49b493443645898b12177293cc1ad03cd49de36b92758e1249ce3a58666a4e3018492a526f909a238a936c8e9115a192213ec23104f949ae46888d791ce235a934d1ed0115000e001819aa4cf00a407c52658452017c900c69d2401024e36b86f6812302440008092a4c7119c01e8480a4c31fd4400525f85ae100a8f6d1ed10b91d2610281848e8b1d243218744a4bb00f4920525b84521a741cd826aa4b308a434f826aa4af01448e4525588d21a6c2bc848ca4a722dc35d52518892)) (q (ReplayFast.packedGroup 6 0x536613783b6a9771d7ca5d54d782da15929cbc5e9272d535613794d3a5ae0c8aa68c1ab03cd533e42b85bea99b18643d484470f35532e2fc91088ff71fec3c55409858e5022a64c0ed0411531e0898326a98b20ec41954c382d607a2a60c72106e952fe2a68140a97b107c3cf845e8f5b17e43d694b6a97706b41da54b9886a18543c654b78c3218caa5ac4390682116aa59c16b040d52c63438258a89b050ca2650eb887243aaa57c415282a1c843fe88f7293152b620d845ea31703ec8c554ab8d0e095aa54c7550f31529ea4c912d040552962fa9416a94709bc19154a18f56118aa4fc3e907ca0f9c13783230f220ecaa4ec41f08bd526e0769152a1d70d0487554998dd617bc3c254978c321ea431945bd8bde16f2a4ac3e105ba0dcaa49c72128695246344876ea2e702ac0f3812303d204dc03b810522e5523e26d84faa91b02ac0f4548b84ee4852a44c09f0259521e38c9102a90b10bc3c5548388261c843c0548184860d541c2547f89b62122a3ec189259951ee03f81e6a8f314e42fb8630a8eb039ca3a5477859e0cec2238326a8eb036c019547386a60e22a38c5cd0a1151be3998189076d51b6228946ba2161e0aa34c5670ba61422904d2090f15519e077812ca8cb136c27a5435882650d43c05463907a200aa2dc42528b5518630c8630a8bf15240a0545d84ee0424190545b8bf24ffaa2cc0eb040e0c1c180816928af1a1c12d5165887a1eac8b25455883217cc3708782a8a705ac1c4545184860e1aa10c41d06725082a27c5450b29513638c8388a89703ac103544989b61492a23d2fb0a1151160a1838aa88705cc1c453fd8c9e4ff2a20c43708b550fe30d9100a8271114a09543d886a1e2ca1dd0ef043150e63578492a313184c0cc84872312086a43dc87b0a4150de0a681fea86b44ec1ba543387ee0c0aa18c5450ac550be0a1856490f721ec3c7542d82f21162a15c8fd0a7e208aa14c8311205509e1a09420a84b10e419354238e7a1e2aa10c43908c1507e3d79410a83b17d4a08941b8b96158aa0cc79f08c5505e30b8632a82b103c2f480cf02ae080aa09c10b24b150462fa8632a81f0d1c231540d82160c9aa05d12f2541502612f83228fe30d0423141dd8fe20772a03c4fb280b21cc3fc54038d5e125a426c84d11e950063448256a7ff03ac10647f18fea1fc2169c30105a61bca9fec65d0de54fee21b90eaa7f3015412a53f7868248da9fac1890e660ed29f9c26f06413dae06786eb1db63dac14d8f72a7e31a0c12b4fbd8bf2083278bc07f23253b8e21b845e9dc33ef4771806d00d63b82771cfbd1e2e01a47714fbd80ba017c0308fbc90cf017c257869f011e219c246537b8cfa4dea9f7c1df24254fb614a93dca29707642ad8047229612029f5c68327d3013c12c53e7852a4dea9f2d2f5099606b405952f589964bd2446d39106d622329f1c05b01114f860ea937927bf203404853dd80924e448a79240a1ef01dc87b53db827600ca9ecc69f04d14f5e8f7937aa7ab0ee4048435f82720d7a9e9c3b9117e4c2a99fc693267d4f4604683b9117e485a9e7c6190f314f3603d92bea7971a849e4c6830da14f1e01e81db0b1b163492053098abe4c2246fc03d11bd4f1634986bca7871a4c8e553c180a21d240c2912125314efe2b78492a77b00e425d935ea777014c12c53b9872609929dbc2970cf60dbc044880d047d4ae633e92b8a76b0ab412d43d5889a0f523a4c0510e914ece888827ca7630154344838304b54ebe2968af0a75b02341dc88bf25c5163e2c7916ea75719c49bd53a981224c461dc9310a74f1a44258803b273f19c49cf53a5807a023a908d211274700dc9d0c05b011944fe89f847ea73f4844046539d83b602429cdc67d26bd4e66240847f0bd215049cbc4fb10e6212a9acc2ad26b14e461b59390a72b01fc8ce53938cfa11fa9c2c6a527094e4633d823ea5d319f4974538f86a60ed2446c88d07a11a6634c8268a71b0edc1c98ba6a7171a6402f9389811a4e1e8f88268a70b131c1c653838d4a1b429c0c07301654dfe25486baa6fb13bc5de5141a28211fa9bdc04105ce473a9bcc04706d208fa9bbc06907264aba9b3c04909464d9c11f537586a610fc1da51eb866247ac35f53738b82165a9b8c64b23214dbe210911ea6db06840a0536b8572013c0399358a6d31a0c12c5367a34222e490b53658aca4d8e2e58630a6c3012433e935f06d221943e1823ea6bf156c240535d8e5e15a29adc299097219f48e7914f0901358e6b1889ea6b31a9c341935784fa096c8888258a6ab0fc4183535385ea09629a8c1cd269f225c2bd87bd8f7a21aa9a6c04f04a94d2e8d088b90d714d2603a9290a68f0e4c987534582d64d0e21193418bfe116299fc6710d794ae60248481047e153c95c51e78d26479a286c693052609a2283c5070b8a14327eec0471fb94cf634f806d267743f41345339826e4b44909489780d6225a99bc70d24821d1c44a8860a66b10dc22e533385ae199a998c6550de54cbe3b38636a65b1cbc2b151638cea02dc02182eb01aa458c23f532b8ac6060a994c4ed239945262dc914908f93f762ad847c9eff3f747bf532787d20832962c66b0d6d3f769628fdd1efd49fe034927e9fbb01d47eb851522de1aac7ee532591721ada991c8490fe54c86355916ea63f17d42b251e7a3ce) (q (ReplayFast.packedGroup 6 0x176c2e486ab2322127428588cb16a60c744e68e851c560a944164b5385d635444e6c4f31819232e1998e85054a4c449d1482d80be1c2e3499388849311345fe408985d613ac01a83eb07fa0c1c2ed85c90e1620b413f88cb00aa092428589cd16a613cc7318e2b1afe075402f80890f9a43f490087651d292d4e0f98b1717c217242eb8b5302ae15946044b539afe1b3c25d8c00939b17242ed850b03e6175c2b589cd17c22c5c60489cf8e42055c6ca49cd89e6398c7488d7f06da2f9a465c0850579230e23f88b5a3da0232416c70b05d602141f583fd060e20b4a8a8b94905b13ac1f583fd060e176c2e4805527e2142c41682eb1c4e398c14589ce905b0bac1f583f307f20a841c48b8f0ed213cc22e8e99089a2e2a385c0b9063a0214091433389e6458a05cc82d06660a846908e750b92176c27585d10bae22d41fe83f3064620b41998297054a0a842858327006a007400f83eb060e1c2c6f280b909e6546c9c28e7c8173398c17581f516a607cc58b81eb0cea4a7446480b911951c2e3858e850cea4a7427984a5105f23248d1847e8e171a5c23482eb0daa1a9c7048e630d0619d494e84f30cce230c4e6870b0f69155e14a8ce08667346466082eb07d60ff418384eb07e60c9c6f680350bb607ac0f985c903ea142c6728675253a13cc46488cb162e2d4c05cc7df234620bc24185ed01f6035419980b9085a102c309821910021fd4411855703fd34661f583fd060e13ac1f983270bb61724027850b1a3a045ca8d8c0c905b0ff427583eb060e20b401a8d191cb233040278d251a3a345433a8d329cb30bac1988829118a468494e823d1c2f33940278e0c9a33176c2e48d3719ee0bac2858e8d09e602845c7482d89d600d44168d1d1a3219dc699d1cf101e20ac198482d87fa0fcc191832709d60fac18385db0b92142c02a80351a66385c7528e5905d60cc4414882d118a0ee494e80891afe07547314e599a4a129472c4ea59d4a023270bcd371d1a0bac2798b8f055a3b1425e91ea9a6734cc70b80911d4b1f3c3e8915f10560cc41758d251a163a2633a93bc9c2f385c0ed86d51a42398c17584f322b5385e6c881d51ce934ce030849d1cb2385c6998ea89cb312746998d289c2f0bac1988829118a4a7473e8d338d660e3268ccd1d1a2a386c1988829118a4a747064cf383aa38224e7c4f3171d13ae1f583fd060e07dc1f981f909d6273c11782370a4a34640198cf32a220c8a679c46f07fa0fcc6998ecd1d123a941918697008609fc15582ad19e63b0425280612759273e27583eb07fa0c1c0fb83f303f2273c68e83230462547268ecd1d24aa34ca68ec2e705d6385a4e7c3eb07fa0c1c2ed85c91cb2273c68e44eb87d60ff418385db0b9213ac72c8d1d1a32273e2858e0505da273c2798e4a9a33347472c83eb07fa0c1c2ed81f70b9207e411785250066142c725827f08de13cc33a80431c9e3464522847f015e219466e87d72a2d346625184a51caa0ae466e452583ee07e4a9044eb89d60fac1fe83071d6e176c0fb85c903f2547c17482eb1a2a08bc019850b0ca2096413f85252a3629a2292c2eb08de34a46928d192a4601b434f8117198200f4292552387fa0fcc190552184b208bc3288032aa3f0fac1fe830703ee07e44ee951d93c200ca4e8c42d08a5273e0fb81f9139e2744019551baa3613c42768d24aa3734b42798e80aa2b5454140829719b15456700828b19a921b64368299051a3802436ce15050238d2275c1f703f234cc2758033045e385c173886c9c731da43cc486d87d60ff418389dc89d70fac1fe83071d6e38e469986ff08de3a2475280430d3e01b42758e1705ce19f414091cf2676202a275ce3908de3a94036869f1d12010c328825904fe13ac76082b919e61496252938889d709fc71c846f1d4a01b434f8e8900860ff40f583f3094619bca8a91a310da120423f92df091a17a427585410c16208c43c85252a3303ec190551580da1a7c40e82689d6f176c0fb85c903f208c4019846f0ca2142ca8a8d331d123a940218eb71c2e096413f82ab055a33cc76084bd2a27018434893ac9d6f3a2402186510d5a0b9c4e884ef1d6e5464760951304fe0a5c36884cd19e5544e744867d05ce010c2378ea5131a0acc67984a52a2554662378ea51d12128c14c889f1396263440980af077233cca8bc06101195456a8a95109ac70a646b1551585d22782a89c06127ad5446328846f2a220bac4f0551183ee07cc6928d291a2a19d412c827f05560ab46908cc11a5e00f425e80610d221aec45c88bf22be0ee4240808f0a9e07240ea817f1a1549561748d148f7b15e43de9254aa1f033c100550d88e611bc2ca548f8a5a178c0678201280a523aa85c7a70bca44743c15509846608c419040c38bfa030c05f85dd07da0832a83c5e7286d54160bd935caa0706c40db8032aa03181c0f685e7104553fe1c194e4a9fb0b5419354fb88e2140aa47c5e3291d53e6220861f03720882a7bc4d709a21a948b754f58882069410e54f38c3e069c10f54f18c3e069c11054ef888206d410e54eda2ae18a2a75c5d30b9a165aa74c0fb0251539e19f812aa27705ac1c54377a2760ddaa72c68904b9538e13882bca9c3111c194c7530c3a1e62192c32907e20c92a6fc16d251552ce21194b2a80f136ca0354dd8f3e18daa6dc5411091) (ReplayFast.packedGroup 6 0x3acc7eb937b0d1a19bc9a553ad9bc20924436823103ee07e49d6804f006611bc9ef53ad9b9a092443688e72a22176c2e482310a0a02241fe83eb060254549d686b3014646429d6c5db0b9214149d5d3ad275613bc0518c01093e12d475053aba75639f2a8ac1f703f200cc328865f0ded544616d85252a225452292c04f0a495446a88951b096a34bc1738e14aa3708c4a8881f703f2546c5cb846f00660134a8e82e71c2a386c34691b505463822a8ecd151a5e34dc68582990d1a49baa8dc485275a545e17385111c35545669682e71fad5446a888d24a7cf1a9c97348e787fa0fcc43686a704920c9c47393df9bc237749bec5111bd926366e282951ba5239e26588e690db4e9c6e682491bc24f9c1f583fd06022634a8a85db0b9214149ef8d131bb2379425a886c972f176c2e885c90bae34a417392ec931b2e5c1f583fd27ce0c046f082491b9a176c2e48d13274e5454282886d0952127c742486d90da263405180a126fa37624c6c86d03ee07e401995171b8a0b9c057898caa2f271c1738dc4aa2b022436b83eb07fa4f9c1809274972f0fac1fe93e7060202242ed85c90ca2197c5cb551185ce3832a7fc5131aa14f9e6f081f903ee176c2e48505045e0924027803327be373468981f903ee08bc02780331bb213bc24f8a45015e268c6e482891ba54f7e2378ddc931b07dc0fc898b131a00ca9e9c3010ded4f461b58b88a75b34a42888d36a75714447464249849204b223ec1d5012105268af87b7029211f291ec3010de93b3625d84c11d013a562268627176d37f6180864c9a07076c6bd4cc18542389a4e7c63b04d1092674a82491bc921be1508e6e8493273c6e6808907fa0fac1f9867f04920c044378cc11d9a37f46748d03055a0c8a681ccf70d2e339402183fd07d60fcc191827d071e48f467f91830ece1d6c6668d0308ba33842bd844d191948f6368849d0af24cdc67d93b119c221746644ecd87fa0fcc353832290df21bc1fe89cf247937f611781f703f211bc2638033048a1b42437c3eb07fa092418089cf07e621bc24e8df1a36e0c8a437d38507d60ff41248301139e37346ec8ddd007a01846f88dfd10de1f5c04682a11ba537f66f693851bba1a5c0fb81f51d6e15bc0df857b1b3537c69c28ddd00c2376401e83fd07e6072404587cf22be0c8c156925d03d24ec46f84bf58ab61ef2124c9cf011209249d685370cfe37341fe83f306460c9c35391b7270a1b4498c827f27a23b348c293ab1b8a344c6fe82e7089a2fd2766c7671d994f461f983eb08b54ef6046939d00c2399a9d6c64d01114eae8d18d211cce398c70480610cfa4f5a8d1c29705423822766d385230a37dc7668ddc8493273c1fe83f3064637344e780890cfe330432686f50da619548d185370da233046e682ad19aa0b9c3b48248a347339467b83fd07e64e9c19384e7270a33a434b91a3055a49528d1cce119f619e4021846719aa089c9f3880b10261ed48d1871b09054e9e1fe83f3064549561f583f927e2149402a8388849333841f583f31a06117412449cf81121b5c4e7927524a94c6601d80371a2949d633f86f4a4ab3a546f251e580aa53fa4e7ce95139e3792766c06123ca49c2752c6a10e11273e35080890dae49542e883f31d4a3b342eb86a107d60ff418080890d0e08bc36b85c907f21da42b187170cce007c3b486a101120fac1fe83010d0e1b5c37989cf222e14dc3684ea58d42022436b83eb07fa0c04343925503f207dc11785c907f2175c0fa87650ac649d401989cf07123a9438481e70ea61d540e349cf83ee07cc12d81850d9e29244f989cf12a549d6350822f003e49d2988c59324f715e45455255893a4afc8c28ce9094233928c2c4bb095e39f274ace95230a127495f84c519d2128c67251859d2a461425c8ce4a30b127425e84b11cfa49541fe83f3230a0e3292ac3fd247b0fcc19352118a3e3542902d1e51d6d480673e8e0d22c701849d3515b8d524812766c7990e113b0614c93aa9d2b3a546728dcd054a1afc15288bf077202440ed8e629d2b3a546e64eb780c2123274ace951ba53a960fb81f300aa05fa74ac66f03ee07cc1518e950d7a4acc45c88bf22be46841dc939d19823324021937b0902490466a854f19f601541c181849d2b0a8c98c86930d220a8c0fb81f922be468442c86bf117e0ee49ce8cc119d23364664937b0462335402a846f0065396636b91f29c731a3c35e4d95849e0c02699d3d30119347614781db011d2e5e28286f6971f07dc0fc927a97171d2c71c871696a7195437d44eb872a2e5a05cd3df047902266e68de909d60fac1fe8307017202245c580a30bae172402685650bb6142c5a982eb1bb213cc604855b171e4afc6c14d19816e03525c7c5db0b9212842858c00971702246684b53806a176c2e48cc1009e01342858d251a3a34546858b531a5e2e2ca8d8d0b1a4a17242eb85650ab630225c5cd0b1a4a17242eb84cd233e34a42b284a10ab6325a5a9c299113e273640991a32479232e25192168113022468948298d3e4e22044c0b909d600d41f583fd060e02244148061119627346ad831d1c6a0a2c34f9389094a3a124e6c0610cd60a9425893d09197232c74284a50665232e33582a509621a449084829806a232c1758ea1054a27344148330939b19ac8af8e7d09e612f423f48cb85d6)))) (q (q (ReplayFast.packedGroup 6 0x3952292c27f0cfe155c117898d0112009c56b86a324ee14946688acd1cba0a8473a4acd8a4a09fc2ab898d19a202245668081198201e428f8bf49983393c1508e6697eb35341508d4895af2b5c2928cd10d4e2b3256bc27f0cfe155c4c68089002e096c013852519a208bc1fe83f307f2175c5668079064e1b5c33387270e2d2b365668cc11c452b36145828f1c8d2636029898c8aaf14945668cdd0aae3352566cacd23463812566c29b052e391a42ecde919de2b3442e8e2704fe19fc17b8ad715d7195437a4ad785ee4e7c02992e70c9a14dc8e9485d959a09fc2ed85c927ce21741898aeb15ae11bc26391ef1cea0a6c70d80530a0a5472575c27f06262174566876515d64e7c17b801724a92b5e42e827f06262b3457593e7093a0c442ed85d10b92175c9cf8055062635847548ed51b223a3473a805b03b62fd242ecccd04fe1a9c9f3849d06222b340fb85d107e60fe42eb81f515ae4e7c17b805500a6005c01a827d2a3a139c8e99255098e1d942c983b5037e07246628d4d1ace35546a88d3f0d2a15e442e4cc580b6147c0458d831cfa1f3c2ad92ea95af09fc9f383110bb617442e485d715ae351c6628d47098e14547eb4ad784fe4f9c1888acd05362b5c2638d4d0a2a39aa56bcacd05360c4456b4ccd959a1a9c13f838f062609f400b939f15d617442eb915d0622176c2e48ad70536351c662c51f25d92bae70d829b1ce92b5e5758e66959b09fc66c93e70a4a0c4466285d10bae2b34666807d23060c4c67b8ad70b26131c28a8cec95af3314353916f19c12b36292827f19b20c446628acd071e3392566c27f19b214941888cc5159a2b5c672d15d19c34a4c6744ad78a4a09fc6c58cd5031233841f583f307f20ed43b28cfb070e0dac56b8ce5199315646224ad78b92175c2b14acd99c2074c0c483eb07e617241fc85d71992079456b83b50eca33ec2b383890aba0db45664ad7831217442eb915d19d216542bd8ad699b3149413f83f30b920fe42eb8cd919fe33346e28cc9039a3384a8d83b103ca0a0c1c9939f1c2e15942ad8ad49b8b149413f8dc49ba70e6c2be8c6c99ff149413f8cff1b8b546c6c5c055273d33fe2928cc904fe33946c58dc52a364e7c00b876519c233640fb83f307f207d41d98cff038e0e5434e856f10b93716292827f07d60fe4a8d838905ee4fc26c5c52504fe1274250938319d133be6778de89af714946684cef8a4a35ec6778dc52a2133be6708dd319dd35ee2928ded04fe4e7c17b8055006a0c44668951f00b635ec7378e851b1612ec0ed808b0fae21947ee84e70c9935ee02d84c5054e35ec73181d724d221626f6cded19de33641488ce0aa3f356c1538d4caa3b0bdc326551b9c4e335466c828319c1545e0288124a7a72bac73a529386264a4a6f6cded27a5389e713829b051e3802713ce27050a3822a88ce6f053e38226e2c2a71b894f4e73782931c4d4a4e28f8cf69bdb0a9c1478e349ba70a741538cd49b8b33bc14d8e149b3706b40f14aeb8a3e35324c6c68705fe0962292c5252a2e2634038827f03ee07d46cd91830d4e0c4c6fb827d25ce37b46ec8695071e127426593d31bba06fc9f7857903924a4c6b5498daa2e14944c6827f15d6366e6e28dc895d7544402681f707d607cc1f985c907f2175c03986a704fa0ed43b283870ac606124c6c27f2a2e366c6e28dc90d4e4b9c26581e315d514966e28dc900e609fc6e680890a4a26326e2cdd304fe0a241418dc4aa2f09fc6e98de5053a0a8c6e2cdc52a223732a8ac10f022a0222292c2ff0a495446027939ea7a717442eb84cb0b254eb62e885c90c614eae33f86f6a70719fc9c14d438a26350a575c5d10bae06242ca85c90aca37746b58aeb1bb14e7e17b94b095d715ec2ad81cd15d536f66de87cca6971a0c15b86d0a3df07dc0fc8231010200ca760c67d009247bc8e74eb3850a02326dec2290fc243f41348265020219140ca87b29a4b0a142618693273d273630a821890cf19ac14986ba814336f40508e3c901f17cc20c87828fcf43cc2294249849214542898ea88493176c2e885c90bae35646b085111aa9056e3f3815a81531d4c2c940a183a215ec4334089849202a44e68eb31bb2373412480a9139a09fc0448d1309ce010c6e282e726f6203c3ee8d19014121b6024867d10da4dea050c1171a850226124808901422732044c1f703f202243288653006502260fc81f71a4a00cc32f80891d821bda517c44d145d48f670d851f1a8d3b0612480a9139a0ff41f583011d670aac1fe83f31a6f045c1904d2581120ff41f5822f0cc24f4a4e6c0a90492273408b8b8f87e654224e6c2491a4a013401a8b8f1b9a34dc6898dd91ad627347604d37809e3712692cb8f1b9a07e40fb8033136a0a8c6e94d218cbe194429b86f6971f3794054824901120ff41f5867f099a1b4432a8b8f009e48f2436d14f08fd02a643680a9063a04a2685c6d711cf19fc37940a9849221b46e681f703e6239c9d6827f05563acc0548d151a5e34dc6928d21009219c425a92a91172457c8d08481047e01142a783611a1601340c240a99b9a092443688e7275a09fc1558eb301524d2ca8b8b96a697176c6e6824910da1724118850511ce4eb41f583fd05560c0413f8eb3015202249d59514815308c40fb81f908de1acc01980a923213ace6968e811d76) (q (ReplayFast.packedGroup 6 0x2343e691d921fa022403c807715ae123405086990af6368a050c08900f201dc0504ad78d2e1a7c71e4829804a009c33f86d70d42199c38485d107e60fe42eb8b8a8fab11fc8a791ce8bb7139c5cb4197832e392c25d8017011201440cb8d7700a63814725852526c2391a0cbc0170112014c02880350a4a065c2ed918510522b5c03093d315c22fd43ea923c97eb48447464ae1802e02240288d910a3e34fa3eac8b303aa1f544094ad79cfa360c7088acd1ccd20a600b8089032e176c08993de8bb7020c00b80891bd219fc36b86f301ea1bd20cbc083002e467c0cb43d583ae2b820cbc083002e02240298197006a149441481d701221f3c3e9915f234221141ea8e63273638221eac525002e022402880530bb6175c2e48565006a0f54706855b261238743b483eb0ba20fcc2e4845d0c5e38842268627190d0f56292836911664e44748876907aa3a62566c67d27c122ce33e93789053005c04480511ad51c46432870b8fae02422edce811b0e3f5c9b08e6a832f005c95280838106131456680839bca020c0428de9032e11bc2ed8711032e020c41488b315ae37a4385846f0a4a47bc18e805100a635447258d7f1c1a016c04681d70f9e4edc8d08bf51d2122ce0418197105211bc29288b323de01440298cd4916720a42928e2b00be22ca666c07b064120a6414871101062b5e6668e3300be2b5a666c3fd07e6044c1904ad78d2614949c448b3811a1f341dc90fd117e143456b48298106065c23791ef00a6014433787110a4a37a445988291ade361c95485011b220c7469f805b1d820b6c32648298a4a20a43e7915f10b12fd644f868505b6024a414c1d701211c46041852517ea20a402880530e22333418e8cd50cde1afc459c8b9117e457c8d083b90902024468188b319e533567068d7f0ce23a3434686bb117246840228e62999b14a4042812a9167054c11f4711810620a40288bf50a4a1c44046809100be075c6b94711810620a40298051003a2fd40cb8525077222fc459871100be3492388c3b9117e1f3c8af846f0a4a37a47158ad71ae61b5c355930925c638fc34786851c861c4433348b39c1a3804416c66f278920a65fa819708de020c2928de903ee07e48f7882d09ce333466a808d0f9e1f348af90fd105247347068e2b045e22cc019807b1aa133560fb81f900b2017c019822f1c0133365fa882d032e11bc8f78525199a139c29287cf0772457c45f91cd267e38aa416c19708de47bc5fa80830a4a07cc0fc80f905b620b444f8813077233360468cc580be3722416cde903f207cc07c82ff08de47bc292882d1c012fd60cb846f010602146f485db806a00f401d91ef1c1a0b0c4c641978106065c2ed885d807a37622edc5db17ea14946f48cc500c202343e7915f10ba139c3f0870a90bb1494030808d0f9e46848af8de9018e07cc0fc80f905b60bfc44f885d1c1933162928de903e607e474e8501022603e46aa82db05fe016c708808d101a227a2edcbf50a4a176c3e793bc8bb7031c2928de90bb607cc2e885c90bae07e48af91a11bb2473427380f905b60bfc44f885d25d92fd66f486d701ce03a40298051018e14945fa87cf011a018473e8d831c2219bc9f08e6697eb14946f491a117ea35fc7068671047e1bdc1b786851d212fd68af885d10b2360a42ec52503d60184348808d0f9a0ee48ec88bf10ba1232414c4e70a02394c8e68e4a832f020c29281f3032e20a47548e7d255219bc45c88bf22be0ee4240808d0122153c02e81c91b5e399c0ea92571b0520a6063852503d60184348808d0f9e1f341dc915f23b222fc246882910ba3a325cbc2db01f1217630586910cde4dfc23f84db273120a62928de90a3e144495491631052014c90048298e1607cc0fc8d5101f2044c17f8fd68e17140474041978a4a37a40f981f9006a00f47468e7d24020bfc07c85010a223a02041cbf5199a020c044807917ea01642928197105234a471780370e1520a6292808900b22fd4041807900ee065c6898525006e02343e690fd23b22e5c2868da2832f3a846978e35006e20a2041cbf5032e020c7508d551c9e14946948de9198a4e8c3e690fd25ca38bc3e8882b0d0e022400b8cd48107065c04480590a4a020c258952300fa217401b808d0f9a1f448ec882b011201f46f48687002e14945cb8da719ab09c412c833185b60cc25cbc691112d217634884b10a4a341c687885d16931f344cbd1d9112d22be27387e18cde11fa041c08900b2149472a8d2f006e12bc04687cd21fa020c6db807d1c6a1a7c45740839ab634bc044819717ea02140c480831bd2005c257851f1d8a016434387e105b609c412c47e19bd21b5c05b80370a4a02343e787db01aa139c379419797ea022402c852507fa0fcc0fa91f52632333404687cf0f9a46848ec8b9708d20c8413b807d04e21f8472a8e151a5e356c6db822727ae0b9c05b87b70c762d240cb848c8fc311a404480590a4a4c6404687cd0fc24764348848d19aa351c68a8d9f016e04040cb8199132e1eca66ac52522c52e5e7508e4f172e227c7084ccd895e3a84662c4bd1cf933061fe832097eb0fcc044807b07fa02041904ad79c6a38f49548e2a959b12ec742486f9ab236cc6968e3310ba00dc05b8dbc90bb4e8c6894557a2da1e0a292cde910ba14946bd8557054e0a94723455790de) (ReplayFast.packedGroup 6 0x4bc60d381e282e71cbc0b9838aa5d71aa43b052e98d9e1dca972ce3d12094b4e8ae8598a5a306ac2488598a593340c952d0ef042d4a4e68193f5042d49de2e185d30a1549ce11a8ea0a49b10bc926518ba972462c4e6526da25a2e3a934c75503120ed2933c8ed0fea17cc5c78783018e4976370936ea4af1704a385255884209443968386a49b23ac47b8ced1c7948f60d192d2a42346e4886520d84a21cb41c55201833a517a8fec545244947d606391aca3df17cc3c151e791da1e0a8e9c1f706aa443a8e6c5f3083247340ff410d821a4b428e6d12d220544063109100a2b3456437651bf82c605d401951bb8c261f128dcd11b08a946d68798218a347150464351898d9e4da273ac3f707d20ff473a518587ee0fa41c3516d82be00ca09fc221027e070a8b1c1931f653f761ab87169d333a6437a4ed58d923a42766c05504b13b1654c8a950ccd3aee1ab8727237d3aa63a991b89d430d540194e9d943e0f0c4d64e998d0a19fc3b74e918e5a1dba746c72d0ed538462fd8e110ac53a16138810d06493a061918e6b064d39f616a832a9ceb448499984029cdf014c9b44e6b80f209f2733d11b08ad398ea3183a29cbb0d5c20142138332084a72ac7e70f89394e879844e9c9f135c96484ce9c971884224879c9c8f05e41074e438e0e199a689c5fd1a2538fe215911c9c7b215c2294e35a20638ce0a187190ad138be30782189c5710b410c4e278882100a711c18903c538864048c869c3b11141954e1b80a64d4a6a6c4231a99385e0cc8e158c1e085a708c5d30a0538360b985689c13092c1624e0584b2013c26b4e018cce1d6413c83b29bdb1c6c93647598e9e1d643334de5886246226f0c29727ad0e9625183a48fab13143ea4ddd899a4bca198c69f06610f5625d83d490cf1a4c43340c383e6030a6e6c40d2a15372620a948e9a3b017c68e4dc5881e52526dec04926b536de33e93669b6712d48da4daf896a479a28dc4b90a35341e3978d0699d317f46744cd1887633426d3c68d2589368e22194ba9b3f1514a6b4d918c2a50f26c5c42328a5361e20894369b070a449e14d7f884251426bdc04125d135de023935e8fb30194134454388da1f620f8c46d0a8502f60f880bc86a308b41a842cd84560b32696c4151a59340e30a8d0299e710cc6794b8f88322e3a6b9c049272535be15893e69ad701b49ec4d678bd6520a6b0c4bb24b9356e02393088b1f1aac2c74d5980e24fba6aac4172931354621293fe9a9b17f4a164d49851a4b922c2c06b0b09351e20f820a90bb1a1c42e4d4385724faa477c08111dd34be21a90f111f234ba69fc43b29e134be30a8d03042e1ccc0c485969a5b17c4a874d298be24ac4a874d258c3618ca68ac5f108a6446ca874d1388b2083405f91789a1f05dc1074d0786a64832681c4350f1533fe20c85f30fea23b40ff944d220533ee2f5814f083207fa67bc26f242933ce306942299df1864221879899db185487888f9042e0e5c3c54ce982f21cbc2b34ce581d652ca670c0ed29bd33763aa83b499b3108c105415b816e00fc0ad4cd58c1e064410b4cd1868a1182666d1bb0f15331621f93f2998318842248798990f136c2f485be97eb069422083b0972f1084121943328a12e3e2f98200971717fc1064ad78ea249ca45ac44925e121be02782b5273d217602982ff04b920a63428e58874b00f4a8943a3874a0f6c1d1474980a2081493387488a1b017c28647d58cde218c92e45dba2be468495c4525809219f4240451b85224c3a1f9c071026e077c0e14331912e49349bb426b8d561c220f5c39304d5022633784b911b1016602c8cd1011201bca8a40a19bb212846ee408983d607dc0fc8331011204745c7803308de0282198c3fd07e601cc190424980e601bc19041978cfa065a0f5c017009602220cbc0490fa902866f08d431bb9020e024867d239d016602c918500b2020c28d93851d9901660cb808307fa0fcc02c80a108de47bc9c2832080b30164050c0a11bb9016602c8dcd032e149423791ef049233146ec846f23de07e40fb8033045e07ac0f9803d011a1f3c3e8915f10564e2431d847f09ce0cc407c41eb83d638aa28dc3f308de065c8f78cc083d707cc0fc8e0103d6176c760424988de065c12441eb9c0238ac01d88b5272501662928197014202240f5805884930ff41f9824880b301640138e9d23de01fc03d886e83d70224013819707fa0fcc0f58249a3de33320f5c08900b2028404185251bd234a44148037011a1f3487e80591d521a6471780790491028642e8061032e14946f481f303f2028456b81eb0a02044c07c82db05fe48f47608bf483d72b5c0508083274e37a457080c726fa0184292808d0f9a47643e7915f03d63aec7408fd70d2e4e4c33e848d09b6146c9cc4ae1855a263256bc0a11bd2020c33f85250dae1bcc37a850105b60bfc56b8de90a0201842928ae1063a3b04a7f8e8095c31494030808d1d821f3471590fd27b12b5e0308fd7011a1f3487e85131a8e0c749ec8e0087f3009c8fe40a1811237a4041819701420fe403b8079004a19fc35080270dae199c0308525011a1f348ec90fd0e124f646d185850e96390a1fcc3fd07e60c8404480250cfe1a8401386d70cce0fe42eb8ad70e2e1c9c9da91f50de92b5e012867f0d42009c93b40a18a4a0ff41f9832700c2))) (q (ReplayFast.packedGroup 6 0x46623b5c67f0d0a1daa964c4312591453e8a788b29b3f17f46cf55f5811e20348e755f38bfa0832611c26f25ae33125d6cc23175a2e7c1de8bb6abe303c40b48206abdf11249c18329038557b612e805503d157ae1a58c578862315a580c1ed03de2c02079c5ff02d203caac1c19f2b0522ae4558cf2abd31cbca2155e78332482aaf2c1ab00de079aabac41d08720ce4aba4d0f8bfa10940788d0eabc7083c9d88300abc3107477155df8c3e48faabbc43f2aed576eaed8bd6abbb5004a55921b27f254faaedc2391831576621c949caab30d2caac40f381e608220d2c1a503c5575e2068782a6bf13b464a47158d5e1c52964c803107a0d2c1e0935e99ef10fc13784350c2a33dc96483b285df23b43bf88250f760d9417755d58eb61db295ed12f25794fd620f93f4aba719348279539aa723062733c3cb1cce361aae8c3cb1f3d03d612280f4ab9f0ef472955cdaada2002ab3cfd3221b559c88655cb86021b5cae4c6870de5556620895592ac916ee2dd81feab8f1d4c91f55c5818e0c02ae1c6e106095706208814d28c6361aadfc75f247d03d607a8300a28b1044ab29145298156f68958850ab771e7ca10535b886a4d6aadcc35b076556de19b826f087e43baadac33704de10fc89b552d885e54b2ad9d5a30f190d763bb835d080556c632d86610e1156be87888f9231556b639085eb02a650d2ad5c6ff0f11561e88691030286561aad4c7332add569eab2912d1acd568e20c95a2ab4b0f2ca1b8d86ab4723f448295a1aada38f2acfc22f04620afaaced56d10a155660ab9558ab37064c905559986b20ed2abcd579109d565e257869f11c956561de8ff4ab27183c65d5591a9ea2af2987c443261d563e3528666ab1b0f9c1da545188825142ac5c6cf05855616ac28cc4ab131eac3cc55878e3243d2a8cc25f2a3156161fb8cf6aadb1064ab6558386b233da905c4330e7a482c6794155828e05543e0558184ee0c82abfc3a9064155f6341825aaaf70c3496b5579a1e22732abbd0f111f24a4c1fb918aaaeb0b3c89588fd1002462aab9c683060955c63998770aadf1c643b6556d8fea23b4886956b86da440aa60c157298155a639587251c85559e1b79102aacb10442f6815703fd558e2f9815729255586428955f8856114a895c4190be61fd4476912aa31710d48c54e178862385a895cb8f22561e0aaaec6a30ec1556e3fa81fea8c71fdc41b837098af066430783a128c6085a611d55b18460f2462b555b877e0f0c6175559a28a0dd2aabc72b0ccd1e162f984190f0a2e3aaaac5cd0a09554e2398562aaa301548e4554f80a601441c2554d8b9a088aa5dd4bb109d552e20482ee9c871c1472142f188120bc2aa4c01702fd551e2198ced0fe5551630a8435042d550e21a8cec939b10d44e6554182f645d2a9fc5fb0a16174c2b546c1a1fa1274360484d88462132a9ed52b009e0e129ddc49d1ae521360b593bb296513e627c884d0b7954ee0e08fb2a6b7114c879935a9cfb19643548e7d006554e63758cacaa6f0b5407092eea88b1c64a2255358d061a041c555338dfe03ec192548b8a8a45d20dac1b5291554c634286f484a705d4129838aaa5f01f4192552da5ca1e32a1dd4b9086a1854a1d552b870a543c12c55298d0e1bd2a93c3530e5a1c9c700525f8ef2497aa92c5452a4717ec2b1552191f2548437f94b8aa4310c40f790f111f227341cc80fb108e0b1c193551f836a06bc019551d8d5a01f41904399886618546818399042d39763bb8e5c8d5b0c9c19086ad04f9451e2fd9146aa3715342ee551588121152a88c353088649a29b3c44126cd53fe39785fd29fd4eeea8793bb07094a4e30a843521e223e494954a9888652a2a87c3850d120e22a85c4410765389e1a98e26a9ff05e487a43e3900e0f8aa5dc8f91a05526621787a308a9525630f8224a91f10f43d594aca907442c22a5471a216440aa34c4ed1ae5514e2fd8502a8a3187c0dc82248f0b1ff43c2544d9e263c0c14e8f1aa87b17542e38564a27f13cc89f4fed9fda3bbc7f38293201950de88d8452a85b17b4a16518180e2460245dc8c7117550ce2f6840b285b053c0ff54238352522a9ffc42107060bfc10753f58876117a9f9c615086a0d4c1d993eb25931ccc0c492c89fbb0a84152828b210d1d3620c910c8a97152c3a687271fb94fbe8c18e4aa54b10d430a92a5297143be21a90eea4cf106493353eb86a60ec29dbc0c7276d1e1647b8784a7cf088403b8222a7c323ac47c8cf2a7bf4f6467182a319e14f6666f8e49054e395a9ebc3f7060148360a1920ca7a7201c4818d02a787183c21a8cf303324a92774cee905360a3c7e74ee99dd60a0c7744fed9fda0a441478ef69fdb3fb41538eeaa77b1dec79741dd88320774886508d86f2100a831c14303c93c868468f210536418a9dbc7c9171d4ed63c58cff11f94e9e1a993a38eaa0eca9cfc0710385398e12f8e62a1df0b3c190913701f61bfc87789cca73710ec22d5399864e0c84356939380e609f29c4c49d0d7943be87794b8a7071d54660537f8f62405a9bec559214d4de6222910ea6cf1d6c0dc83b4a6bf063c1d04e478bfa391a9adc6150f894d4e2f784f10f054bce1a9925522221ddc979533f88560f1422953338bf651a298cc40d0f014c3e3af879ca6131ccc68152f386a6444421f87791c01) (q (ReplayFast.packedGroup 6 0x531444d477dacde153c1e4968b215e1df43bd935f20de08ec9208861232e42a439993bd0b6644a63039617290942a62b481432152169c3018ae302da2cdca7690e6a15f0f2485c87a72153507464e4f758ece1d94341867f2cea59ac89496831eea5a2cb39968720d612cc25d8239215e3cb45fe811d215159ce3b386830cfe1b24b4586a30ef659cc3b387652cea0efc1b58c590eb641f2b45d0b106d641d43bd90709eeb3dd4b43c3bf18b21d6c64685a5283a323a7bad66f1eea429464084bb0bf6514c797811d0a155a0e894876507925a143b3867f0d9244a41e486a321465a0a854c1210609428e33f86c90d461dec85184a1097642a424b8f2ca2531d943b386c90cfe1b2cb3a86a3177244a4b438baf077a5a0c3d3941d17ad5a1e365967517721d9c3b286c90cfe1a8c3ad875517b61e8c83e836b2d07429c85c9673894212ecb41507d8cfe1a0c83a907920fa12ec97a9672a2531b2cb3a8bb90eca15a4399967d077a0f2c5d78abf0eb61d540b68bd317b62c4c30687a3220644a4a42567d8eca5a12b35c7650d9659d4b358bb9179e1c84b3e8baf077a5a1685284a109765a12b3ec75b0b422f4ab35c7670eca1b2433f96750d4659f4b358c890e425a1c1df8c590eb65a262d08c8cad0f128425d90ab092e3c9ab35c7670eca19fcb3a86c92cfa1a8c1e484a109765a14b4190b921523cb43d192f50ea659aab42c7650d921a8c85584971e5d5a0e3bd96819e62125c856567dacfa32241e4967fa14a42c6853877b21453dde3bd84f31e6242cc08e8f769eeb42dc85284b3097613cc8588f2f023a3dd2b3ec721214a16841e483bf191a1d6c62c55dbabb63132b3dc3e507ce4a8c47783b09e4f3c9c2ac8f2eacf317d42b14f1985063c62b3bc1430ad159d63b387f0acc3167c3d093bca0e759843bd8f3b20e60a6c852535f8a52514c259935eacc3598479e53bd99421d4c64d4f219e4259cc14193bd1e6159ce787877b1e193c86b39877b1e423cf447784a11e8d59ce79d8f1f094223bc7a256718eaa3172b37c5d30b8a158ab36cc130dd63292b35cc510e4232daae1d5c3189959a6b338f0b1e5a0a0c78e5667acce0a6c147905eaccf41ac1429088accb3be40ed900eacc72bb457885ab15c533363038ccc8c5f14e43175661a0ea0a6c85351dfa3be120a965c5592595552601195489dcf3b9c0ed84bb214d3b9e79e8f310942074c7a392a31dcd492655f8bcf0b5217d42b1854517a518be2fb92490c5d41e683c84a120e9597e2fa90f4acbb1d34b2dd261042d59666c3926119a9566e1a5959aaaf355e422b544386a6510ab2bc3bd08a159562238796aca71b0c2675507882207fa10dc4350435095e12a8257002e192c13e54d78bfa535a6d7c28d1b5d084e2188212a40305849004d078846341a692c5f51a49334620e8cd08b1f1044a8343fd80fe163a1f5c3fd00b21b841f583068293119c0a45459884a516299cc0772671216e233885aac87102cb21435d83ee0d72b28caa50b4e2c3a9edc75b0b254cb639795532a0a4cb49ed8568ac9b593407c564f882e1e02b26c02902fd592e20a8200ac9306b49465647a49a16f2524ca73149a167c52451e7881a479ab22c021002e03e2539c5a50b5629cab21d437040145b60af916cac83181c3048603170144b689685bcac7f10b466a50ed99fe2e3c1fb90eca3bb10b48ee563d914618a263cc59f18f11ffe3ff8628ac771acc3335639a306164a16cc2d90dbd2f2e5e58bbf0b3e2f025e5c5ab0b4a2f2ab1bc60709fd58d620584fe8933192c24c56338ba617142b35617ac2e240a666cccd0c5158c61f783e5070d58be21784fe9ebb13cc7ae562d827605fab13c22f2c4d4f7e21791bca7b34f7c9ec51ff883647fa740c3f706a63a02723c4231c8d059e2a481668a8f0d5c2a34e2783ea389a68ac4151a2958ae0de8594a7bf4f7c15082a51ce13c968df84589e373c6c792562988160802b13c233060552662069498ac4b1a1c37d56238dc201628b6c54d22d948262199209074d3f7621794829a5310541978d289e373f7478d8f2b851a0a8c7894f1b9fba3c6c1448f2aac43108c9398389070e08bc8df561f8bfe140a843c22f210d1f2e30487cb04295136074803282cf0d540b3536d8ca6198437d51b58d0e4fa28b6c35526d92d4e3258b528e5310b422a45478e52151a84bce4b08924a8c110479d87ca1e72843c23105794206026916d01651d76221875d2b711ffe3ff8216a0d310b48da505d80d207aa784cf0920d24174143829f289941a678482a70522513282ecf0505264162784cf0920ba0a0c14d944ca0bb421c1428f2a9e1341a482e828f1e113c96792907f21020a9c7884f25a12e3c941488f22a12f0a4c1479096ac3b01dc03c93eaac370a0c7e85619884607cc750d1211d42100ab0bc8750c51520e206948326312e2e0768b8aac2b23b42de56138c1210b4b08c6290ffe0862b07c42b073d58363f38218ac17170c0a0518b91f243c4167833b087e462ab04c5fd1aa1581eab292611c2d581601180170309555e3929556ac0734b488d9514a9cf02aca735601885e10b45c255ff87ca1e62afec30700aa515aa55d4ab2436141aafdd17703d1570e5eb83cd15e147be20c87f511da2e3c8f780c72b8557e62a28d2eabef44a43c15199835209dc1db43ab8756) (ReplayFast.packedGroup 6 0x3c3e34991e89dcf0134a8b48d387ee55fa453c42d0c1213fa446c41d225521863d193f290872144420c7f511da20ce0c39102901710f4ac446438cfa477a2b6c2e9052e57d2198c28306610dd6038804d0ad9000e3b3907300060dd41598ff286eb12743b38ee720e61d9c3b28f45093a000c833906d06ea12ec780437584fe432c8478f3d218246dc9c290751f2a00ec9f1880d2721000e3b390270ece1d947a2907304fe127425d84a100064a8c7908f4721b20ae433c855920f201241b593911016204487e88d50e46190c3ec81171f2d000e3b390730976000c41982b91e01000e3b387651e8a41cc00184a10976436486d83751ea120ce3b38f4520e6128413f8559108241e47e5836b106521063b387651e8a41cc00185590cf212ec13f884100920dac9c88833101620447e690fd11aa4e143918f7d0c861f62420c767093a1a8c24b8f0e84cb0e4c0348264800709fc24e852920da3c8415c82b325ea4a8c2b788430966432c83a88611f9221041c9806903a61fa4001888c908712cc847483383a60e4c1e88841106643f445348339086210446990fd106541ce24e907182e61a8c3684f4b9e9612bc26090d29e973d2c2538f469e433c8486984b3218141b68368f3d09663d2a836c4c109764312833c4a1095e3cf2790c485094e3c824cec0ed0a0d26664cc899d077a2642737c2b71cdd3ace01d8eb29f27017c145808c9cdf0bd47374887910e161a7bbc4cd253d3dd634f91fa9e8b1d9c80b482f89e6010c417929c9e5f42b428f8f929e43431425090d290c3429c86590751f92423c0e9839306d60f42419c7230c864dda3fdd1f9047d18be7e98fe7050a3bba1bac075233d09062248220847741b42ac906683bb46e48734179885e18343fd949882e759d436586830d921d94399823b0716050c0bc8173178631ec1e783c315c6317489d875b0eaa2cdc64d8ca10f4610bc306878b0f8623f20b9c17904761d9c3b286830d9659d40ee883306ea09041e783c310c23c842d2817315da507457841738ece1d9433f86830d9659d40ee823b06ea05e44198241079e0f0c4308f210b4a05cc6348cb50c5e1d541a98cb724aa1e8cb3690c89e4332c40b98aee90c31684636875510c232f2120d68904810dd63b387650d061b2cb3a86c90cfe08ec0bc81dd06ea20cc8c2838b0ca619443ad87531e4209042d585af191e2b7c30b81df0c6618dc2e185c50b2a01d49c2811d018a4202790c3c310c231ca419cbb910662f4c3a98bdb10c31e8c813437586ea2ee44308bd3106716842d2883317ad21863ad8753175e2f6c3d18f3d095e4304951915d1f920e4c8474833a49205cc5e74375a0e641c414d8f3883bb05e434187650ece1b2433f86cb03ba0dd425984a1097615644198f451e9e3c3479082830eb6457478f4833906601cc03a9091050641da419d19d20ee434414a812121391f0e3fa874c8efb17dca4b437583ba1d9c36583748c5f19fc3b3862e86eb11d45e485ab0b422f5c5e985f7282d077611d86cb0d061d9425984a109760dd45e7817303b90dd634186cb2cea08ec0bc824107861df4634817306e91df63b387650d921a0c3659675047605e412083cf0eb61d541a983872cf61df43d18cb702e62bca3bed07d21a63d1c14a8121213d13a61e183c5157d0dd65d783cf15b109065dc8c8902e62b7c1e38c590eb616a4646417984821d9c3b2867f0d921a0cb3a967f04761ccc63d8179192e0dd4b3087a3193a4ef465096710b462b8c89d8b3708560dd43d18ca10c3215042f5840d0716050c2ac90b709d232542bbc5f70c6513a60f686eb09d213cc603820324aa1fcc1a4883b109215dc1d04375a6fa42ea120c7650ece1b24351824121465a12120d0a7094212ecb4041798eca1b2434186cb0476153c0b981791786077655f92490b622f5a0bcc23b2a0a1d94341838b02f205cc2a787670d921b2c0a183610cd20774852906d21761e8c12084a1097642ac4198f2e848301242068b370902328443287550e9a1f0c62e87f5048210ac428832f089d077611d95050eca1a0c1c5817902e61d9c33f86c90d96050c35190b106ea1dec3d190a3277a1df45718b370eaa31740c98fc303ba460cb334375881a0e2c0a18861166e0dd4aaf8f31a2361d321bac37518ba1d6c64d4861894212ec8568f31106701d4059437586ea1df43aa8c5d0b522b623becca10b522bca1bac56f0c9e1ccc3c3842f0c1a1d84a428353120a49541c388572cf61144856832f0942301a11dc7670eca1b2cb3a823b18622e843be886110660dd2430c56902861ccc1e783c3159e30940b6875b0eaa2c8c6248c510f461834a4288fd0fea439ca0e8c4c90671d943be966f0d9208ec61d87670cfe42c485184b3097642e48598f771e62047462085fb0a151df6365823b174259d461887670d9219fc62288330efa1564858477d988a1df461d48338d9208ec61d86cb174259d461883750efb0f0c612875b073f168462443758d9208ecb3e8c3a84771d9c3b286c90d0619fc36596750cd21ccc2098f75178631ec1e4823b192e1c84852906d2176156c3d18ca1277a1d543a98c5d08560d2c1ba88331076226c1cf857b050a42ac97a8f2684770f2420987330a9e15a40a1877d214a41b485d823b0f4e1e8c2408ca1277a21843aa919718ba16e41a5819306ea))))) (q (q (q (ReplayFast.packedGroup 6 0x11f4716805f0b22499487e88b7098a1a4c92382f71d15164673f87770eea3a5c46f85910d5e4a8c3348761093a4c5223ecdd504ca09fc33784bd08fa23942ce915f11721af49e28fcb093639122cec27f1baa11f425e866f0b3a0ee445f93c50e29167601e8dd508fa167438a48e5897a19bc34786bd117222dc8af90fd24ca1c566b08e4088fb12f4337827f0eee1a2438a868f0d7a22e445b88bf22be43f41dc926324ca153c398838308fa35d238ac689097a19bc3bc85d90eee10042e785c7045e23ec23786670e2a1a2c35e88b9117e457c1dc926311ca153c1c1873091f712f4337803d1c624f1445f83b90b3923967228d9900be075435448df8ef2176420085cf0b8e3a5c73f846f0e29099e45b90fd04cd233687e850c8b3b131468e4037806e023224ad33b116d0996125827f04ca0adc24a8ce31c5239c46d5805f0d26167473292e3117e0ee40e886a88fd3265c45b459d897a39922c6c4f308fd125613282b7049609fc2c6859d0fd238dc6dc805f0d3a49940e7881d07723a1c01e808f093a3f2440b8361092a0cdca72825d1d92192c9df88b0892b005c02a8d8d092a48ba3f4c2650b1a167413f82f7119a38ec33584c50fd12336347859d04fe499487e88b711f60bdc6f547e98d1e1ae43f4805f11991fa645f83b9116e1fa46d28397039e15f491d42f78ef20bda3f6c7790c7b1dd4135459d856e092c6788cdb199e09fc91c90fd116e206c44a83950d261ae431e909085ef0bdca94458d84ca0adc125827f0b3a16346788cdb199e1a4c93f90fd116e472c673458d88de1de42ec84010b9e171c117858d1c6e3694722805d039e1c543448e2d1c822294354458d8b1a1abc7658dc324fe073c40e83b9098a0242354c4bd2749163602f846f0ef21ddc11786670cd21a24354858d0d26017c0f586bd1b5a37043f688b88b1b1aa46dc8e871d92073c01e858c914b1f3c3f6d15f1ac11aa626284bb1d0d167613282b707f60fd41d8824b04fe167415a8ee1114a1aa46788cdb268e339a354c8a50fda1aa2452c7770eea36e46e18db11b5a3f2c3b0856f091a490c46547ed8726073c3f688a524fe3a8a3f6c7770eea206c40e87ed077248ec047856f007a1d8474b46a99c6e36947188e2d039e19bc46f459d8496099415b827f0d16167471b8cdb1b4a38c42588b49039e12c4048459d8496099415b827f0b3a1aa47658d011b863abc258927f039e4f5440e459d84963b84132859d072636c46df851f1a82144408c8db48b3b09fc34592af21fa22dc40d88450c960adc125877920fa167419b86f511ca36ec67888fb19e92396345824b04fe2394678924719e92396325868b039e239452683d0a0fb092c13f8ea31d5646c42628cea9b77092c2588fc8949b0d8401a825c8b3b333c6dc8dbf096246c20bcc7a302f1099612582c30d8a08bc1fd83f50762092c161868304ca1de43bb866708de0ad436785cf0baa11bc2ce83fb07ea0ec43ba8a13149a295c62dc73d1cf639141c98dc2856b0ad467384af1cfd0ad625084bb19d509963bc87770b9e1dd435187612a1a199a125c2ab056a092c24e8dbb04ca500c62d507580ca022262dc3fb07ea0ec41ff87770b9e1dd42ea859518b50996132824b20ea161283bc4b9097e3a0a6ddc24b093a36ec951907588de0ad415582b90ef21ddc117876f0d12199c35583ff07ea0c8a6ddc24b0b0a09922dac7570b25161625684b91cfd099615c8de684970ae4125858504ca3a8a2c2c24b057209fc83a90fd055635ac71b426585720aac15a824b04fe41d487e8e711c6e09946dc83ff07ea0c8c24d907c849741d487e82b5055609fc1fa83fb1b9e1afc45c915f04960ec42c286931a9216d43bb85cf0eea17546d58d4120ee370c6dd8db10b2a01b43b086990d5236fa6ddc7790bb210042e785c7045e11bc35787150d0e1a246d68dbb1b8241b46da84c9071941de1ca82668b6b01a4134458585560fec1fa824b07620ad483a91d907fe1ddc3ba8da50b6a3f2c718806b0b0a1234722856f18b71d8435483228b6b092c1558da51c520fec1fa83b104fe41d435f88bd232e235c2e785d50b6a1abc72285970afa0e5c98e80b118b516d683b846f0ef21ddc11786671c5a1a2472085b51c8a0e5c38690918afa1d1a2dac7770eea16d43b0507788de1de43bb8775045e1a2c34786671c8a38b434487611c8216d62b7855903a616d2125c27f05561afc45c915f20ee1a2c349824b1f9541de83a9077212209fc99d50918556372a847c1d90b69092e155846f009e1de43bb85c70baa08bc3338e2d0d12092c7208d5b20e635d283bd07709360aac6ef806d1b9541e664e852d192941de155907720f2372a83ec46f05721de43bb822f0d56524433350799baa0e546fc5077855609fc83a90fd04ce372a83ac2b904fe22dc35f8de6a0e7077c09b932aa0db19cc2ac84ed08f5419e33386ab0645233e3bc8775119e3994954826b1ced233e23787790eee08bc46786670d161aac97191b11d1d3f3676792a91d15233e3438689119e1a4c95b8e40919f233c9858ed09f971a443498e309f933a8c74384a519e13e5e337866d1d251f6634f82810fb243fc0414f9585d2473a46cc06511b1139627285dc9efb1e94a4248cb8cde232a7a8c41f040d3d1e2ac86790e453cf62bc869b0e8d1bb636a82ed0dd9) (ReplayFast.packedGroup 6 0x7ae6918d3103d6344245ec02d090a133a0f5c06b03d6144445e8d1b063a34e25a4c5131abd22f62898d088fd339e412589a30ef21ddc1fa83fb045e1a0c33386a70d460ecc7208ed7072a2ea23dec24b005a207c4d18141177a12143bc8777045e133c34182b488bb363c4c68d0c84d300b4242814104960fb41fd822f287a09a434486832a1e365c2678d4484d312143bc87770b9e175413485931b3215e44d58bc107ab594c33342699b121de43ba85112272364a016c14104961ddc1f683fb07aa1174348802d0d124ec4a1e87311bb60e948e592b3116e332c87e91d92a7a225c6b487bd1b32460c6ba806d04d11ef624285cf0baa1ccc2bc859317821de429b86f3073500b622e869107aa00b4242814104961ddc2e387750baa08bc2b18f970fd23a4c35e88b7117a476442288971b5a1ef42ae8d811b72134c6738d4524e23adc1b08e970ade168c7328d5d07a2192c88347bd9d2617542e385630282092c1f683fb177e134c6dc8d810f7a39923f4c45d07aa0e942ea85c70ac61a440a08b490ab2156c67e8d971b72472c3f48dc0969317542e3856307aa092c5e747bd87120db45cd445d805a379a1eac02d090a05041258dbb09a62d247438cf100c211749d8943d1b1a0f540eb855b03ca1ef47388ecb051e460c71b4b498d2236ec0a0824b1692339c14982a51c5a393418982f71d1e3a2c6d388b723b249c444b8e97230636b25a4cb490d2200b42428dbb09a6324a667ccf5054a396a649d3d919c60bdc4728c930faa39e2649c141049617642e386892762386ca1e8d7d0a16324c6914b498d2200b42428dbb09a6050412585d90b8e0a9c14882a327b2339c66d8b4905ee333c34493b11c3650f4665850b1986324e2ad84f31925333e6738cfd0ab236d466791830edd36ee01681410496013c22e8689276209646f38dbf0cde36ec6be8291054635d46bc82f706260bd46c78d931a1a369c021913e9b7f00b46f38e6505220a8c7168e4d06263a3c28f83111aa536ee0a0802d1bce1a44185400983b215e400487bc88bb00b422e8de69b73013c1f685c703be472408e820c88bb11746d4cdcb0522375222ecf9708ba00b43b7445d8d22050412591831b72225c6d582a31b520c4c188845c9b731a440a0924a9b6b074c9a749af935e37b45e74da5871e15bc1f94d05a442341201cc061007207540474d5da1fa1de43bb89a10cce1ac46b58e2c9a8b2efc3908b989a8322e46d34d3d905e34c2682cbbb0f422eda669c3b3051e47425a4ccf505ee337a472ce73054e33d2016c8e50a761b0c11787770ef21a0c333802d07f2171c125801f2afa4cb43ba8b4919a62a8c53e8ec50ab21e8474b87671d35334e11787770ef21a0c333877519a61d9c3b28ed91a032a8c3d08ec499a7092c76b8e97276236642ad8a7c969312142e785d50e664c42526c28f24c928be76993b11b25265e6c793b11da123ee74b904d09e634f2472c3ff11f60464125868311c923ee1258683254237bc28f8d4491cb0fd49508df087370ffc1f6839a856b1b0c333426d8ef21bca0a0c14104da0ad240fc24b0bb2171c282898d0a050e6e08e8121060d0506136839b028201bc039812107ea0ffc190445d9b7e147c6a0414184da127412581410ca219642c286d11d461284743414187fe17640a0881f023a045c06241418496013c24e80b307fe0fd41fd85d5045e00cc22e881f023a045c47290810282067c356481f84da0e6a22ec26d02420e6e1cd84b309423a7a1cdce7f094e3a0a136c26d0736117440f812120ed207e24e826d0736092c0278075016611bc1ff85d9045e207c08e8117018a00cc472916d25ed239612583ff07da095412d8687060d207e83b845d84ca379a136c26d04ca1314743439b99ce09b625c845c845308a4386839b0c92207c13648a588de092c1ff85d907da08bc08e80b302420314183803322da095222ec265093a12ec678807526e2092c13284bb19e2127403a804f08de08bc24a825b1c6e099c2598eb484cf08a41b080b30392119c1ff85d9022e04746ae8d31018a01940199081025e36342ad815a84cb08bc341826684970994125849d0e261172125c24b08bb11746ef471180ba073c354424b84fe0994156824b045e125434487111bb52076452808c8e2b22fc1dc939c8e231c5401e8e711d92076c38892408e2b00f438a8e792636490238ac1db27511ae6359808109ae46422c8c03d265112563bc877708de58ea125c24b19a51176125845d19a50bfe3bc95290de60bfc2738cc300861f8222ec45d04ca0ab46f3447d8ef21dd495d445d84fe16421c1c38310b90ade98d8d6084cb09946f386c5045e1a0c13382b7092a375412587790eee199c23e8e7f007a0ad413f86b91ca20fb41fa87670d9e11745178eb08d7338c475792650b3b20741dc8d1c88fb11f425286cf14a511f623e8e971c9a0fb41fa87670d9e117474d82b5145d11f623e8e2c892b09946ea824b045e33c415b86830d8a099c3bc87770cce125468082b519be0fb41fa87670d9e11745178d04892b336c23ec3f507f61ccc1ca83b31449099e3bc877708de563a132cdd504ca092c13f847d19b6339c349866f092a33ac24d8d01072a1ae4349827f04cd125613f88cb00da1a4c24a447d84fe11f42c8c3a51bb511f612586b505863754132827f045e)) (q (ReplayFast.packedGroup 6 0xa8419d8e5085ef39a4341814104961de43bb822f05ee4d2c3338e510542268217bce6907ea0fec35186a71d5e334c718426784ca379c068c00901a2099c73f87ed1d1d099e0688de304ce00240a0824b0b8e17541ea8eab1cd20bdc35f88b922be21646c293b11d5a158c3de42f785460a4417b43d5856e1fb467c42b789924b046f7426784ce0ada17bce51062638c215bc009010a1ad40a0824b1cd20a9c2698bc2856b0a4c02f8f0e84cf03443f68e77054e11bc0a0824b0ef21ddc11782670d124ec43338d930d1649ba133c2b71da503466f180070cd61ad40a0868d01a209ac04882b51c9a337c72493d9007a0bdc35d915f117e0ee43ea88591a3a099c73042b59bc60344048826b0d1a001c15a82f722be0f54003866b001205041178477054e1aec45b88bf21fa0ee424c8e930d12125446f8a4d1c59126633581410b1a050401e82a703b6216468e86a900b6099c69d81111ac9099e125822f0d124ec413344778496399473c8859276235f21eacde3000e0344346826b056a0bdc8af86d504960f546b08e6487ab19ac15387190baa171c2b189b3135d0bde346866b02824c9215ac0070cd605049928ce7000e19ac0a0824b0b8e17548af858d19860bd470d868919fa15642b1847b0dd6304a136d15f1a8109ae0908dce81a3378c00386e104960244068804f00ea132408b839b114a126412c40d19bc61a34003866b0282034467382a50d7622fc1dc939d1cc903466f18007028219ac4178091065a1ad49ec92a9117222dc45f915f21fa0ee40688cc31a4600f438887e11a2201fc01e868d000e1b840a0824b045e143468d86b322ba12548c1916f071e1a2447d856f266e34ea068cde30dfe0342133c4951ae9034619683ff07ea531a048c0091bbd001e004824b04ce39fc753898d05ee34ac728804304d63a8c00382a31cd1001e125898d1a56010c1358ea3000e3aac0a092a91172457c15a40078496001c67591b505b62634695804304d63a8c33782f71ca2050423c84e70fc2217c8af87dd117234646ab831d1c620a349e2400784962634695804304d63a8c17b8e5102821de43ba82a5000e4aa475584792576139c71887e123da3e4a003c66f049626346958043028222e445f915f0fb60ee41ea84810122023416d854f0392001c02e80d11b6207ec0a795511b0909ae17b8e510d0e0504136826b19d611dc7188537236d11de3bc87750516017c7c987cd21fa1a647528eaa84d7092c1ff83f5099a3774134d2a10645099e0a0824b0ef21ddc117846f04ca09a47438ec3131a1a1c17b8d31092a199c72b80431c6e1a2c1358cf1009e01d4264826704b509ae145805f270e3e4a134c7790eea09ac13482f71d163b3c346812119ea00f423b8e8b0282092c4578ed127624acc6c748afa61a490223bc2f702422392134c22f04d20bfc24a86870e26132466742ff9b9e0a346e5426984d20bfa1eac141049652c40168035115d0bfe1ff83f5045e3a2c3438495064509a60a0822f04d20bfc7e68687092a233a17fc66f02824a9c72f42b58fc2139c23c42699172457c0a0824b04d23b3c4c68d39008621649208a2e84d322e48af866f0282092c3468bc3099209a4343847905fe139c01e847e84d3092c67a88590faa265a016c7792c490026004802d1bc507ae8ac858c80131de43ba82b51d4a07ac125826909da13bc0048ec3131a34c2004c2b507aa07ac13484ef00110f560f5826909da13bc016881f0fd234d40888b4884d300b440f8485028209a2004c00907aa144c6a582a31a9d0f56004831d07aa11dc71282a5021e336a23bc00905260a340878cde87ab347c1468d1a856b144401681eb103e05043bc8777045e11e476784ed07aa3b1c3418a69056a32521eac1eb0a2200b440f84791d9e13b424281410d6a09a62678c9483d700b440f877908ee3a1c34183d5005a3a0c13481eb08ee3a1c341802d1d06207c3bc8777045e1a8433388bd1a4e13c453448bd849611dc7438683063a38b40048e1b1c9a0a2c0878ce683d700b40f58e828fd31de434391a488ef00b474180090a22144c7478d53063a38b41488e6487ab1bcc74540098282092c5e18009117907ae2898d52801300240168141049608bc34181eb1d061de43bb89a10cce1a84134c5111d1d07ae341824b0ef21ddc11789b505690026016881f0282092c3bc8777045e09a41ea8683001213b44d18bbc80130f5434181eb028600b40a0824b08ee50f43bb87310eca0d8475f8e6d0ab6002223bc1430b8e17542b58ebd0abe2f3a1eac02d090a050412584cf178509a6016881f0ef209a4ae48eb884d307ac0a1802d090a050412587790eee08bca1e82690d12156c5df89a707a909a60f58143287a00b42428141049609a435a84cf0ab62efa134c1eb028650f4016881f090a050412582691926157c5df84cf08f211da134c24b09de2f1c2af87e91d9107ae12585c70baa09a49d8856303d5324e1258ed1131a34ea4d1c9a3056907ae0f58269005a092c9d88ebd0f7b15645e7458d8086163223cc7792b9107ae1258269276200b440f87790f7a13b40f586830de611de341824b0ef21ddc1178ed108ee199c35085111d9d11de2ac89a683d713bc276824b028222f45df847708f207ac6498d312a26330a649c24b192507ae125814106ea07ac649c98d1bd5) (q (ReplayFast.packedGroup 6 0xe542b692ae8d73129c80c456d9036225479e4499a25a34b222ec22b045a1eea1eac56d0d7212640fd8031003e294c237853b09a202b40bf86db07aa117449487d59f4a0764805449989321f5240ec34127f51fee1a98cfe8fd30d0c12183048fab15b435c40a988de11cc054456d87aa17cc87487e90faa1b6c45187f511da15b43a68b8f2206203c0a180c70e321b84a9f8a7c8fd31b6c3f488a30fea23b45c784f3101d1fa61ea85f321d11f561ea85f30fd218a430087d48fd31b6c451856d0cd629723eac46f08e618a4301860714c202a453746db87aa16442f986db0cd6228c87486b88db71b6c53e40b188de1b3c05884d28db70f542f986db0c0a18a445187bd8fea23b4388c74d0aba440a36dc3d50d72164680d90270c5618b46ed8dd922290f561ea8a5288c3106c2304483885e114a1eac3d50a521b6c35c85910bee120a2c8c1fb0062007c24c817f14d229f449c859123a91b6e294846f015a134235cc65f0cb219443318ec48d5313c480f46a39516167c53e463d88321fd44769353171d0f56294863d14fa0f5433dc52d14d119ae3fa88ed1c6a1d3231ec52908de13442d680ad1271164627784ed08ed15b63fa88ed0e9a157c881449988e617d424c85650a1b1c640a191cc893311ccb3c44958eea186488a448388e253ec28286e108f3031c23bd26d101d11762ac855b23990f5623884730bf6158ca2985050e321b840638784873719dc2b6430b808e19f414a914f09050bde34784b906150ade36b86db064d0ad633d80490ff63d1a14cc153029a2c32136c05d0076073c14d808e84d713bc43642678cea1632132c2651f6a15f481942658af615e47dd424b84963e842ac8fa8849715742ad902283d7144c7c640898cee02220a0c141206e12b48144141897e129c81540d181a23ff414e8ff481a30a6414a900c81230124240408985d20a548e7402d912e36aa004c419223a203a003c6310f61000600385290002021404882650d72002404882650002001c0a0802d1d0e38dc01e867509da017c23f88650fae02341478e70805b002400081410cd600b415a8e2c805b001c0048001028216448af88b910ce00b41538e28805b05040008009000e4c6c2c8400981220994237800102821de43bb822f005a3a2c761803d01123b3c35586670d123b440048e3b0d260a4c02f8d32801300b411787770ef2024423780891d9e1aac33386891da20004745803d02820c4c18e80091abe016c40e4089805a3a2c04882651d860004117868d011238ec24a86890faa3b42044c02d1d1602441328ec3000200f40a0829327150026004809104ca00041178e571cb60a4c34384951c49002604882650002001c294881f054a11e47614001800e14a440f800907fe0fb411780010d06099473f8ceb1a8607ac0168ea7060e13b40688eab021e0222068c7790eee03420f5c001001209946758d4305b639fc34180070a52207c0a0824b045e1fa470d8ea71a5619d4276858d10be231c3bc877724fa3aac068c6a114d2199a000c0090002377a044c5151aad00060038529103e03440f5800108f233d2000c001005a1de431e8ece805b001c294881f08f100060038529103e050411780011d161a1c3f4802d092a393416d8e2d051a47aa000c68d000e0504125866f0d6e22e48af92df10b2000464993b108b900060a0868d000e19bc35b88b922be4b7c294881f049608bc920800104ce263434387e9092a347c0448d1a84cf34d408785151abd07ae068846f000e14a440f877907fe1ddc1fa822f1d861a1c3f4849520cd034606881eb1bce376c1338075045e1254344824b22ba1acc967916e84cf37bc00384ed0cd611bc294881f0ef21ddc11786ab0cce1a24133826b1c81099e0038529103e092c349826705222f22133c14110c6050423d855908ed07ae068846f000e14a440f814104961de43bb822f19e233e467386ab09da199c3448cfd03d64b1445c915f20d907ae678869319b60c4c0f540d1800e05040688cf119ce1a341338cdf04da330c1cd92de84db001c0888515198d099e00380d119ce13b4294881f04960cb40f5d3d9179103460038529103e0504068866b03d6099c41782f7021e0adc344826d1a750bde19686ff07fe0fd41934267865a1bfc1ff83f504ce043c1934267865a1b841ff83ed060e349c27882eb181907ae0038529103e0bdc344826703d6045428a8d5283d705040038529103e0bdc344826701a21a340f58141000e09b48af92df023634ea136c26d20d90e6e8af81ea84cf171c2ea8e4d1cc213b413342f781a2013c37f824b07ea08bc24a8259056e0bd489b42b7809e092c12c82db0cd6001c0a082b71a4e13c46d388bb24f90ade027824b04b20b6c346866b000e0504276927d118a07ae45c92c481a3013c00386d50282092c743867509da034472b82b704b2386c16d81eb1a610ade3448ec9000e3a1c2768529103e09ae2e385d504cd034674380070a52207c2e385d501a21a2476482678ac6156465240d18282001c294881f192a0cb437f824b07ea08bc24a91371c09001e00481411bc6001c37080d104ce0bdc7518e8719e219d4135811d1a7a0ada17bc26519d60e6c6a1426781a200241338ea300120bdc36180091cd21a0c12587790eee08bc33389b5049608bc3bb87790d06199c00f93690012) (ReplayFast.packedGroup 6 0x11bc056846309a2134c1a2853727562764a9c82391fb5117e4a6843d0f56117c20e89e10d7202c44da89310d7202c44a687ab087a527422f841d128a25242318651003e0d8412d82390c4e3f5c0568537023e34847b58a6892931eac21e949d12c52516328801f06c2096c1ea8fe3128a08e44a4494d929a254c3d0849492a702844b288c507a92536328893106c21ae4058846f0cc611cca6b8731129a26ec54187210b3e404c54883bf2c9228aa4a6c93108e6535c05088c50c0e253449885e508261e0447a88750c52526c33d494d8e4229f24a0c8eb1acd24c63518a3f12620f544a694b48c5f3ba431749318d4602843cf89410f4224c24a6c41f083625324a8c6eb1b9124c651f8a0912622a8a4a0c79f147228044628931887a52b2351c0a10cbe196432886630d4625044ac46a39412028432f86590ca2198c49889410d4524c6050865f0cb21944331893112831e9c7624931926202c420683d512b625141e4955f08a627444a8842f128244044b2493181420ad42398a4f0f4e0f54498895329ae29224b9c8ed1acd1a8e206895912b625cc498847329ae1a8a4b9c0a1056a293c50080b1135a0f24aaf845313a2287c217898122022a724adc959014211cc42888ed092a256c50094d71ace29d24adc49510a223b449884730bca4c6438c92250d45256649883d50142266c4ae895b0bca25cc42888ed26321c642cf8e0d12b125ce4cd83d5056a254c0588945081a25cc1e1955e933724c4018802708e633a4211816b1346266c38c8d8b07de0d4c22c81e903c652cc2e081c7021e088a4d1c0a1056a2654527499b926210342f2931911ee215c4b9955f0786292405889ab0b3e269a4b9c3d5144a266c058897312c5266e49883d501420ad42398a4f12a633a4524497386a6007c0f9842302d654ac1c28001222125b622193a6926310341ea82b508de02a4b2489731426254451580b1085e266c4b6893108aa0f2419789e919ca27024b6c46f2c9211cc4a894d71432028450f884f10a225b44768d6713d125ce2379649015210341ea82b50ca2007c23989a30bca25cc52b89650162535c4dd8a830786557c42888ed2632359c38c89af1419268e20683d501420ad42398a4f12ba02c4a6b8e9d14ea557c42888ed1ace28044cac0ad298525ce15a897313460ef41e189f3016226524d1c6070bca10ac206846f08e211ccaaf8dcd109e215437088f910ea3df431487330a52164c2e085030cf525ce30385e50152103422583d50142268c98c871912e6557c42788f91efa1ccc4d9c7b10ed925ce2f2840d07aa268c3c186e126321c64303842b056a11c41e189b30162254c0b5913b25e2090c4b989cb19da1bac4508a450c5214a4b0f49b38ca2007c4a289afa276339412c49a388de592405482b511d623dc42b893112da0f0c4d18a57016226ea4d1c42b11f211bc239860719da3df43998593244e1704884894092db23e4878846f2c9202a44a88a2b02d6181c7be92f10e6625b42cc89a183124392498d55f08a610bc515492d8c0e3df2494c2b904b5231e29d9134814302843cf82b514a621b629d863690c7185c2c9481f8e621dca36dca690dd6278235cc2b514a515b630b8594856b0ad436d86b910c61964328881f1eee48da15ac8c70b4a0ad443689290db6351c4ad856d095a128435c892d10c5231e15a88c7150924b632c8651203a0f547bb9418925324a449885a9150924a62d285b112590ad605486db0ada12b42508863093a197c32c8027003e1c2449480b3056a503a494c8630d72045c090865908de009cb2480ab04fa0c92463c4870adb1b6c2b68863093a196432893f7118d233e15c86d08db728fc46784ad0db624a415ac79f056a4072467c8cf0db724a43cf84a10db5231e36880ab118d24a6494846f206a128481349978bf218ca494c6b910c611bc49490090942401a33bc6771f2924a62268929103f207c2b6c46f0ada233a40fc4a1103d24a632c86511eee24a42508ff6925311bc7fc46b98d7211bc25084b320511ae623786b9203523ee174808291cb1114a7848df947e1e9455148cf88de4062463c65f0cb219443318ec50b6224e2321c0490c85231632f86590ca2198c68048bd8f422a8a45dc343172d21b65398a850b4229d2054c61d0151218e43184af10cf1284778486388de3bcc23784bb20311ffe30484310ffd206e237847327b516463028848892b0f544b14141888a088a050c3d5014217e44b140a190360f5431b80a10282164424a88670cbe19642378631099e1c2430b876710c621b4452c51120a1218e32f86590e1211bc81785151f0a218c4b1486d8a2614447c588630af2256a433c46f205218c426786170ece49ec81e486388de133c2688031003e02b408788dd0ed2554a40dc53b0b230284529414183e6254c29d93ac814311bc2c8881b0142050240dc46f1bbe128c15a8de68283206c431846f056a0502431c47108e618ac31685dc9037164423784a1206916462c8846f0d710f561ea846f056a206c80c881f895a407240dc3d509420f5436dc46f056a15b625c902a856b127432c865108de15b436d90350da21da413f8003206240cc804870d09763bcc15c8fd506d60ad236dc4a10adb127432c865108de409c80c86d10ed209fc0019023204a401c386869b095e3bc41598fe900da)))) (q (q (ReplayFast.packedGroup 6 0x37fc6f3876904d2294c5cb8dd484d30fec6f38dff04d20fe415d87670ed20c2400083ed070e171c2ea8563188a13ae1fd83f5076600041f6838714fa20342ac8e791c8213ac76b480d87f60fd41d98e651c5a13ac74b430980020fec1f6838705760ffc2ec85cf07ea171c2ea86a702364e4c6b78309076a0dd42b1850b154646543f68e8b1a6a20342ac8ed0901b2f8c58f80cf18791fb65f386eb18810fe66f38dff00020fb42e383fb0baa0fe46718cd70ed20e1c67e836b0ac6332467344eb850613aa1fccde704d237fc47382b104fe00041fc87ed1532203470f47ed80020ffc1fa84c1095e3f5c70993850fda0caa406c0011c06017c70593c71c1d0fe66f382691bfe239c158827f00760fe454c8767149a205c73d880d1c89205e01d8767149a37540ed8b4906d6205a526ce791c823b5c68e91f114992d2672093dd1c5920369c8880d1a392a666f387691bfd0fe654c8de71bfe239c36587770d4a1de41fc48e78002239c6e34a99895e377a53ac1db2b2d239e473829b1ba9239e3b4800107f60fb41c38bc71be60dac5d042699bce239c3bb8dff177a1da4000877907fe0fb42e385d5153209a433f8563060629d47308b4919be39342ac84bb186929d62ea85c70ac600045ef8a75178e2e2470f8e0f097635125e3c5d50b8e158c73c8bc71a892e265c482e91d163b4425d93ec97132e345c4836b09763a4a53acbdf0002338c66b8a7527a233f25efc00117be338c14a8cd684d31ddc3bc8a9904d2196c3684269803e1ddc3bc8a990cce1a9c1344bdf80020a5c1508e0a84d30ffc1fa82689533007c8438a98978f399425d8ce2977b00041f683fb1779239e6f38dff00020fb41fd88e7177b1da41c348e79bfe379c47380710ed22ef42ea85c70ac6376c6f98559186a12848ce8dde91cf37fc5de83f507da116c2e785c70eea17543b385970f6218c462485d50ed2171c2b1800107fe0fb429c88e706062f1c08e8a3e978f2f7c2d08be291cf1de44734bbf878a4d6a5dec3610ed22a8c02685c70baa1d9c839876907ea0fec1da8a9d00022ef45cb8dc6977b17542e7859707f60fd41da8dab1c52374c73d4b9786d637ca5a4c0011c92381c1b58e60954700045518e0b1c3e0db46b84aa3a3c60dac1b78d7c947f000451f8e071a3e0bb472d4a9d8d4e0acc9c94a998d8a4a6a01bcd7b23da00da003c071016604841a38006855f0abc9c04a91a2365262545c05f1d652a1613c8708950758544284a758002335c1748cf4947f000453a8a3f1c3129d617482e71a69298600083ff0bb20fb42e385051bf9294e0008dc68ceb19d402482e91ac528fe1758d1687f30fe48c84a39879628220fcc01f087e0b3c1a9911123a607e41f5954f00665874ac04a2f8832033ca534a198a0a1932506c01f01ba51324f0c01f01ca4a624dac01f1dce00cc06c817c92c70cbc606493f803e1a1c72c4939803648d246fc52f192922f61528f2a81630f241978456803f02c400f47ff865a55da36dc2cf0141197e08594f48ca30d4c9494503909e2742238c10b088a0ad6167833b064d02a620383cb08a50286222940c8063187c0a0401f856a298436d847114a6007c2e080311271007e054801f11be0282238c0a90282170430f8a5308e224fc2d38a9088e31e9405480a18c4611c40508d510cbe194437d801f0f6228e2238c65f0ca211c429b85030a0a03bc37a44838816120a36dc01f147d19ee80581d51f49007e893801e8cb33e1c81d851f205110de21b938e892b10e419c913688df03ac18043d5831e1ffa050c8bd0929009e3d085bc803f028454c801f117a0f5200fc96329360d04050867b0a7a107ca2086db0cf61964328846f004e007c4f084d3015e096413e91d71369278632f86510dea1964013801f0d9e13348c4827d2cd226d245ec0a91179231621a8cd48d7310f43cb467b93c219ec51780c70d7219ec0508a9908de526c4b185e70c0a592c3fa88a3118a13440878a18918b028454c8629141a231250cca1914ea14442898f8a945f28bc283467b8cbe194437b867b0db640e2417c675105d19ee050867b153129f60008e0f0ab2387a512c3ff144929d650c846f20523e1428a902e94e703bc2824a6f889a403a534d05920ca0a2c7824a6181422a6252ec7a527bd295e729963e949f228c874419785d2065a0a0c10b02812926afb94b8948b13bc2768f6094731b6c8274a2f8cbe194437a4a2ba0363d7481c4a2580020c0a50fc41505d6080250cc65f0cb228343844a13883e116a506c0a101522a62504d63f21e62742054c0b1015224e649c85a7151528062f3840b114d27ce2f2840d114d27a6244934e93b310f43d5949c848357bc12049cb8f4e4c624e0c52d0c5126ee2248328935f110c3aa958d266926b6000935693571cbc70649a782164c5a4d1c239065e41924cdc4751f412606a1a88f707b638f24b2c7211f51206e3908fde88e7063c7cc403188de00c40138473103658aa4aec61303de1504710963e92b7106ca394959889253c24a9c5ff299125361a9844319b925262528ef6928b104c88c8d66926302b40f446a3a23607fa331c40d267d117e07d821481631a8c51f893106c20284328801f0cc611cc35c80b104b6117c4d689450f3e0f544ae94d714ea1cc439090131fbe0a5411c9001067227624a2c0a10cbe) (q (ReplayFast.packedGroup 6 0x34043d38c588ea31d44383965489b317e426c949718e513662fc84d915b2340462c8787198e33746368cc328262d9a66ecd0118b217e426c8cc71a1a516c5f98617245214e463185bd11e621cc66e85dd18d1331e319861b0c2e331a26cc4d91a1b1e7c6808c5905fa1e8c63944d9a8b62fcc2fc84d918d2537c0b68ce1018e318c2f785bd0dd6136c479887309f614a49b24d098f520bf226cd4cb184a516c5f985f91ace23cc43984d919ba186c5b344d98bf2516c5f994cb184a359c47988731a1a31b42a088eb0bd607bc3098d091092318c26c85391a2303b42824d0d8c2e3372684c61303de1504a3f4d01883e52d267ec6eb209d33e63cf95d899eb040c00f4cf184464f9c4084cef887652f2675c5e50c5133a6206946b08a9339e3d280a88aaf177c2fc85ff18e2318c29686050f4e10342ab493f859e24fa671c2cf056a0cec49fc321223e24fc1804c87990e53846364c8785fa2cac21686190c6617dc63185f518d210640f685df0c1e58fc2a0821715b2062464387fd259a07fa351c40b0d46120a66fc7f511da561a3e1c1430f8533762f586310a5214e429d8c6318ba136c3758cdb88ea13d266bc4070796114c4b9c97310a117762ee8d9f15b1334e87890e48bbb53fc61283cb0a8a28842ee8c730c3a1ea43a98cd318e2165c475818921e243945b38e4b10b2158a2eec54503e61034225879f14421e1c21787b108a6185c42888ed1baa1774a1887190ec64c645cb85970bde01fc63184e10bb21592669c5450f5231c42f289cb0e32158a3cac61d0f29331e5b38ad918da06446634ccf885e101c2f987a32b49332e30d9259003e0882663c615086a085c40087f5198e31a42d1943318da2cac664c617132d331e30a8435042e201c48190f1109e1e8c2068d0308a61ccc1e5876d0e5e3092661cc730f5e330c2d18c6899871e7c62c963f100e240c6818733081a282451c83cf184a46ac5d786cf0b523172649c7f511da1d34889878098b714fc2b342fd8bf252da01bc4b7006d0bce17982fd080512ae5dc87a317b5029e01d84ab24090276053809d00650a2e1458698986b010c24048c3807a12dc02f88c297c702fc028801e97bf0a9c5e3c4bb27392f161118bbd87ca08325d3cbd70f4e2ee23f5c65506a6195c325868e87231d54677435180f6464a099c13307220d443f5819a97331d543b8415b8e9a056c5c74b978c2e4b522dac6170a8a16d25c6c19f0352283200fc01f21ed2e2600f8f249693007cb104ad7803e49ca551c01f2bf52a6600f8ea094fb007cb0c4a53803e4202526c01f237d28fe00f95569253007ca8f48e7803e48f2460c01f2a4d219e00f8e4290b3007cab4410d803e0432414c01f1ce9205e00f92f29023007c689480d803e2b5a3acc01f1cb11ade00f88288d1f007c7004675803e1d62333c01f2a05176e00f91768bb3007c8bc458d803e4f022c2c01f28e9146e00f917289d7007c99c43fb803e4c0a1fcc01f24050e9600f91f28727007c3334033803e00ca160c4b728d10a7e02a935884d3013c49440918122219c7794091897612bc80c402d88fe4e5c2404007858209a46ff800714a6376c33880911cd21a44016827f053e338c35b8691117222dc8af91d910b2225c6be83751b5500b63488671074a485c9598ce3117222dc6be839523b200b2048c671053a4f741c983fb074a3ab41fc80490ce21ddc8af91a1012235cc041823f0a9e0d8439886850dd63a9a1fdc6710eee33ac67e8db7242e0d8445c915f234202446b980830a9e1cc434286eb19e90e4e1c98dde87f322e471c87631d5d0e4e14e936127ba19c43bb86911b6e485c1b088b9116e457c8ec8091112e153c1fd8d970ec60fe4398811b0d0a0e4a1fdc3951b390fe63bb8d971a1a1cc42c686851b1d0e5609b81df009a176a003c713000d0e4e6c78d791b321a3c33a42c1800e09a43898584800f09a400382c1098a12e467342c184d21ad40008007058236a45e1430990ae0bfe1de955e808b500c2ca40079bfe09a4003804500021ad415f82ff0ef20ffc1f683090ec60e4c83b811d060254c451f8b9487271dd45e283f507f60ec45d385cf0baa165c62d8bc086130fd41fd8dff04d2001c02283b100021ad415f82ff07da171c2ea83870ac60c245d38d451cf239041c98dc0861309a435a858500ea2032022c0010d6a0afc17f83ed0b8e0fec2ea8375070a15940228aa317322e6c2c292a309d5011600083ff07da1ddc1fd8375070a17542e385650e621a14181864b00e2173c1fa877508b61ec4318811d232228fc2c28b8c800f09a46ff85cf0b8e1dd41848a5307f2146c0038763008a39146ba868f256638b2022cdd50b8e1dd42e7851b000e294c1fc8d6d0d2601140ec83692566204442283d1072a1d8c74b451b9b9637546ce839300d2146c6ed430984d237fc00085cf0b8e1dd47cb83091c16380c14886930bb22a8c0038da1118249fa2ecc0011c16380c14885d91b42074c1c992308bb3000470f83fb07da0e1c35a85d90b9e171c3ba85d5000e159c6b8855d186a12b43b792a325d90c2613486b51bfe173c2e387750612001c551876f2546205a003c04d03be001a40bc26900020fec1f683870b0a30ea184c269061201d435a880da58e1dba184c30904d10fe614e82871c510c262c28ddf1baa372c1988d9c84d3) (ReplayFast.packedGroup 6 0x116c20f841b0f0a253c117823123ae09fc32d8653003a00bc36880ad02fa24d4502894312bd255e3758a64929f24743c2841b083e26c400e802f045e28144af80ab02fa24d44a1c14d1f3a0ba47cd491d846208bc31790871361246608583208f0b01643c29120920f12d48a04785920e1e12485ca691e460a1483f49078cc2194c48589070cc2194c11882810dea3fba485c22f0cc2194c37a8fda8f0b107c20d89191216262c4c889430cc2194c11786f5201e3f6c69c87849217106c11882332b3e242c0878320923308c41178919057a262a48cc231045e0af420f84051286118c2f986610ca608bc3cf880f11ea1f2469e82009217198493a822f1ec2403c2318fdb1a721da44de836b2095241e37a8ffe8f0b0dac3c2481b846608d420e96272c46100a14cc6610cb6194c3328ec48123243c0ab8906810f09043d7894f0cb6194c118801d004a08bca0789210166021c2fc941722de02443688f09133d021e12089210f5e503c48c894f0ca600740178665045e05f414c8731010e243c48689251036242a14cc5f5283e172c2b24087805e00740be86530cca1cc414c80871239248629d8638810f0074012849d010e02cc4f742998ca6199439889a513220a644b2491984821ebca1042419476253c3308653003a00bc332822f048217e450289190e62060c22c842512a61bec4ab897712421bac486815313a52486490815314b125de7ed836f2095255e7d38fa90e4227d437589d29233266412085f9292e2814206894f126a2a7c6c583cb14722744543884f0c2e57e2120c94f0ca60074017866502fa291c3988919140a09040a98473829a255a120c025005e3ea43908a7f0f520e4412081bd142e11cc4bb4a478bea525c4a7893512be2a7c6678a04904f08c4012802f046a06fca8581c285e323cc47b882710ae0bc41ee845093df08bc7788edd243a3bf42af89f6923b007401781830ca61994398891d13de291c0a989649b4f408480c851f1f0524664a7891912490906012802f0c3609026d0c4470f3136766ae8a3a9b3317dca234d219fc6405c1b48d209b2f1fd4476956d2acd35f61de8d7c9b27198432980f7084a1bccb134d8f846208d495a494f9b1e253c4d88d81068e28ea6c7c94f04fe196c3298231045e364c05686d123ae04846c74d9384fe196c3298231045e3c24368853b1b1f18e451d494f929e362ea0989829b0b1034228885111da28144af894528b6361453c494f929e10b4206899913a211541968d81140a0f244d84d818156421a4ccc79f1aba36041c88a050c322884a08834b077a451453c494f909e214487888f91b16253c3cf8d5d072228141de8a20929f281422583bd079255b44cc8a9f0f520bf41c8894e933308c4aa28d0303121ccc0f383b7015626626c6ce232a89362e42887f51b161e7c6ae8d81140a1864ab2941114f1362e1178fd310a223b43fa884f21e2103480b87a9140a2a7c6b3910d2a8a29e44af818902da078a6c4c5f5292d361667089dd0b7a29926c0c79f1aba0bf44af4d7da3de55826bccf7f03c935c647687f5082635c26bac73d18ad35c6ab6910d20dd29fe4ab8ccf14fd35b63d489ba9ad310b421789869acb0d2c8a24d63846208d422081b90eb60eea6afc42f0f46335a6aec7a3153d34861b591cc9233243c48389190e42569c690879f0f46244c1c8893a9297053c0a9894a9aaf06b44474d53882256926a7c61d2b8d27ae4f583c1077a24624f5c90f078a27aa6a5c01d005e08d41178387070a1cbc0bf4d458a6a18da6a0c231046a1d6c1d94a9b930e439454d4947937a24340a689469a5734ac6984d3d8dea34e269dc5111f0934e669a8fdb05ce3ffa69ac2ed05d63f424fac9f50e42296240dc239103534ce2888ef29a6308c41178fd31fce0a047fa4d2b846208bcb0d8fe49a4f10fc1954d23877a57aa690c3bd2ab1346e21f82cf064e07cc212840306b20d6c49f80df01e200ca052c0a5048a0af268bc6a52555344e13791a69987188c9d78ae68eb30c9c3ac83208d6f0d4c0fc87770002289435b8386990f1d6c61147e78fce085a3cac5eb1045177662c87a718e231645b3855718da183c3d4861909b22cac0f69411190e15dc63488092346318a2abc7a90c321d4c3ca94970c6e170c2c9859700fe14ec95f44d99986155c2ee8ad929663094a6f8c691ace23dc42b88f510ea136463885e51a02316420386050c52167c2d585290a5a31b462e8c63015a2e2c09683e5065a53c422a842d16cd177666185571a0231646898c691c8e309468b842517e617745b38d1b0152347e21789a718e5346e26c8c710bca340462c8cc30c0a155c428885511da21d4aeb85bd19d61b8463185290a0d17762ab8d1318d2391c6128d0118b20f2c20385fd198628e463685dd202d345e2ab8d132be631a2689c4d90b5a31c2686c445021608722abc55716ce330c26c8c711a0231643028d0d01d62fcc20480ed134e318c63985e30a5a58ba686c32d0aae2d9c22284d918e2340462c8a2101d603b44d3810b02822fcc6318c73043a170419785e30a5a2ebc52e86ff064e3a141f489e1026e1162663c5e3085a1e9c3758ce88aaf340462c8cc70bfe318c0758bf30dd6155a663c4d918e2340462c8d510f4e03b46318bf3198e3376b0a88a2998f136463885e30c122702661c4d918e2))) (q (ReplayFast.packedGroup 6 0x12aa23ec43f06760b3c190847d0569338e21f83e706b20d6c2c28ce28d6f108435b4d5d815a079a695c61d1a55352e38c88eb263135061de86a29a7b102c427885121e21fd487281cd03fd34e6672945885e700041794a39880e28e246fc52d11bd28be2f88a2e853f000414f4d3783ea4de24d7c7ab135d234e1f788d29a6b12cc8364d318782566a695c1ad2b7d349e0009358934b1d544d2428b80be0a2a10dc61504350ffe1f883fe99eb00049b54b2b89b22caa1c8c7a9072109a63418268944b0fb45124ced89924b0266bc4192b0d04fe9f3813e97eb1ac473e468f887e1a3a0a4c0470291146e19f851a97131094af148c1887e2302566c42317112a6e1f78e80951b1e8c7ee4a878832530253fc0411bc129ae14d8acc9053188484b43ff87fe20a2534c35b0e2d2966abb884e948f213c0544a27887a1eac1944a1ba49e33d498b49dd86b2067c90a481b88ee257a3e1c7c314762774118849510361dd4ad84a17a3ce21423e1c7c313b927fe22384028f8727fc1d8c95f045e0cb41d88a05141e090454a87c31441283e2058d7c93ff0cb46c9446f884a11ba4fbd03b204213b482449f58a76481a4f7c34b2bcd27ae2f8964293cf08c41178d311a560a541448fce93c729a414082971e25274e21695cf1c2d206e21c83391035272e20581dc936f10bc3d296368f3718643cd499f846208cc6934987848228ea4a5c40b0be207fa324c71f0e3a192249dc4190f4e0f0c22947c392be281400e802f0f8607241e5814d02fa3e7a3e1c7c30f4e28144af840b046208bc4c3899f1ad2355c49d8d9710a2252a4cfc4431a81261e1188235130e1d544cf49878f861e9c4af8a050482102c6b489cb1276261c229845507920cb46c089b6930f261cb208d690f4e179c205822f109e214442a90f10fea23b443a8a9b0432439c8868629031203ec0a185291af1272e3d38a0512be1f0c6b48241089608bc4a588510f6235c24a5c7a72b4624b4399840b0462114cab683b71002062487289828f871e9c502895f0f8611046b1894b13961ccc4e9893b085e568c49649d3999e169c54649cb846208d41d9494b88822186118823527451f0e118823517e90e1638c894a84830e144af844b0482185c4e5886107ca209c3e148619aba21823e1c22f0f862a7a4e5c7a90ea636824e3c40b100243c48f7884f065a11521d8c42110c10e161d886190f520e14a088935150e168c53c438587621ea430c895f28260e1401780252952071c11882330c6e079c0908d36870b112c12087a90c3252a41f28384928f048431b4385845e08d41c281430e9a1fcc8788a211306385c54343b1953e112c12083b11a960f944af822f0f86209e1188233065a56c419147c38f4617cc7ee94990e3221443e1838a87632a7c4af83b1104e251a4bdc5391b31251e3d1842f089609041188235045e21841f289470e320e2c0a1874d0fe623e44e383b31442504c679897a938f196c33287330ec21e2ca1f860d12f5251e22582410f46218421085f31fba440c47a87c9171e0cb43308653045e1bd4a098d3912cd209e3d1842f08960904012802f0422209c0e381e302861d343f98ced1441218611a822f070e14341c248278c2a1e8c21785f3081608c411a8861104e0f9439993b4904f08c411a822f13950ec64af83b108960904205822f138e35a44a38a8d130e183c41389d3031235743f349d3845e112c120840b04624facb1887191aba25da4e5c3b7076606241f28217070a20040a1955a938f50fc413c65b0cca1d8480a844b048200941178947151a15e48b790088763112c120895f0cb608c4012802f0cca08d441387611a960f9421083b1037e272c4f189c7019e243453549cb889609044af822f128d271e6a58421003a00ac48680f91ead251e217840b0be61e8c4e34827805e00942258241104e070c4af840b045e251c50d8a8d0be61e8c21589c792ee51143514947928e289c8b1893a928f1e8c217840b08a6213c47c8cf31441209e1188827076d2466ae68216921b186ca3c436f8df217d4a0d40919b020242185c76920090246486801d005e08bc01589c702fa0dbc7f190051f5a251c04882e70a9e3d9c07c84e7204e0c2c80b436f921a271cacf89cb06dd243e3b4959e86df1e14489802f003a05f4012822f0ed224640de8f9f24323f4c809836f121d272eacf87671b1d271e48690870cc2194c6a586f507ca08c41198321021e08bc4ee892f9a72271c7b0490d8f0a0074012822f005624bc211959f16922e2c3b4876526da40146c790171fc6413c174890c937f08bc4e5492f8f0a090411789bf125e275c4ff83cb13973fd47e982e90cc2567c93a900e937f28144df8934938f34d44e349bf8796198432986f5137e567a4e3cf5305d23d524dfc22f0d9e403c7fa8fd305d216c44e349bd99ae0f6cad649a5846208d44cfc443076526661738dbc932318243e2498b8bca272a4bbd47108a511ce0fa847292cb102ca1b943292af2734a9994b8929f18242f384532c86213c42a80c721e221d410c862901f614a4093494b8286597a48cc2310466111448c49258bca520a239c77508924482048c47301222492239c94b08e627da489c9eb122524364e1890d078a26fa489c9e7141e0f2c489478588721e141f6845a9287255c4ee491d8a761be23c2c9dd123a) (q (ReplayFast.packedGroup 6 0x1a9c9c9838f005a3eac242849f04ca216a01bc04b204a37dc67a8fe10d4e4e4c039802d1f5640549f29033093e4d8414a851c805b1a9c1188df71bf200b42b7808f006e3bfc0399393009a4bd421f8265026e077c6ac83a9006613ac11182d50b9617042e68403018a08144da92c3239100de047903d204a00f425b80a71f76017401b8fe12762405482a81cf0cf2022c3e7915f08fe13b4277904d15c23d9201bc0a71f76023c81e9015204a19f402e84b7007a0a6c13680370f9e3d948af91a1058211fc8e7904d09ce0b6c94a90510a2a409401e867d239e0b6c25b847f09ce0b04826929520a201447c68311011a400a053c02d0ade1a9c03e80a722de40ca053d0150576023c042848509a2029a047c02d0d4e409405f8eff007a02e424e84c720660994030807d202a09f415d81db071e11f404790550fa621141e9876920ae11348018311062604ec7c640b9817e3bfc812802d0ade23bc81984a50d4e4b9c82682311bee099403e9015053e0a5c15d81db1fc23e3405c88c2817f00b42b784cd25ea0dd413240a7a07a409425b8bc2805b029c7c6802d017e3bfc14bd01505760a5c35392e7209a0de428ed00307370c4c09d4379a04a129401e93a10f9e468447d851f1fc24f2c82840a7805a02fc77f90150d4e40946fb807906220c7414f900320a20aec7f080a7207a4e149739033209a1294030869711f6476c24640a7863a41442888296805b02fc77f90151bee12740169033098e020414f82bb1fc240949ee90551dfe076c81e8bc70fa6465c3b490570c4e16da016c0bf1dfe018424e9015204a37dc15d802d00f20c4418e829f200641447f086970cfa029c53f8671207900b67c6802d0fb10aee6fb8df905360a847f0900300aa4da4abe830f06f2443a016c0bf1dfe127480a852903b60184812803d1bea147c28b851d20a20c4c80182a1178e11f43e787cd20aa457c8d091d927623adc7f0863b073614949bd8551005902fe1188073009a02fc1ba8137099a132c0198105207a07ac81940bf80e61a9c9c9843f1bee33d47f0804d202a08c48129375076a0d6401982bb093a1334265903d2066144c7c68311017e400c7b2829504d50aee026823100e61a9c9c98359006637dc67a8fe1204a04146718297090a12842cc8bc1186e08e460242b985760ae4801803b1fc12f567dd8be31f192a2e1539014919b147c7c648c397c63d9240ccff10d1a0c4c82847d983d640f23dbc7131fe119de090903c8ce3044c7b242978e2640ca145c51f206504ee28f905080db1cbc3b6403ba04a00ec77f813b1f1a01b4113c117207901b609d8f8d00763bfc140806d04d60a5a036c06d206600ec77f8075093a12d48ce9044827700ec77f806d206601d409d903d1b5e4a44822413b80763bfc07d806d20660cb412f8ced064900ee81284bb044e4114812867d0076017c0369033050229fc7b2813b1f1a4e1481e828b11863b0482884e709da0b6c94a904c844f19c4812413b850219f409d86770106413416d82270ce21edc822467185021a4c25e86708f6f4a5482884bb0515089e2738501118640f209dc813077212ec9d0406d80da1284812406d80da3bfc113813b207901b634f806d05024e1c5454671919a19c492944dda67a22da113c5131f1a089c14bc10f1ec9089e140826b204904ee08e81171eca3e3417387d9204904be34f806d072a206443492af1b4a3dd205ec59904ca2f02046c2970076089c7c680bf018e37d4118807900662f8c097813b1f76409402e8467096e19f40468ec10a221f3c16e903322be1edc9318d7309ba02f468b85e90b2e18042a885be85172a2c8f8828a977b075c7d54ba3854e3bfa55cc6b5157204842674ab9899240f455c8ff115770a4480a4ab98626414418889938a2a3e324c7c8971f751d3e3a7835b076924662f784db0b7d13e637584f880071db400187728f1314d4a2946b7843e08742e08bbc88fb12ec9e343fb8036005c0e143d18686519a17dc1f70b0a0faa00ac43f06765424167832104ee11f468d82b50d6e338c37f8cc505f60fac201841d002a504ca2883d11a0a53d43c4898f12322aec55c83fb1579263eb288b10923324645cf85a7173924666678bb70b4e2ed23c4cbd917aa169c56043fb885e181cad943d1934e005621f833b2a120b3c190827719c611f417d83eb080610746628bb907f610fc19d9509059e0c8413b8ce308fa0bec1f58403080a346c15a86b7198a1e2400a8b1324d20f441c8842d173e184c48c87e687a310b430490e50fce2004ab68ba0802b10fc19d9509059e0c8413b847d1a3633145898789067610fca8482cf06420ad435b827719c61bfc6628ba3085a0e3c95294b92526240cad187f3109e201c4c78993171e1d3424189cd016e04c401f81cb07a2018c00a4ba38be610b421f833b2a120b3c190827705f60fac15a86b704f233145d18d531582048c898912f013e1d644d683048f1310fc19d9509059e0c8413b8ce308fa0bec1f58403083a33146b143fb86760b3c6628b5085f710fc19d9509059e0c8413b8ce308fa16140fb8403083a0bec07380db01de346c15a86b70dfe33141fd8b51282624a445a8ba7076a08943998601162647bc47e878917b50fee5dc842d04ee2f245898ba10bde358cad38d53179e2afc0b08549033e0fea6b1cba70722) (ReplayFast.packedGroup 6 0x411402d8037005a411480a8ab9174500de0169045006e3bfc5459015006e3bfc38a9025005a411433792170d7a40cc01690450d261eda01bc039005a411401e90330d2200dc7f8902500ba0aac7f0901526c2232c7d588b9116e0e548ec898e80bb00e40169045007a40cc3489025017a0dd49598faa807300f4819802d208a00e402dd0030546405201cc1150071014e0169045204a012c026804f1eca3eac7f0855b133100f601b87b680770d64a5f4037805a411455d8036807304843ec4037806e3f8401d904d10de400c01690450d2640940298f8d007200f2029d025005a411433788d8807b3d946d98226807700b48228693204a19bc35d88b922be099c7b28039805a4114812811d0236043c81e90031b5e3e3201bc02d208a0a1c01b88b9007100de01b90330076400c8128049005a4114143915f23421f8444f84e705b600f445b90fd00a641345a9805b207a4b7c08d8f6480b7097c676838d1f1a019402d4053805a4114812804922be00ec80193290ced00f60169045007320b481240378076400c33b803b200604540f5402d80ba3eac0298fe1007a00dc77f802d1fe2409480a82830072132c8198331025e3eea01cc0531fc200b47f89015050601747d5803d007200dc77f8375271a3eea02ec02d1fe2014c7f0803d204a4054141936080a700dc77f8039269240cc6a1822f007a00b47f8902500a63eac9d8805f20aa15bc2cc86790ab23dd4038813710d216148af808a80a7014c3509051006e3bfc9a4903300ba018408b88cc80bb014c3509051006e3bfc9a49033007a40942ad802d1fe21a7c9a88fbb202a01c40a18d4304d210840279055071219e41aa835315ae452c2b781c70a3e040c7c6405380a6017401b8eff00724d248198d43045e00f40168ff1204a4054037856f0b323dd4434886b22be465c0448fab276204dc82a85850cf21564045cc351ec902262ad908e80df405402e80371dfe13340168ff1269240cc34f8d4304d2108401e902500be3eac2ad8db51f7601841c4835506a602b40e14061a02a076481e8039005a3fc4030900305121da482b84630c6e3a52030d0250ab6011c01b8eff007a39bc4378a452292189c3b4905680bf40540168ff1006e3bfc01c934920661a7c6a18269084200f48128df9276241542ac8db51f760fcc6ac92d71c4d017601b8eff099a40f49a4903300de07aa029c039279100f601b8eff204a127425088e1206500e601b8eff005a0ae47f84037a02a00b47f89025007a00dc2ce802d1fe2409401e803900ba219201cc0391fc200b47f8828f00be409401e8053206601847dd807f233e358481e9055139e01e6812847f1aee13b42778fab209a0e0c7b24061805a3fc4147805f277101763eb8d1c80a700b47f8828f1ad500e60168ff1051e017c812803d006e00e43e787cd22be4684041939105b6014c81e90550d020b6c8128d7309ce43f40168ff10076400c02d8093209a099c08f8f6480b73fc434c905080a740946b984e7005a3fc401e82c1209a4a549c59050807300b47f89025006e00f468e403789764092016d025005a0acc77f84bb006e3eac812802d055a3f8433e82b31dfe00f480a82b1200609fc11880392066018453f8f6500b61f3c8af91a11ae60224041805309ce413416d903d252a229202dd025007a4e841368bd480a7409401682ad1fc219f4158900305663bfc01c903300c229fc7b2803d202a09fc0448083209a0b6c280864c8073409401682b31dfe00f480a82b120060ab47f0827f00721f3c3e891a110564e4482a876920ae113401682b1200609fc19a4039806e3eac812802d05663bfc01e90150562400c1568fe104fe08c49d0826d1f1a3eec9c28be3207a09ac7b24037a04a00b41598eff007a40541568fe104fe0754046881307724f8c7c6803720664e1481e84b714d500de2528038805b014c02e80371dfe40940168fab008e1a9c03c83111f1a016c04587cf234240540468fe12696131c1cd9032811b0a6c459408b8116409203cc05d006e3bfc812802d1f56011c80180791f1a016c04688650fae022e25d808a811b400c03c80371dfe00b47d586a7204a023482692e7093a40545358fe115c2048a046c0371dfe00b47d58e89204901e6029805d006e3bfc812802d1f56011c3538e6b270a0e3c81984a500c2022c3e787d322be21146ad905500ba00dc77f90150ed222b482b4053806e3bfc812802d1f5637dc81e84b7202a29ac7f0808d011e01e469380530259023e01b812b011b00b47d59025006e3bfc81e84b7202a29ac7f0805d008e0c447378f8d1eca016c05b84ef01161f3c8af87db08fe034c320814880bb00dc77f802d177900de812802d1f56011c3538df719ea3f8401b8f6500ba3e3405b808d207a13bc04790030626414405380d505da41346b784cb0515029e277867d0fbe1f74464885f0dda35ec826849d1add023e7c68f65207a409427782e71a321f7442f84b31af502368128047099a4b9c82684f305da023c8018d19011a1f7c81988c919da4a74828408fa04a3ddc340901520aa0da42af8642811b4094250833280bb00dc7b2902500e61a9c188831d2006414402e903d099a4e149739033209a1284417405d8a22023201bc11d021e3e34039903d006e0174046d291206501767dd8063204a37dc67a8fe10cfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26da15dc323022a0caa15cc11b05630b5406242ad877e0aae1a59492853f0fbc8914299888e0cec89b42978f561ae2145cfc10af23f1a024c6850db201ba00ec01d009109b600e82fa84d7007450d4267803a2f8a04ec01d0139096600e8b8c849f00746654241803a1faa11fc01d19e107e600e81f8847b00744f04235803a283200fc01d003d08ce00e8acc84630074551422f803a294a113c01d1499081600e8a3e83d7007449441df803a239a0eec01d17e9075600e88c0839f00744334197803a2162086c01d021905f600e881682930074408413b803a203209cc01d0d1d04be00e867481af007433340d5803a176a069c01d0bb1029e00e85848123007428d4087803a13aa037c01d072500ce00e803280cb0bcc12c405d80d2496a029c5f70c621734688401d803a014c4f3402f840e08241f285c1044100ae14482951e05009620389b6803b00ac4d8802f003a188c012402b805e01bc51d401d803a26c4017802b0bf201bc0298231046a08bc0438423070e0af4239890f01a6481a015c06f146e009603780531b260194048401d803a014c119802f045e11bc3308653004a1bd4015853912863ffa015c02f01aa00942fc9460804b014c119802f045e11bc33086530dea26c4017806f003a014c119822f08de0094294802b1386275c0308966804b00bc029801d1ffe08cc117846f1ff60174029801d1ffe08bc7e8802f03f63d540128041047a13c406b405d81da250a015c053045e08c4012811d05790096029822f125d00764d880532b3e04bc4d8802f01aa01743cf87c300a608cc117846f00de0074012802b0ed226fc4d28b4912250176037805d00a608cc117846f0cc2194c37a8065014d01761198775003a0094015805c825f26c40298d8081ab014c0178d93136201bc6ce80911475034e08e86530cc2014c6c986f51b3a14e47de894307ca209c85040bf8a6e04b2053c053045e413c8028fe305d21f0a047c5f9245101be0298d930f0900be029802f0f0a01bc20e80c72c4e1b8440d8053283100be4af80bf147626c4029822f005e029c8028fe3011e1f0a053c053046a243c6bf8090805f02fc51d89b1014e261c029801d005e05f450280d30f6202444d282db12261f0c7fa40d39f5a053449a40bf930e0192053c0bf014e28ea05fc065147626c40298231045e0afc11a809107623f447fa830b200235fc1b58a04811f0b9c174847680df014c119822f251e1e1202fc4231715014e1a0805280bb111c02e405380be014c54a405f80be1ea4047405f811e0cfc4d88a3b00be198432d86530cca01bc36880531d8a090430c85f90a7618d2029ca3b011e017c069840d065a18142f2805309fe1b84294852d14ca02fc4ce895e81a710a42158861144102fe2f2840d08aa520c0ee88430e32050c2b48a78811f034c3d88a952b620cfc4d88a3b00be0cb4047898300c202fc82985151f1d034e51d8a9f085e56c419f89b1081a017c047898301a624d45df80bf133e2882069ca3b048207ec19f89b100be0cb4a658a050792361205fc231045e045431740bd8f52413a05cc7c521e6437a053c08729960902049c53b2451023e118823302163872045c3c308a1017e045879f0cb6194c118822f1b3a0d1c02f89210da226c44a38f08811b101c4e9408b86821e7c03282fd130d02265228f5881070f24694405f80be0a62032c6610cb6194c33280651d8901e65158a450d5101be118822f1fc6411c1438ff280cb1e9c51d40618f4e27ca02fc7a1153d017653e808680b7111c3cd40538bca1e9c674404fa1e223e4aa2946f1a05012651f8048809701542b440498bfa176487a4047a2ba58e2021c24f15ad00f6161804f057d00e61d683a9080500de336905c805b00b48229025097200e4812802d208a00dc77f88bf07722f7c80a4039807200b435f9044806f00b4822902500863fc401b8d83202900de01b803d207a132481980431fe200e426e403d807a400c0218ff1005a41143498039204a36cc6d78f65021e3e32021c03d200600e401b802d208a40946fb807300861a2c3489033099240f40298047209a13b40cb8fe1055626b43449055263634d2023c02d208a00dc02186912066132481e868d20a200e481286d70d7e22e48af91a125be3d940238fe1009235cc041924109ce0b6c82a86850df5011e155898c8087409401c802d208a010c33786bb008e40f46d98f65228213b482688b922be12042a791a109ce00dc6fb84cf115e35dc82a8fab00f23f84041823f05b60d843a480ad01060b6c342804b257204e4057915d087e497c37d4047a04a00b4822866f1172457c240854f116e476401c8037099240cc4578d77112e41547d58fbb03be0e5409b88151fc1010e812804300923d947f082ab131a413402384ed023a40f2023c039204a00b4822866f00923f8415586bb1172457c0238fab276241542ac847a807b00e4812802d208a19bc01e904d024240f4276805b0d76241c6d988b9008e01247b2915f1f563f8417a847b23ca156482a405b805a41143498818807b19dc4378fe1007a41441898ff1005a41143499025009200e402d88af20a9016e36b902500921a1401c9025005a411433791411b66139c7b282f90ded00f68128039005a4114346803d207a36cc7b2810f132500f601b84c9206604544664039805a) (ReplayFast.packedGroup 6 0x169410685e50c0e1e8454483f50b4e03b41ee43f588da11ac0f7942907e908365c583e501da0834493891f09ba14dcaa691c2841b254c07685ff04190f761ee94df12110836079815d04190fd621a84c687bb25f42cf897887b328d42cf8a32818303043d086070bca11b423583d91a8e082c8be94df23fa0f9420280c70e3253c43c088eb109207bc07683dc87b303041ec8a7a86170ef418543d987be119c6eb87a10c0e1794236846b10920f621efc16b22da52cc11e81ab012a07821ecc8eb1ace281a017c02f29e605a40ae810c8753228411fc52f0c510566236846b03de208c0ac40c1926e16c42d680c114f5030e2d68a7a81831e8430385e508da11ac06081ef086a212441188a111fa200428d862881831e8430385e508da11ac06083d707be10cc217884911d61e0438c80c312de54944ba91270751030ea7c836b14210306060823f130903062a285fd0f42181c2f2846d08d60fd4427885110aa23e442488ed10ea1e2c1ec87810e661c642b38177018254944e089748183151430f95df0182030c06b43f59a9a196c1b589f119ce28b21b5c5450bfa159430f854502ca05dc06080c301ae00cc248836a8183187c2a285fd03e6087c1118bc501ae0fd4060465b92d6339c4b7451b8a361e32083c425289500be0d394f129e600bc1f783e5020e1164b05823c8a9b11a423586050a4108fe30f823e82c715340d8816326090f4e233846b07a6575a329c19f035208f2321d201021a077c10e45db88ce227453644fd821a1ada013c46708d61bac27e887311e616f401387a714810f76233846b12de25a44ba87a707b9083610683e5021a08745e281a30bb6077a293c6ff01f6149a320c63f088217f410e8223035e173411e80890c6918fe08394ee8c7729b46798a148c73188411f463581a64a2a2edc5cd0111137608384dc847f107c21d823e8bb31e9422945b9893640d22cec005152d16160c492508abf0624ac64525a1f6148228ed4b90a3714544e64005800a4fdc51e45018e9a17cc99144f992ea34fc49144f5a62e4f3441444dd8206034c4a9438591da1fd43a68385220511f630b923e872b03542b2400588fa00141ca84dd00a6299a1cac47d072a18643d4857714cd0e5623e83950bee299a1cac4dd0c6e1e7c914920712c207241ca8984896f1c4ca1c83b6800b24dc25b800509ea17dc29c922928c22a3c2d48a5489eb11f40028a4314da18643d4941109f112de25b85f709e912de26e847d000a290c25b89750c361be427cc5af14b512de27c847d12aa18540f7846d08d617cc42484b70fe650ca27cc9370bf213d600284dd245229442d48a8889d7479c47e44dd88fa14e453344c7812611fe2be8d0287e717cc1f9447d88fa1ea423f85f5296e11f223fc00514a229ec23f85a1151111fe2ab847da82611fc23e44b78f461034235846d03de20c447a8781085e208c40088550c8e18fc66a80a902b21206935872288ff504c2408aa108fe537c8be80c7000a119c3d184b712e225a429584f8896f17bc002846708da11ac0f786151062212c47a88730b7a13dc29589c888ff258430889850be211ac23681ed0b7e1ff4217847f012511f65508985126e10bc30a85ef0f46024c0e9847c8903504c24044a5a44e16543ab838c89032a8453d846d08d617a4240898503de1854424887128b617a4002846708d629444ef852b0dd613d2240c5e9085e0014236846b14a226144b085af03de185449b884901261fcc23fc189259a252a23ec1ef08da11ac2f794cf076111ee236846b0c1a50a46794479834e292a23bc73318ad11ce0569142800b504c002898488530d4c6d1433186621c64708966f0dc211e48e143f38f4610bc20686a3070a25da1eec5bd0dd60f4e479887309f90eb638c87830dc23842002c53b000a18da049c1ef08da11ac2df8809042d001630987af000a1ea41d6809312c10ee6057914c812728f4206879f03de11b423585f907a61e5419a85ef07ba0ee40c883f30126297a1f9c39b0b9a03b48b343dd8bf2296c29d8b8b2452108c5388a3913f10ee6216879f0fce0f2c1dc43d3885a1e7c4008851042e074c1d843b99a9a281a1d8c40d13a10eb63cf81ef08da11ac2f984191092208c3f9884f11d620043a6942d1b0e1e043e281430e320eb41d8819103962744519965f14690ec6aa28217085a29021d6c143039a5514505895b14510de62fc8630800b00141bc43a988da11ac2f7884911d616f44ef4005800a21b21cdc5f722fd00163cf849d0c461ea4002856f0c2e16dc44488d70c262a8420681ef08da11ac0ac8795066a29ec2f7922314cd056621686470c8a23f440088511a06085c94189d0800b1ea43cf8395151212743118013000a0e6c2f585b911161f940ac83a9126e29ec0b689608753119c7d0439b8c1e10b40f7846d08d6208c47e8801042e06242be94851aba24f21cac42d03de11b423585f31512183c42488230fe623f4400874d042e050c0c4857d03c6521449e4393828607a21c1c75f0b310de629d863914790dd605681e486d7187ca274369887e09bc19183f719ed0cd6235846d10450cce21f94d4866317ec8e69103028623d49db92fc8617103471f931885f701ec4744089847a4c9c062407980f2022217cc15d04790bd619b8cc485db0f7417282e105cf46e410042c18812)) (q (ReplayFast.packedGroup 6 0x169c54443d381ee00142ce85e703da11b4235841907a60f745338a890c0621241fac7f3114223ac5c793530c510f762ce8605000a106407b859d0bce07b4236846b10920f743f988a111d6050c5c7862922061e0c06385290e321b8499943d381260f4c49b4335909e00142ce85e703da11b4235859081270fd44c2400b87ea2614005843d0c42088407b84690f5616e4405400b81260fd400584dd1311024e07b80050b3a179c0f68605066a228c4e080f7000a10642ce85e703da11ac2368605106223d43c186e1012616fc3fe8b8f018e0f740a191030e3258cc19a88a30c5214a48d68a6687eb167430480f7000a179c0f6846d08d60fd420c81878b7e20c43fe88f52206061c53d43f58b3a182407b80050bce07b4236846b106223d41fa94870ad10fd62ce860902860f720d2c00b1541030e05581e48127002c061859c8017002c00281ed08d611b42ce85e70c0e20c447a84670ffa03dc53d84191065002e00580930392167430380f7000a179c236846b2a02228c314852903da20c447a84670ffa23f43c383f503fe08040a180c722061e0c9a987190dc258cc23c91ad09f225d452f81a50c7511e6002846b08da16742f383f50126119c3fe81ff028654044008d8c87eb10640024093926e00142ce85e70b4e119c3fe8d870b5a024c5448a0714ce29ec0acc72f2a49024e2ce860701ee00142f3846d08d6540445189c08017167430380f7000a179c236846b2a02228c31484670ffa002c0ac891b0126169c6c38a3513da1cbca92852d146105662ce80f7000a11b4235950108ce1ff4428840b085e114c87381d9126d002e0e4847908f626142ce846d08d60014a8088fd125a179c07b860708160fd400587ef02b111ee2ce860701ee00142f3846d08d654044518629100223f428e896e88f3197c511859d0c0e03dc00285e708da11aca8088a30c5214bc0f6847b08f200c451a4479800a16742f380f703da11ec23387fd21ce050c498847903c5137621d80050b3a179c0f6846d08d60d040a08d0d296a042c32f860103460fa442583270d5a1f1c37f94e70a521532263c72f12b503de2ce87a101ee2a82233c0050b3a179c0f6846d08d6181c2df44598c0a16721b5d16f093601ec45a40f788ce11642ce8a3d144e2a2430184c70e6603dc4c2858506d503de2ce860308da11a407b44c78b3a116451e8a271512180c233879f08d211ac6608297130a1bfc70b86270a49119e22c879f000a16742f381ed08da11ac20c8a230eaa52a48d9921f0b9a180437f8849066a1fcc43c8201018e28f42a6852d0a52299ca108a1924ad11663d3859c87bb00140f6846d08d614021ecc40b0332183c3f343d3834e353a1b5c0050be607b4236846908d6221a135c42501d6083a112c53725fd083630f80d70449004e50b80a8800b00140098a9681ef066470b87b90b0d004e0098960812728cc2d6891a804f14dcb3785048027009c00980928187030c2d685a71502289c53840c3927a249c513859f1255024e04980c3126d024e2f280930f3e1e9c3128a3d083e3b8c49b846d08d616c42d380f704d6289c4be820d143909ae236846b131228a4106c1ef25f21f12049cd4d0bfa1794236846b0126107c8a880c7041a16c42d380f704d626245058a8f03de1824209884910e223ac3c087192a4a176a135ca270f5625f46fd8ee30c120cd450e88010f89083620f893d144e1eac4958dfb27ea3b8c3018335121224540cdc8011c2d03de31c80f68127024c49b85b10b4e03dc544862106d61d4c2a284f50b2503de52a836b151d024e6a685e508da11ac0498989127a290450581ef0c1210b44248a468127353404985e508da11ac0cd81ef0c12212419a884f100203dc48d892b21ca385c2be89150eaa00b20cdc9090b4e25f207bc5a7146a27f41e583b0812717946a781890c0a2614049842d147903863d3840d0bca26044c540c1889209aa009c0270182004c53d917d1a8e537c0638a3d0bca1e9c1e986eb13bd030601380c11542276451e40c18bca1e9c060814302d6281c233846d0e42359c8f0856081831e9c206859f0bca030447585e508ce11b42358dd71092078c5448609034e2612060c7810e32092a009c5e508ce11b406080e10f4e004c5368a8101ee4d142d589e5141629543908d6711e223dc44288570ac202c40a190e31371004e0608a7b018203843d385e508ce11b42d5859f0026292c52f80f7268a27544fe87211ace23c447b888510ae1584058814321c626a2009c0c101c21e9c2cf85e50c8e19144ac8753005a1d0447192970c0a10340e4846708da11ac0058975268a25ac6b388eb1bae2122005c013001611b423581ef085a2124049884f03360e5c22940e1841a03844ac83d90c12289c4b743d992b218742f2846708da11ac5138a33146225bc2ff80f7268a07bc4e289ed10921d4c20b8721110623ac2b0878102861e7caff845881c308345368a41150217fc07991530b564c1c0708a5502ba027604e94d1006508361ec89d9151e167c54040c19a8e28f430287a702da1794233846d08d6375c2b488491a95009e2f286070f420304544859f041a0f741fa84c70bca2a241ee878709ba45f46a394df018e009c4ef44dd9512167c53d44c794b625d4105c20b29be0f9c1f280e501b2190a1eec5a7126d083654485a70b3e) (q (ReplayFast.packedGroup 6 0x12644578b55068222bc51388ad0c0e2e1a456c41d068222b2457c4190932289c21c8609115e306c1fa95af2a420fdc9498bf287eb10642f183f4915f182420e88ada256228c1ee48a591460fe244cc0a70fbd0fc61f8940f1131227e0c4965c8acb4fe42b24899883e03ac23795fd1ea1225e5138cae912b3bec0ed90109127483c103488f8c0a222e8ab83dc9113228c47688878b7a2d5240bc7c509b1121643b81ef09b6148424285930fd314fc42447e58832205a169c243014e1fa416987e4910b16f456347ef8c46598c2d887ee91072cac6968bf291032bcc2d68cb690ff228c3fa8b551a5a2c0a1fcc60507b9037e1fc80de90d31e9489445d9885e17621ecc43107b1009e2fd80268d0f1e9c49240658d0e019237bc5e71a7908a61e589bc80d301a411440f58a5a03d21bfc37f0ded1a4e21f869289871084a404037852200da152c4c3054911963ec84648fa310b43e842f5859e0bd2433c43f1a25090621f824090cb10646cb48618832337a178c40905e11f9e20589768d3b10b43f342298d3a08a2421c4191085217e215893a83f310840fc42a5854a4ea242dd0e710b30764241484b8856347a422c7a5195d05d61e28174908314b42978c7490670534b2e482f8a5a3202373cd2d17fd196e37186e70cb516fe881870d01972e3c40780cd01961b8c37385be8397102c87381cb13a100ee01d823c905b2bec6c38b588097039c02583048c3f2ffc59a84991905087e206845282eb102caaf4163829e30aa06cc0a7222d035e30f816302ea039406c810d01ae087a0bac61f02c605d427e80d7021a1afa0bac42302ea081a35fc22307e21afc5e242d98bfa158c2b2820505b2034a415c54b0e5a01ba16cc4e305b119d67ce8ff705ee3ff21aec8ed28aa19d207ac6052891038e16780f5059e226413881cf06ba038a1c1c1ad070520a633f9572904f1874987481b860e1f7c379403b836600ea342cab30b5a2cfa2acc81b0b2d0b4e34282d2850b3f5c2ac8f29050a42122acc29b1e3108ee11d882710520a0c78a85591e3d20a678685591e0d209e14d828f20c2156482d423b8476209c1428f26904f422c2ac9082903f2bb456795a71565206e9ca85929033203c3c1881788262c8a40ad1ef1565204e4078b02838b071476e81d91ddd20463259330901b195c368480b908220023f7c5ad192d1fae0fb919a85a70b4c18247e58486461488b47e1a5ba207a3efc3070d0e0c020ddc2770376223a06fc03301be03123eec4c509723cd23ecc7a70fb11f6e3cf94e08fb31e8464847d78832210447e47d38a8a164c03f923e8fa310bc2158b688f9f1b84aeb47cd8c0a136c29685228a1b5494286948a8f87165c2c981ab257d1f060ab86a28f7f58140f244a5834e187c25247b98f6240fa3dbc629097b228c45488570d1d12c625884bd0946252225ed02b097a3bca258d019203a12c477847b583ee546a36cc3bd1ac9038e36c80e300651ece3ba82cf13fd1e6e398876e8f0b1824b08475fac921c4c6ab4757885e2284454954310ae1762338c0bb0ce11d2628a86288e8f188caa2880111da262c38c89b28e83170c9b946d98db200ca38ac42f19cd1bee3b183888def000484646ed8d861b2403746d987f24bba35fc5c501891aee38993cd226d0cde0d6937481370cdc121809b29c50bfe20382fe81e306ac35d40df81be03c2008c8f91a0643c4872898b2bae0ec438686732a86004235ec72116e91aee0d080328d73124426846b7834205740f146a98f422bca34fc72102860d2c1de94348d331cccad583248d2f2bbc2d68cb08d2709bcadc4691859a211a23cc47906410b9e20582e681e303c401945498e96073a1e9c54907a50c26454840706111a3e206956d13a11a3620882008d131db483887728cfb1b8493b44f788ea13da322c645191919e621295f08a1314a428445bf8b7e189a33bc5e519ba18a233ac7f521d919c616686388c8f1d1c38f86468cdb10bc2158c6e8ccf19cc312c72311aa1892332c777235d1986217842d1701196e38686498e8e191e44a86248c8b1e8c65e4005800a19220adc00502b508a6002822882ab00140aa4643800a1f0231dc0050f65004600280108c73001443f4627800a224a312c0051101176e00287b48b7f00143df45b9952250ca2cec3c518d901e603c8a2a8b2310c40c78587829e59722c2c5f70a6a51822b0c4cf0d5e393a2a6c3cf07962e72292d1d32222070a28dc7a7191914063fa84f99892163c5a144f58f4232f21d6c3c51ca90d6e1d6878085e7447c180893f06b60bca26ec8f9261111ee96487c488f304f4236446b8bca11aa236c07d038511ae2de9155138111a6696915713810e6621a81ef21e223e41cc8846830f106c1a98cff030d095612a94010095119e1a98cf688b356bc42744378be61fcc4758a1f101d0f762f189c080c3185421a840708aa213c47c878d21e2273428a806087a705948ba40b7800a104422a88510fea17cca418ce9171e1d3436a80b702aa19221b5d0f1067323e428d4335867247fa0dcc5f1086a27acaa39628834b0f949494187900223f468195450e66062421b40f78f5e3b8a049c5fb046a4bf2005c6af06d500160d2800b01ee00142ce85e703da11b4235841908b2061a005c3d3066a024c1ee8d4f0372002c07b8a3d0cc6288a1eec3d30b3a) (ReplayFast.packedGroup 6 0x16b4604437f801a0bac3d0803106f6073412084d9177e2dda16cc5ad19490906657864d0376189c3ad803104822ddc1bf832d08aa213c87888f921ca2734a5c85ad031203ec37f912504ee09e4652854505b10dfe0dd85bf0e2a213c2d6800f1949094e1208b7918ca18241d64241885e10b45bc41bb8eb610fc0f9842304820d4c2a593750376497c03781b303aa543c1298033070e0b541bf45bf8eb600c45ad85ad187a003c3a3437b85d600c41bd8ea90e0a1d121bdc2eb0f42073400682cf01d6109419d83070dc2188c3d8837b0b7e1a8a1bdc2cf084a0cec237800103e610fc3ad9111080603d41bd876c8d4717946e68013079e0f1460f91171751189e204840717c116fe215842d16c5150e21683ac85d7003417584c78f3e538442287a085d7003459c88150f42003426385bf0bce042ca288c0d18c632bc4258543078a3aa438287071056590c4b28dcd194a0bacb3b89ca8b7f179c222810b292a06dc0d89451059e0cec05386ad222e150e620884b1aa5131e3d0840b0bce2054222810b292a06dc0d89451001a181c2178d53098e181c2f3840b0b7e18a42d6842f0ade298c6068c630cc60f1442788510d4654b46e688f9028a1b54374892d0e06143c39a86270a865402263c33b098d20563d0800d16721bdc5bb47a1801a073464045bf914622a43fa885710b5131e16782b5014e1ab437f91172a5a0f1460f4309865e01820ebc409075907360068ae70062003444b8d010f4200345bb86070682003459c83090fe6163c2d68c41194a106c19a872f181a1d3421b8143039a075c0ec8fbf1e46131c8c08388861310e487895af0f8a0fdc9498c62832b1e7c4dd8464801b00c400640118c0a0c241ee400d8022003455b401180221f6c0068cc3105a0cec2f1800d0022330c304862911463aa43828745032a152c0e78251102906566618a271d521c143a285e30c1218a445090f115be43940c48d4f103d0046008800d0d5100460068af3001a06542df8011114243c44e680fb1152215c21a8ac715be5454204832f065a1d5c55f8c8715b1205e40b8ac6802300342df8195114243c44e680fb11f252e437f82b507ca0cec8c58d032a8a018c45188ed0bc615bc00880eb223e1b8442cd5d715bd16fe00685be905b18242f18629114623b444245bf95e6065445088a311da16fa40bcd2d156516fe21c83412b5e0b3c44241958c12178c6618628802322848789545114623b43fa86950bc60044555891715a206542df40119152215c45188ed002222823f1d521114119963758b5488bf09bca6c83b30312117c469448591f243c4aa2895703124b4a01dc43f23ed0036006879f29c2003445687d8801b0fe4242866500761f8c0064745884a03ac19d911f0e8a1bca3f1c8a910ae228c47684d9078a557c3f1840916a91f8e2f1842501d61f3e19d87cf223d1d1621282cf01d61f7a237c2cf08dd19961fc88a311da00ec006866505b6221a332c1f316aa05f407a88b2890b00ec45f43d782ee0594179c105021200ca01dc60907ba00ec304800d114243c440b403b8c120f7401d842d0c12003445088a921e2215c87282190152062407d81cb0eb653649ba8be72a2a083e1978ba0839710fc0f98425059e03ac19d82f30569040619f826f015e562a01dc609001a22b41ee88a311da20bc30485e3007610fc0f98425059e03ac19d8665223e1f7c37087590f0603ec1eb878481eb109416780eb0676343c237911f0fbe515c37986d72b69019e417803b8cee2ff2007c43f0bfa43c447c95af12ae0fa416a827701a600ec107400d915a00343cf94e10fb10036456800d001e21fc1fc400f8c12003c1ee86091142228c45490f10fea215c8728189039622e4457875b26e9003e30483dd1666228c3fa8d2d17f900361fc848506760b3c31188ad0bc6228445188770fea23b442c8787088e3aa43a986ff0e0e00b4416860509b614b407a852101f61a6c0338321001a003c06396291605003e09481230a7a02bc9c9400d8ade0e3c3a288db0fc60404007800d0b7e2c0a42cc4850676230442c88a910ae1f440548b871196198c57c48cb9152215c451926709060f145ab48599182121419d88ad1152215c45186230f622e1c42c8dff0e2a07e457b48c1890a22fe4568b6c890b22b430488bf07ba1d4c75486ff0c3a182445088a3115243c43fa88570f8a121421690e5015206240e58b2b129a2c8a242c82f0c12178c24248bf8c1222fc1ee46f78816230437b89d10fe6074c66948bf8c12178c45088a3115243c43fa88570f8a232c87281cb117e2caa465c609114243c43e285e318b222fe3ad88be9193181c1ee48598fea178c6c3962921ce031c1f5817d10b22d82416c7f515f6499c41648c3ab5e0f948954747881a213c3a381d313a12306873840b0dee07644e848bf887e0cec45088a3115243c48c587f510ae22fc21690e5015206240e5938f164922fe3fa8b351b0e44ac2108c32917310b40548b228dcf1b9c59a48ad88720d0450988ac916716b45bd48af9142228c87887f50f8a220a456c3410872289c456879f0f422e1c2308c51168e18240a6858f0fe643c43e28c732842306c51787192ba922b61a088ad1606289c30488af116643c43e28b2b2aee2d1a459c8eb0b7a2c6a457ca2708720b3c5a386092b5e22841ee48ad8682)))) (q (q (ReplayFast.packedGroup 6 0x26e638844706761dd43a38c4d0842474c31f83c317ae026c169474788160ef4ad3869d07b232d40c48d4f1971117e223833b0eea0d7462687550e8e0f24ab68bd71002117a3e7c18920c51e863aa844706760b3c3a783b5039e0f9c1ac88988e8f1d54223833b085a102c22989eb0d3a213c063818921e21d3c1da821907ce03ec49f9476845b17c43269539197e111c60c8b831a5a126421684db0c261fcc3cf90f110920ca410b8cb91c2e160c2ee87552099036604d80d8845708ac11688468e731e7ca0b4735a7c216f234cc60b29b513de2f484db0a5613da32dcaa90e7a2ac2320c61503de1fa4697463fab7a0ec231ed18b0a0518d61d8884f11862142312c419192516fe40489188387070c249459d9a5a55dc3f9452588121e8cb234501a5ca521227cc33b223d13d670b8aee89d30cfc662448b877a0f621f9c5f12c51091e7fe84b91fed088686184bb1e91070e1a8813a82b72aac56e8157159504ee3558713064902f626b86a509a1016e57893f707e602f45788adf0f3e122c573805b0c9a2b1c375839129c2084456c815b15dd016e57385ef081a516c559839115b2186422382cf0676538402d87050f322bbc09d87331c2e348c4008acf0fea108412895c50401056e0e081991f7102f657880bd15cd04c6098815a817b0fcc1c883f315be02f4a2d8247156e186422493e7044207d43ba8d6d0f52070ca08813d221e207a123c247017b2b1c32686eb0179091e56c945b1566111c21586190f52538402d879915de1c1470b83d90276271c12384e8891307cc21287b288c3215c1d843f395e611841f98ae715be2bc424484d9081a516c442924d0915122621785ef28b62b1c44286eb11d633a419694132aee2ada1f9caf308c20fcc5738af10912122ea098ab6891311845598499158e2b7c2458489159d122e8c595b7109e2afc1e483b089130cec129446d831211f2230caf3087b1e8c56f43f387e6504c57843f395ce2adc1f98ab715e62b649e18aee87e70fcc56c8af30bde2b7c559840d093206e49268ac7018e216419d925c87e72bcc56c8af115be2acc567881f077a0fca1fdc7a719010f563cf9382875b1794aeb434590ce2f22033c5a700ce003465441eb85aa00ca0a4c0512c99019e0a4834500cd05260a4806719de00340f585a71686254460b41eb80ce05243cf8cd08293019c0a481eb068b003412041eb99f2019a0a4c00d00ce05240f582418b4e146a0f5c00d00ce169c21e8b7f068a09043cf87f30ffa43c447b81eb0eaa1db438c8d55182d0d165bf879f068a578423081eb24c213e20f5c6090f8a31b20a4c00d00ce169c27a406d8c7e190408181490c6a034c1f380e5047a07aca2f4067801a019c2d383f90c4a228a033c06d00ce03ac21285e30c0a0f7445188ed0f9d0e1e5aa832f16a1021e21280eb010d090e302873480db01b400685a7075903d622481f50eea0b3c8e9833b0216444445a846d064101b6033806d001a169c3ba80f503ea1124167833b021622d4190807d0a4a0e1a07acb430dee2dfa065c48b0912032a033c6990486140407a83d507f6180c0334501801a0f541fd8c8c898f182423543fb93b201b2126c24d039d0f5600685a7070f14044524087a4a24c5c1fd8087040d03d607a86990487523c03640f581ea01b400683870b4e090c1ea80eb084a4944b0483fb11250f562f1852d07a9090e2d38242870f459403640f580da03d43ba835d867607e207ac06d070e0d742d3800d01ea16b4642435d884a0d72121c5e3111e090a1c3c5a700da00341fc85e311461fd4121841d06bb0d143d5933484872cc46c38c2c8467042c0a0863f1a1a17042e681af011208ca10fc3cf17b501b603684c682eb108419d912a80db169c036865b0b7e003410f81751a9a1a5a0bac17510aa21d4464417582ea10242ce85d882eb2fc40ba8b18843f196c2df800d043e196c0068d070d2d087e10f88510fea09065a18d2d182d087e121821f10b62d0a10fc7f311f224b4399886717a501b632d85bf001a01b42d3835d0c0e178c63683c5043e214442a88750c5218f45a1406d8cb6188c2df844b0f6200342d3806d04820d760758e470d2d01b642788f900d9090610f83cf06ba090447e806d925a1ccc036869686bb0cb4a4c4243879e087e217821e848323b41a9842106ba090c120838686bb10841ae8b0e8e6b215443a83dc8cb716fc00685a70cb51c0e206956f0f01196e296865a8d47101c19782392a960f841b8465b8c0e178c434862914ba1a5445188a911da215c38a89fb081a198c3c1865b0f01060e90795990305131e00684c687ab2dac1ea8c548b7f16fc34cc00d0445189e19f826f0d32308a2dfcd010b7d189647685fd8b7a305a2dfc5a7001a32f40068c8d001a181c5a183dd11461fd427c8d2d066a305a263c5a719790eb65a18499182d088e2d38c8c843b1104111821d0b820eb2200c10b2a3a34321d6c63f0c8206bc11e88dd02460134104437f8132049a1bdc57f10910bb64458d2c839b1ce4312400d839a003457342eb885e0b64206924d07320bb440742d9909e10dca8a425382fa10040fc41cd801a131c0e642418e32262a0e6c2eb001a073416c8ea90a8a17f40cb8562839b0dec17580310f420734006824106fe303c204825286ff003417587a106f60dfc204862729fe) (q (ReplayFast.packedGroup 6 0x6bc0b348c380ce2aca460cb430b3e2cfa44bcc7307862f6a0d3c89702de225c0d3809f03c122fe50f83ac91731cbcaf494430ee61db41ab955c916717ec43048ad9a1a042c05594e7103e067411a853d0d9e134a3aec42d14ad0cce137843f0eaa1d7461194d906660ecc0e78105021204f4365803d006513ae0798953171605741f3942309d5216e75481972a490b7e0f784311c2e20043fa87bb05be2e3a15ec2c3057a1b2caf6484b87fe0c8a3eec43b0cbe1f749cd43958bf60e523eec3e90801159612c835904690dde6b3872102ae0dda00fc341003d0d9e1ed95c0803f007c64742ef88260bba153c4430eaa0a760cf9598816f02dc8e142938dc2495a00fc01f189902de26f85072a62009a00fc33b016e007c1e483cb067e042cac88bac803f02dc153801f065a0cfc1498953134e4fe43d895db1fc50a4e22b885111da1fd4427840718322d140f685f3101e440c5c7874d1cce0b941b38af1108e197c42540b7867e0cec14e9601080e0a9c196845510a223b46b380b7053a580420382a7003e0cb414940b7854e0a74b008407065a115442888ed1ace1ec405b801f0bfe576c65a8ce115e222b42a285651fc502deb008407065a115442788f921e22144580845d197e2e0c5a295792a8a340ca5c80630d2a02da285c6e123e913ae01981052a6d0a7614e842d17050a7620382a7065a115442888ed1ace13aa149c85b07920a741498bcc89d7101c1968455109e43c400f8b83196a184c10b8219031203ec6a788ad09d62bc2153cc4d067e0a9c19d8c18854f11944d388b308ca1e7ca708ba70792101c00f832d19722e0c21682a7295246cc2e085cd06261f743aa89dd233208d428548b388ca1e7c16d94e108ca1e7c5c182a70eaa46cc3b5c76b22791f7652b8af0854f32e4196808d18e10a76588959d08a90a4e6708abc8037006c00b81c685230c4c9f74287850e0a4414e828321250a4683d829120bd0a1e85a906b050e4222147c293051e0a441538f1c851f424c1478f4c803f0d0400f422191661f7411048b3896612fc2608f36803f0cec00f4293a16a3cb4149908891573e640e88edc914b3d242568f3e803f54e4455801f067e403c42dc8a510b62eda457c0a3013200ca456cb83147232e2455c33b0c9922961e683cf185d0d7e20683cb06bd0fce27b940507e5226603e81e6912f53cc8b6810c912759141ca487f82764642434c10529f90d661ac816128bd2176a5d848285bb0b7c17082dd1eae403c42e8fd290b70f2c5cf4845a4364d3409143938726080a3acc529024913ae0f181e702c205c404a803305aa13aa349c0ab03cd194ea7b807f09a118f68c2832a8b7f0b5c89c457f815a14dc09244fd8c2a564a275c16101aa08d497744a5894a53ca26ec3f706ae1d62261ca5908a50bd626d8698848b0cec16784c31a71007e00f8cac81370cfcac2401f991e026c3c3846500b6007c5c185ef11ca197c0dc8cb918e254e42758cf283730cec16782f481bf03ac08684fd0346037a00fc09b0f0e1ec4232805b2ba60b3c19d801f1a7209145a2401f8bde103405284c318e22d1492681b90f06031c370801e8987109433c80eb040e207c0ae82f2890b05a4104415f81b2057c261445f885e22aa1a1c34b077a579a194d0f1102a5512173c5f105cd0b4e32981e6848b102c5eb842f05a6306419d832918e24f0c1e1955f048a32e2194c33b04a618f41e48c4c85a70cbcb014245909e08b626e84848137026c647401f81560d0c0968123060a14f4082824521c6007c0f340e5a9be05b432981e28137016c072845f197e1b842f782cf0676269c2238b8309b6184c0f7809b0f3e0ca465c857f18e208b45a28e1710021fd44118b8f05a6031c9b78c4c8aff111c1948cb9134e2e0c21681ef0c260cec05291b304a61d545eb8707189a46641e487a122de06248048217005a15fc2df445f88be32fa17acd0d0cbe1114085819d03461004053881e814b0cec1379583014a0bd222fc5ef0d26026c3cf82cf0676269ca708d39170632e426d86131602117c6388e171002208c1698541189a26ac65a445f8f3e46cc3aa82a50e0a1dac379409b8d260b3c19d89a71a722e0c3098b4508be026a349c0ab134e2e0c309842d049a31c41168b4501361e7ca708cb903320e4cb2e435f8bde51b2116c42519ca1d1424480eb0cba0d7c10340e5997e54e4326805b183210242f789a7170610b43498c7101ca2f5c19783c328da08b45a28c1917ae0a944228c4d296605ac08d81e881cb1934a9c833f01ca0a965378ffe81cb54e42f795d711e621cc02d864d2a7230644d38b8301561a4c638842d03de17bc42d822d168a03946268cd9296605ac65a80c721c613dc64e40e589b623cc43988eb08120ef41a58f2d108e0b7c16e8f7309f641ac072852b054a41e48c490b490b70cfc7ff469380b61934a9c8c19134e2e0c126822d17ae2d143498845189921663a381e8909b0254019469386a62132126c755233202ac19f8c2304de560c15e8693066604141268032845b07bc116484586c208e41e4906b105b4fe49a681e8814b042408280a50065036619d82cf01b1207e055833f024520560c481e68e8f057c0b780328a4f46cc3aa81970ed90b4e70b8803107a20143e38199088e184c21683bd0696348c1ce87330afe097cb2a85270641) (ReplayFast.packedGroup 6 0x61c4778b3f0936167c5a142e1815a26cc3e79486830f179487584dd05c2322421682d9196e0bac0c38c6885c30d8407a859f0b560b841a9843f066e323465e842d25260b62170c6091086202c3eb8499082a07bc0e48685085a0b64872951508a60864031832f02661f3c05680ab178504ce20a9103101e1c6c17081328d0b188c3d88c8118f6324462c85371a0652e44e69545072e145485944dda1d603d426e842d05b243c48728189129a159c3428cb11c2e31a2342c49901ea167c2d588431952326c636951508f202b442f832d03ca2f4cac582710e8d159e3a98ea909361664383849703cd1376644859f0b5631ec24d8c8c866f1d6c19b449b8a961d4c7548ed5039d12260f58b548703066434e437da2ba09f435384d4836345740d8827c80ef01dca9741eb81ea188c22294f11a1a068c15c81eb067e08348b788ac83d703d415c8d0d034606740a085cf0b9a197c4d38445021643ac0fa862303d205bc3a381eb05aa031419a811f0f621a243b6849b09a10ae668681a3033a05042e6865f0216111404f80ab03be0ae40f5433587020df2183c5cb0b82159a09fc6e7190503d609f82270d5204fc19d8253027e0cec1138421059e03d418381b70bca330c30286291142228c878833501d61d1424491170caa1c1454d4335801a1a143d94307844e03d43628623066a1ec409f833b059e03bc88b8761027e0cec21082cf01de0c1c3709117066a089c07a8ab709ba1b6c1138ade8db72b6436d83c31b991b6e5528ac1081649341d646c58d8a1b6c55b4335866a04fa3d9d12b15611aa6add89248d0b248c55b4227827e089c3428067036e1f62342c2270f3e508409f4227827e019c11381b78eea111c8e98421067603bc0db83eb0f6506de21082cf067603bc23c892b060e1f7c0db8032844f1aa409f806701de1fbc37b82271a9a1cbc2d88027166d089e3f7813f00ce0cec21082cf01de0c1c18091170d52188c19a87b10d0a17fc11393ff0d111a1637b86848fdf04fc19d82cf00ce03bc88b8623066a1ec43f7872f004e1a223f7c13f066a1ac23b0c5ff1712089c34446a980ce03d43b087ee89eb00343028ae508d62b12113c479268603b4113810906fd04fe07a813f00ce43ac49286c515ce2adc56388850932167c47588f515662bb487887c91a0e385c441441b8d522b9c120cab304471264563413f80be04fa0ebc43508622b6a09fc13f0f3e05643ec94e1048224920acc41b284d04fe07a813f02b2179455b8ac715662b7c20b842d05b243c4872818903ae2bcc4a68ad909ea06243a98d4f005a2bb4421839713a1075e21682d905d6061c56c4159827e05640eb82230fc7169c5a142238dee088a0ebc0f50fde056609f87e30c12056458d8b33082e075c3ad937510ce062458983cf0d39056637b85ad02b232223f1c0f50ec119463aa8866830f10fc328413f81ea523c09f85e5156e2b1c5598af3082e061c56c93c315de05645798ab70c122acc21c8aed10161f5c4e694b90a2a18a41a087e2827f04fc46bc5a7168616b448d8cb08fdf169c5bf413fa91e04fc2d68159196d04fe09f81590d0904fe07a87610a96061c0ac86090b5a10d420d80f518d2063c4c892a5245a20043f788d70dfe1ccc67f8fb31daa0d5409f81bc8ec316b40ac8b7a8db72b649e18af283af182437b842d1656075c58d46b18b5a3222356cad30b7a2b0a26ec42d08622b421bfc53706fd11e616a810509c20374062427b8a6e470a0dbc10909b904fe1a08109027d06c6358859882f74384384413fa84a0c9413d83fe81eb03d487589a70fb103d60db813f02f60cec006862301ea1b6c0fa817d088a10841678e5d25d60cd439789b282f724b409f41678bce178c556413f827e06dc6a68478827f06dc3978167036211142fd95232cde172c2ea813e82cf17ec0b3817b0ad6172c0a041b58a5e326a0b3c10b06a6059c0da86ad006506c63b081b08d8b019c0068aee84e7019c13946978e664dd2139c273159111e6302847884e7019c33b8ae8841b09cc36282c283ab497c0ea41b78062232c34b41b182161114a4a81b703620834356c235125107ae0f586ac8d9b10542f381fe8d8f1b1c366806e923f45ac49a832488f3019c2f28cc30c52247c45143f787ee11e249ac321226244bc35583fe925b042c22281f506760b3c21086db01de397449f492b86760b3c2108d94801701fc005492985aa4bba3b0c5452a81193e327864b0ec10b1636782c4924f14bc63d49258f4e2b7a491ce1715b1247e3fa8816923716c40d78c9a922f04ac09480950469245604f884c9227099c0f3480b8832202a487c5e70bc22bfa484c7a716d9241e71190e491f714b45e441338266211a477cb3f0b562cda474c52d1671239e20589cb140211540a188df109e02b487889a103c91f3e47588f521e21f2410b87cf0e99238e077830491c314bc5b940bf815a02fa44fc931015a050c44f81e691bb0f0c1ec48db8a32212246cc143139504c6031813103fd0dae304836a91af07640e9965c91ab2f9c2de8c4091a7475c9a68f1a8017002c9908e4a919b167c644467d971e203c063867c902f205c57348b3991222cc64648cb8b4e19e62cf8aec820f2c842cf8b1e81bf041c6a8867902ba171406f48bf8fea23b445f48b9884222e2464c52f2c7906be29b833082cf))) (q (ReplayFast.packedGroup 6 0x2c6c3ef816b16461ecc23c860900c62d1c1848b43110e2cdc2978cea861316949e18b37165604041848b1291171a742be885c910f02b429b948b09a2124406a47df80c600940b58b5f16aa2c0c3ef888596ee34b43fa884391461fea3efc5e70bf606bc5b985a516fe151431288fd10b61f7a031c0631086322242fd0f111f211fe23f95449087018c599816b0fdf569c61843398fe61fd487888a3067218a21b5c40b05fe0dac42743938792268a1c0c3bd070104ce0b580c307f23102031c7ef0726018c0998c130816179c30495650b561fd442888a313a218a41e48529172a301c415c0ab229904ce3f7839300c6569c216813321e20b62099c40b085a43940c48133065a0cbc5e780ab0136253c1de8c68826710b487281891402272c297814306ea325a031c16b17ce05ac622840b085a18240f781c90b3e16ac61d80ad1016210c16c90e504322744a8a80630f9e04ca061c40b0bce10b40b588a1114622a487887f510ae43940ff95150312050c061820f841e2f9a1c9cb1b0fde2cfc1c98973085a0bfca8a81eb11de2cac19680ab04de562a3d9c8a1115243c442b90e505fe02c40c487b28fdf00940b58b5f0fde1f5a3fdc3f916ed1fbe5bd95650b561fd44288b5505fe02c45a88b6702022dca3efc85105fe18140588b51170e189c5b347dd8fba2fe4ab28bdc8fbb34b43668c7d02ae30a23ebc0251605147687888f90a391ece216876101362caa3b0c1eb16091c6e70b8c248bb3466421f829d0065015ea00805686c70d2c1de920a8583103c21782c106c61762373c02d0d1b1abc95543dd82e215a21c9c16b1645040e92893170206077c04f84490c424f9c11840258726494498b810303be027c224862127ce08c4012439387260f72336c52902550e4e336865f07261d84239c49918c50f7638d839382820e4c336802507ba082c311868d0f6211cc373864d0b82172c2f2816b0f650e4e1c987d7004a0f74311868d19211f5e012844b0bca19b4105816b0c4605041c985cb0b8219343d88b470f671894827885105fe1fb23b0c65f17e51c6e32f8b2a8dcf188c018868d191911ce0188b4287bb11cc2a8439387ba0d2c67988ff107a23f43fa873d08660094301856f0cda188c22281411a1a042c1c982b90b9a06240d1889b074248241df825f0d1a07a4118814305aa031419080c7067e2ecc58585e30822080a1eeccf3120621d447e87f50c0619b40b583930dce0f745f046e7964634b4620468d9a1a068c085844506821f7448f88ac8cdb1214012458daa5a32f22a8c5450949117e203845e890b050468684790b96068c1ca4025804a0e4e0a08d0d021617042e681a3033a08f4044848500650bb60b58be6804b269c176816b088a239415c81411a1a042c32f86050b9e06240d1819d0aa2179c012876106821b9c09581230a52031c31491570d1900962f3860502d60094373839318ce328c6088c850cda1c6a1c9c5e703ea1634645839318f916362f3816b0f661f5c31485290b1a04923ebc8a1114623e43fa8cf32c522fbc0678c5e8f6730546358ca708561c6e1de8d148dcf30846238c43187a10cc39e852d199900962f38605046a04940918529065a18a445088a911f2215c373840b136e009462346e799161b9c629402585fe00946354551963e2d045948b3d06961cf49059209077a0efc12f8b2f161a10ee1a082bc85db10ec3d98d0d033a068c47286050cbe042c15c85e102d61c6c2a887d70b3e0bb4445956485db05ac1768be48faf17842cf8cab187e31840ab8d408e3718142f0816b046a15fc09281230a520cb4314871b114658d43fa842f0856559461347b391ca23021c9c16b18562fe406785a518ee02b4208865f18a633cc47e87f50725117e1de845e887710ec0fa816b0f6515462cf8c910c0e05ac3eb81ed11ca31fc5fd80cf282a136c3f987f9109221cc2a8889c8faf239461647b385720504686810b0682173c0d1819d024616362c681e88ec30ae4686810b0682068c0ce823502451c6e2d58c788dcf33cc64646db81d214dc05181248a2f1bac59c437b8a2e0dea07cc01b2c8a45ec07c46c58a7a539a356c8a1114623e44768cf30d591aa623c8917021208d4a448032834b06943fd416b81ea26ac0b5418791d623d487887c9030d07aea8a832f1625061e10b8131a1e207bc10c822b026105ae0f5816b01ea061c1ef849a8d0b228c476846b910e2dda0b5c0f5030e05ac34281d512a61aa426c846b1c2e20042cf88ed0b7a3292235c60908d632a2354cc170b3e304a0eac16b084607cc1a9843f03aa51ca342c0f507be061a26ed47d21cd126e5bd859f16fd12266798b6686d718242f387570c5210b41b5446988d232020c3c1870912061c58d84dd030e03d424d8c13085a112c30486230fae16ac60d8c071a061ccc17044dd830e137458d45678d96382226ec1870936304c07a880b0b3e43940c48567182d126e0c390eb17f90cde2a587531d521c1c38281cf105654d43b7418783d6061c581818703d62dec0f581870936188c2cf85ab21d61ec45bf8b7301ea43ac0f583370c0a1f5c4218b6d0fa254545c38387290a1b3cab8449b96f6167c2d58b7f09362dca0c3c0f509ba061c2f28623082e43ac3d88b3311de2d1c59f859f16860cdc595924d2c9e1c644d9877325d23d141e18b1289bb) (q (ReplayFast.packedGroup 6 0x312c21a889e827f49e46ab9649015a1c4a099cd01002104063d587f080c72bf4ad38b6e80af24c4056960503ce04dc0e3401180ae00445fe405780ae004401284c716d9015e0318c810023015c099813f075a15fc08080ad1b3e49e42ce801117dd16762f1872106161362080c57f075a178c09f8057020204cc6cf859d18061c84185875f17d516762f1840d0c1214c431488a1115243c442b90e513a206241e486930b562e422bfc16b02662f9a1d6c13f00ae04cc031816b17c217941d680ad1b3e3024390830b24f22fb21d6c0630266015c6cf8c010b56302209fc057026604fc2b283ad182d15960b68930875b040409f80ad00c6079c0c490e51002167c476966d075904fe02b8133020204fc17685e30c12159460285310c5216ac4548c1110ae039417f8bf08acb015c099810105da103430483810aca03942d28bea8acb16942cf8c02827f05ac20681010c1204cc031805717c2302c1c0859f17da03946044101820204ce09980570aca10b430485bd198e04fc33b88eb065a14a487890e50432062407d81e70252025417c456582660fe40128888826715fc02b8d9f00c6179402b816b004a15fc09981fb0aca329421687210d0e0c2c1978b2b179206b434941339b3e2d6c2f28b75026623c441b86850b3a2d32342c72108120cbc11c83c906e60f6c4a2459d815649e40f4869f16c515fe342859d00ae15fc0b6813e8d0b018c654859d0c12015c2bf840900c605ac0728c63070231022cec02500c61a143fd457f86b2131c0318ca900c6167c652456582d6310227fc59f16f50d66012849a86630f2435142258856595a09fc5bd11d643c448341338b7a262c35e8b5a820b17943c08721191103ce47588f510ea1474314409b91d655dc26c406380ae338404d85e5004a18145c583e912a6057407980ed02d632245b68c311ace23ac47a90f110ea18a42d5852918f6018c05680fb102a0852058c5ab1911026e02b8b8b07d210144a9815d01e603b404d8609085a179417992ef00c600cc294809509fe0cb4091409b80ae33844a9815d01e603b401282f30afe2dcc2d58b7a80c74bbc426812480af0d642f381ed0162018c07d816b0c0a026c02b882f0f0a18a43e5843508622284451813f10ee1fd43ee813317ee2fa426d87cd1a56208c2c08bfa80af0d64058816b1862569c644833101620d640b58c312b4e3224112809b0bce018c07d87850862316408281090aca035402b43318a520cc2112c09b016218141ac85e700c603ec0b58bfd1862324421a82430f0a592c36695650a5e031c0a18c89044a31ea04dc0b10135137609b818488d30cfcac186a886b302c45994101804a2d52058c46900c602c430480fb085a086440090f1109e04040b5868f17cd0406216840b0c1203ec10c90f1109e11540808800816311a40588025110a2d52107c19f06b104062f388be816311a40128b55020205ac0128b5f0bce02c442888550fea21d487396292aca050c0638605041e18a2058c16b004a2d7c01282ff01622d9c1268b50841f14bc5bd822516e50406012860502d62d7c2f3810110a221543fa88752c52559431480c70a5200942978b7b016e2dca080c0b105fe18145c38b6716a2083c08088e088d31f5c304806301f610b410c8807120643c4427816b1646101c17f89d107921d842348473849a2caa234c42d08aa0cb45958b4707c752e437f836886d718a445088a321e21fd426e90e4858310d42f381ed237a18a43c288a1114614643f4862484871fcc3fa851d2c79083e2f381ed0c52228c45487f510ae439c160962883d70d2c1f18e16827f04fc4478c82836b0c9c13c83fe81871fcc4758cd68127062434e408390c22142031c0930c12020c03180c30bce2ff423485e70a9e11e40da8c8d110e31ec29786291166228a0dac5a5035e31ea099cd2d1901015e23c8755049a176404f805707b9030e0418b32813700945b64093804a2db4041c7df00c605ac04980c301062f9c6068133182e026c60d8d2b00222fca04dc16b17ce0dac5f981ad01362e541e4824323b904ce0b58be7081610b430485a50916301c5f980ad02022e541e4869d129e062419688d903c9020e21681b5026607ac107889b0b3a11cc0808d2b17a6020c654420f881610b430483bd0d3a34540c48d4f195107ae09987b7061207ac107849d0ebd07ae2168ca903d632f23dbc42d077a0dac68a8cae836b10b40b585a5036a122c2ce84730202239c19784991791167624c8c94841f167410747b38816222a38dccaf01062f6a2cec309085a0404473832d065e2f242ce8bda8613318c4478882841f10b464a8ca118ba07aeb01832d0b3906d62168c41187634b4b0187f3041e43c4080871a8187024c3ef816b16362c8c59c87b307f1024e3ef860900c605ac0f585e701262f9c0d784bd047e301a049c1eb08f21f7c03180c30612024c42d81af0369024e23c80c3035e122c2d285e708f2182462e84bd0eaa0a9c31485d9233214a40b88092861306bc23c80c3061211e444d80c2836b179c30481b50f6d226e2f38609097a08fa184c42d0c1232841b595a300c23174313832f1785030e2f3860902d6030c31483091892221c2978c3a861316940d78c3a83d71f7c216806316360c240f5885b168507ae20485a5166e02b429b914d0bca0d6c88581ea8613) (ReplayFast.packedGroup 6 0x18a4294914d04a5096e45088a321e21fd487290e70312050c1ba41f18c4614f446f87b88263228c3fa90e7114243c487288ed085a102c30485e703e2440c2ae8130817b012400880bd0a8a0cec12d80ef08f20b0c29482ed012a0e52176c4790a8a049c08483948587182400085e70c52095c451425b80920b04099c52904a620ac46f40bd8092188c00880bd01de0cec23c87b1058214a412d80ad0266049a12dc01106760b0429488b908f2070c12d80ab014a3d2c6508c9b2786317212dc011058214a400082c31e96096c61d42c381de025406a92fe84b73d2c12d8bc2817b0124008833b058214a446f8253015a02f2160c6090002179c1b542538002237c056842d00220cec02a88fb04b60f0c2968c6304a6310205ec6cf058645ac26a404980220cec1604027815a14dc013827b0a0e02f43928048858300440dc8b6d05da0c2400880ef000206e419480ad0a6e049c160849b16be06848b682f28653181400080110372179c4708629114644ac2108b5f000200440dc95a716f50c2600880010372179c0d788e104ae293a176c001002206e417687fb114644ac2108b7b2b4e2d7a176c8430fea23b471a90e6858b1b84a3242c1ab4e06bc5bd40b1816231ea12dc42d079201520f8c4111146568445441e58f221f0a06cc51901fe03f442486430b061c3c0f8409382460c14055809f04b50006008912700220914599800101b22c0c16080931672101c1fc88a910ae274417f83c908e62c4a049c609080e11e41628b3f10b62d0c1c08b2b08e61d542ec8b13013e05c41e4809303c90b1600885e50b3e1c842d58b4306162cdc754875316564b440d687a0858303645818001168e1794304840700220b0431488e90a52179428e88eb06b6359c59f42c19142014c8c58b2a81b306e4008400180220cec0008b3905821794591860904a62cac1628775088e474c29680d90c522c4c45483c308c10b16008833b1646094c595800116720b042068b4700a60fe2000c2c10bca2c8c00880ef081a108419d82cf036e13e41f58301168e1b8400095d70076493459542c1802206e458142bd84fe234a156c41106ed0aae21f94d281bf17ac155408781be021a014c02100510896203822484bb0cfc19942279986016a0d0c0e71255059e0338166827f182427e4101867611ba071c5e500b502260e4822680cf07240334061863a038a02bc7a500c10156205894e80a71e943ab402980520222012c53900a50046080825d0c12015401280ad0022351c02b82c118360ca41fa8b1a804b004402b80551a8e06841568025057a2d5430482c11636301c298813e8583015c0d08c0c827f18a445188ed027e440a15ec057004a004402a8d4703422d5430482ad0c46237c29e86291142306c805885f2a86305c3af8308855b179c2f18b168343015412e86090342179c02b81af180e095c464425d804a015c5aa42578bf61fd4476867d0c49068602b801100aa351c58d4133815a221c2688d1709ad015e02b81018202004202bc25704ba015409980ad1262079c02b8161086a068424c8cae84bb004402a81331a8e02b449881e702c20684326825d0f5633f459c425d84ba105c0088055026602b40f3893102c206842f2818904ae0ab437585bd149223ac37f90f1043603ec21c8341231a52d2156c01100aa351c59c425d80aa00446a38b46834314dc05b84d100fe08d209fc7190f56000a099c011034204cc09f41a18342004409f805502d6289c3d582551fc609742d29133178509766908c488343004402a8d47027e289c59b85a5168504fe02a8011027e02ac311816b068e0af4349807d046252340b08171034104fe12b805504ba04fc5e1860917b612645e485fb0a5e0b0209fc16b00aa095c12e82ad187608e412a8fd3077e328462e8865027e23f4400847f19350ab612e8257082a179c304805502d6095415682391fa63f8c1df85a5058a10d402b82ed0ed23f7c1b6833903fd0bb69708fd91fae0a8c0908fd0858b31cc09f8cbc855b10542f386090a9e07246288499086a16946208187189217ec1218cd684bb004402a8d47166e2c4c02a816b04aa05ac00880551a8e2c8c11c85a516861d7c59583bf1fa5095e00880551a8e00945818257093206bc5bb425784ae02ac012801100aa351c581816b08761a4ca46807d0932035423c8b7684af00945b9816b16be2d4411c8b5116be20b42d28fd316fe0efc09f8b6683430bcc23c86c482671eaca074107a25e097202ac055182604cc02a82ed2b4e2c6a031c91303d101560088d0100a9015e30481e903ce050c0c4965b0d99015602a80630c12015c083801102d6289c09f8b3f196e10d40d082158d2652340c481432cb906866348bcf04720efc7e98257269a4fc47f640558bc2015c083801102d604fc16280ad126235740a181a1030a015410a95a716560ab458942c5ab4e23ba031c02516f6009408385ab00c602b43eb8157121e015c008816b027e24c40f381a1030a015410a8b67055a2d4210ac3470589015e1ac8107081e00940b588c12b4e179402b8cb10b4a325a02bc0ad0c12015c49881e7028606240cf818500a207fc3f987f521e2228c10a862901f61d62083c011004a05ac5af81070c12289c5918c51188a10d42d5889f1875041e0b5802500222d7c0838101188a18242d5859f186e))))) (q (q (q (ReplayFast.packedGroup 6 0x186013800d00920182071c02700920044559406181c62bb2009c14704a500464d38011004e00340768361002600740938061016e16c464d41278b4e0042009c0110b5a0ca40938b7b004e00442d68329001a17fc0768cb10ea60f2c2f28407004e182421689d10d3a004c42a81890dc221d4a7585090c51049e0138a3909fd00464d38027001a01240088127003a2bba093c0110bca009c00685ff01da0124194877508f235441398aef0c1210b430e87531d522bb43838d670e4223ac47a948321e221d419682171c5618a40c480fb0a5253ac2cc81270f6a22bc24b4011804e0034076804906c200440308101816e0b0a030c4470bfe03b4212826b1a1e040419d82cf09f20f5ca2b832100c251da008c0270b3e00342ff804906522ad46a88027002228e4576433388861d3a194c027001a0ca4199801d8ea618740f987750a8a451c2c984df09c21f4c00e80d30d561e749a04333828e1ac412940b78a6e02da194c147191a051c01380490b4e2b7a129c02704a50c2659f82f5167109ee5958b430c3a56fa0e5c27b09c2522c1e988af0d72034a0b5c26b07ae072a070c1f50c3a1dd48a3966f22ea050c38c80e0828f4594013816b0092051c1848a270b4e31220a3c147004e0034513949b11ad051e513802700922bbc3d58027001a526c024814715650c26013816b159d0bb619e949f28810a66013949b001909ce0138011156d054e0a98b3e84af01c40df41eb83de07aa058c411046e59dc0584167a4364fe41044027804e058e3cf87f0804f009c3cf862308ca538428d40b1a8c6541a013c79f0fe21f643cf87f1004e058c13989ab0161058e07a80b18f4e30c2013c79f0162058c0138167028f269c1a0875106c215bc0a391b3295226bc2e585c112721bf446581970ad5051e12b81470b4e2b620a3c4110bce169cb038e1715da20043fa8201018e0a640a382c38b4a2b8a14cce1710021fd4a10881684af169c55b416782ce009e3cf87f1134e1e7c01382570a4e09ce2cf82c2804f269c48481630822179cb038e1710021fd410080c7058609cc1fd80270f4e169463d42739c2e200c41e88050f8e20043fa8809033210c41a581ed0c0614b4696827309b624642b98571074e148412f86ff05310b0e3d38c8882c702c43cf87f102c50b0600d84dc84e71e9c5fe42578c46177423241638f4e2cca0adc15b02c609060a68153165d089ea0284f6844701ec09140b18f4e02c20ffc19f260102c63cf95d90162059e2d38924828f09ec26f82052cdd02c63cf95d90162338446640b1848a1e7c0a395d90ea202c45b681ff105e19341fd856f0c4614f4249816683ff265461881ff0aca32220ffc5e507f607bc26d87210d322ff44758d5482cf059c2438c7a82cf433c3758bfc828f1e7caec87d88163188c4d3879f2bb21192036c04900da2b3c006892d02d501b64d38147001a167ca4d856f009234340c481fb15da01b4058414780922acc2cf800d00922bb42d280e3835e2b8a065c537077100360a3804900ce038c00680cb0c120d043d595d9044e18a445187f51566223440b414780ce0124579800d1a020034065806700922b9c120957515650036033804915be012407a8067159e01240338ae7009200340338aef01960124203860900ce0e0411385e301960124203842d0c12019c3c28629114e03ec45088a9065a43c442b90e513a206241e48ad9020b561455f40d5a7862b62065c049028e03540248067156e032c0a085c11aa218044d3804900ce089c07184f504e618a4356806d0209032e024806701962ada0a3c067156d032e02480f500ce2b3c024806715be032c033804915ce012446180670445032e203804902ce003403384710dfe2acc30282270c52228445188770fea23b40ff814715ce2bbc49984db0a42440c38e80ca84a7012456f413984aa0e4a098c85109050416033800d15da167c57740d59a02012403389a7224e106a058caef15be2bcc1b18b2a80ab078c0f3809501a901260089127000304c4008833b00aa0004024810501de02c40568537024e03ec09c81b703e31fbc6444139992227344058c88816304c402a80b0820b04c4008833b00aa012430480010bce20bc31488a311da10648958421020a30c2098c011027204c407780268263015402486090002179c41781308273015402486090002179c09c82571146249c314413980aa012430480010bce2104098c6290cd6228a05ecc5107922f6a02ac0490002179c0088055026203bc0db82c10a5202f440090f1109e477412b956d0f7a311205ec447059e0cec216860921ca08640c480fb017a51da099d267100104c60998011088e0b3c19d86090002179c31196130c5203ec45088a328ee43c43fa90e52c52439c0c480c702860dd429e80bd824e02ac04a87a127310156024842d0002182400881c90c4602f419d81f101de1ec40988529027202b402a812701f6086440087f521ce050c1ba8253101655b4622425381de0cec0568127021211e40d080f129ed04e6008833b03920004098852908f203bc21682530156025404f868900661c643f385070de21bbc12d8ad70e4e45b409c81c317963c8486e425b8fc220343984253885a182400081270f9e03ec88182190e32202c0018c96826318242f381310c5107c602486090002179c0f880ad04b6) (q (ReplayFast.packedGroup 6 0x31b20cdc6130422102c0f681eb0336091cb0385dc833715046128795033507ae2168c45192e31a424381991bca02340f58fb501f60cb416384472a3902f600c87a9292e17d431b853b01132d0c59b85a1167d012e17a8c44803300640258089197a02f4a098b86817b314416d842d0c1e085438d8bdb017a14e411c94ab1fa5022600c804b011207c4a098b7e83e31e8c624842f05b6185410a84992b4e2f4c6548cb104720f24aee8fd28113049c306840905b6504c5af87a303e202245b3845f06c6084c1c3408988f214e4a09846901122d445bd823907920ab20f8c5f303da0b6c5bb846b295e136c47a8b7b106217d429f81f0825f1cd462041278c1a10bc0f685f30f460b6487888f92a8a273468194b90b06236a025cb471686012ca098b02809710bc59187a306862cac025853908f211a458983c901120cbc4a28b3e811314e437c80550b9606a41ca404b8f4607bc3068b3909b617bc2de88eb11f221242b98d02803304bc0258c17197a10bc3d18c490c22504c5bf821517a60f240938bd30792504c5bf833b197a1e8c2f9801918da0d2c1858089141d051e78b919325ee1efa070d03501ab15ec2bc93d32a89006619d843f041e43bc06a827700320382025c12f009614e448686370f3e08fc60d8b8701de051c216897b017a1b84004423f8a7218dc3cf890d04a62f9c11f8b5484a717dc29c86310b9a072a123c48b18d2168462e41e3a91a0b04349404ba82604bc0258c1b195e2e1c216860f042a02f419d81e30f3e18dc29d8ca10487070c243900883c702f4216800913d613cc803404b825e1e8c0f1860d081607b411f8b5516ee17cc0258b67077a0d2c39e845f19e60d8c02b956311fa23fc0c4871916f620d441e86930bea583c5a8828106e2136c0a18c5b1045012e5bb84db0be618340f6804b11d623e442485732909012e19d88132206359c370871916f6083c02580d4847f122c306842f042a08fc5f98baf059e0cec1e48634847f10bcad194b90dfe183410a843f047e55b41e48801172a38bc07d82b4847f18343d941e396be2f9c2f987a32786309419d843f231643bc3f988eb2c521d34881880f018e050c38c86e103d2078c18283af04d21dba097d413025d084e0c48692825f2d0c5818213164614e431b879f168e2c6c1a180ef165625ec37886ef025e0cec21f829d0d51084e5918b39042608de3d18b46842717bc0f78b4716360d0c5958213041e035400c801701c3027c11840d586760b3c17980d5014e03840194213967e0c244a041f18be6033c2de88f50f9250bc101407b80f64c820e5c5f714e5055621f82b4828f02ac1e84127968632c42f687c081e7000407941018c2638aa07ac82719da0e0a01bcff51fca3ec47fe8247006e4002079c7a31709038e2588f091761038621f80c506420c9c36e8a8481ab10fc13b9287284502c61099519073901b63908d6711d61ffc54640618002306202bd3e10f01014e0008c4c809300045eb40278f462e1a00ec0011705004e0008cb4801f000465f400d991e0006000815501e90006009800f004e003400085a70b5a31242868c44802700040138012801f00040078b228003014c013800d003a169c2d8814d239a1c6400085fb035e50c464d4001803a014c2f380272b4e163c02b80010c0e00c41218b7a8003009c024800080af169c01395a71961007602980272b4e179c006804900ae17ec0d7806d0a8a18944518061003a181c11f406d804e012403685a515dd01b6013804915c5015e02980272b4e0124576405380ae16c42d685a7001e02c40298b3708261794013800d001e14dc1ad88eb11ee215c38a806d2a4a0354599872b0e4a10e41a0803107fe56bc58140d5891e594a058c00f167d022638c80b080030004440406d801e2d0a033c8f921e210d44e695452972340c11580d880af009c024800f1565014e0a3800f801e019c044805300ae169c2d88c49024e30ea02bc053001e02240714053804e0004007805308960f2c311937e80a70a6400780670b6203b40298057016e31ea02bc00f00ce03b423c85ff067609ac1eb80d306fe31ea029c6b1001f009c024806d001e2adc0188aee801f179406a81f100da03843038027009203d40068acf15de101c029812700ae1364571832d001e0ea206ac0e1004e012406a4053885e181c01383bd00a654b43a4960c81ab179430380f5004e2b3c57680f31acd01b6013804900da2adc01380e1001a17fc02480ed039603540b5810083e3009c024829915bd072e01380490cf105560138048828f00045a3412781da14dc0e540e1804e012400ec00115e500463fa84112a0e11740aa40018022009c07a814700010046008801d134e2d7a00ec011004e00340248acf01c21bdc2d38b2318920074071c5ad1889038600881471861004e0248ace8023009c00980670022179c2d3858f0ffa23dc07183cb0dee354c73383db065a570411b85ad101e1b8417488e316aa305c0708c1281c7004c008814d004e169c0338361028e473438c80e30bf650c464640e3804e07c2008c0130022038c09385ad167e1f8c070c0130796019c2a280e0824f0044581801101c6101c00983cb004e16b459f86091472150c34e818904f5004e4d3801281c7051c0088b328027009c0248ab70bca009c009860901c6569c25e86290a5e) (ReplayFast.packedGroup 6 0x119410881e100ae183c70b965d2a221772025c513205d007e029801f28262d7a00fc1571646007c618842d0126013c624812f188a07340258ace839b183c0c88586825f014c049801f0f5231440ab804f1892183c3cf8c31085a2c8c501854f025e2b3c0c88cd5254a200440388ed1206203c88194850daa1c3433981cc844f1e8c061409380a6024c5678227189218dc29d85a91875089e5678053294a311402986370a7616bc61d4093844e2f9c00f8c3102ae2c8c0f7805300ae185ca528577188a18dc62085ed0a5214ec30984db187611d41f980c704a6252c2aa89191092202443882c50c26007c618815700ae10b410c80fb0125094e3098529003e30c40ab8057085a1fcc3fc90f110e60864a3280fb0dc2024e19d8092844f007c61881571646014c1298acf00ae185ca528577188a18dc620853b019e34b41138c3a84a7055c59180530392094c6248617294a15dc6228181029e21b46208c45133630ea129c01f186210b40ab8b2300a6335440087f51a5a3104126c5390c6d007e9fb80528003000400f405b8002016a123c0012b85090e00092ca847f0004aed422d800254e2109c0011525083e00085b683e3000429941eb800216ca0f1c001193107860008cb88387000457841b9800232b20cdc00118e1061e0008c9c82af0004626815718621ebc0ab95d91861055e0008c4d0bf235445f3818718a2055c5678409033630943d18bbe8337061c62881b9038631243d1819a838700046648c4c8373000462685f91aa2061c628879f0336312430b92290a72310446a85ef11d606be26d86408337000462685f91aa22f9c204818718a210d40ab8acf19aa282440383cf12062e8419f83e2830f000462687ad186218640ab8acf0bf21ea42bb9411282e3104622895d189105c639980e082af00046268157005f000462685f91aa200bc31b93f70a7230c432687ed0f46413a0abcd0918a1030e21a8615070a23f44008d03042e1ccc236404f8002313430b8b230f3e30c43d48c51009e31142fa85451a5e030a027cb23081610b40ab8acf177e33ec4b28c250fe60f3c027826f1741055e2a780010c2a3134591840b085a185ca3c8215188212645f3833b02ae49e421f875b1b36027c14e818482af2e84612822d0786140a025c02f02e2055a017c001189a00bc5af87af009500be0008c4d0bf204bc62289f5005e0e7c61d412f825e082c6a3804b16bd05c600087af189904be0008c4d0bea04bc5af89f50aa24fdc0abc057186104be0008c4d0f5e000462685f50c26153c59181c90f3e30c402b842d0816185c2a287a918a217cc0c38d2f0fe6335a025c001189a1ea4628879f0bf235440258be701ca367c6708c25025e3122025c001189a31142f585f90f52314461881ef0f3e35440ab86170c56312402588eb11aa575c0768292809723e40258cf3188213ac6124157800231342f594790c62310446a87ed0a5214ec26d88f3187621cc66d414798f603d63d18ca0817f0b3cae5911e812702fc9b782cf103e048c9cc8093056a03d4897413f8c2e0e6a09cc3ff064d04d63bb877900dd040e7a287028203102c958943281e71b24066c7a9019a038622393ce819b1524a6640bf87ca4d5205dc683119d02c628f9008811b0664878883b0161015e0008057017a02ec5a28cb91706000462680cd18e202fc04640cd8002183c216819909161b64691965d0f3e32d43998143088e59543cc8197060d02fe000860f189a103400f8755088602fc126852717ae1e7c1e4869d0abe18fa046c001189a103460c80cd18e20d2c16f808c819b000460c8c4d003e02fc126813917ad02fe00087550c1e10b46268cb502ae569cb2e879f0b4206245cc876d193a0ccc36487308177000402b80bd168a32e40008c4d0002440463883bd069602fc65680bb0c1607b42a08a871072246205fc00124a20674310844927ce007c11a80bf193a168405dc1031969015e0008003017a2d1462684652b4e32d2001c001017a000c32f8cb9189a119465f8c7106c606246864003800202f40018015003e2e0c65c8cad0f62119465f81af0386038200ac0011689000e00080bd028e000c32f85f109ce007c00a84450216050415c81b90802048c2e585c105aa224a00ac001081652340558693028605840b8810d03be048c06380db04061ff447b8cbf00021e8ca9c880e80070004b0085f1081607b4001801516fa2d744bf8b8501e62d9430684db0e7a1cd41de834b08be33cc1b1805711fa23fc48081890e3a1c7c41a88ed10461eec41e87c70d26203c2c0960f169e1b8c13182810c720dc416681430176078429180ad0a562dc200ac001027e08545d684650002136c09f85f1081607b42a791dd0d3a590c42780cd109204d403385751975000e00096011706072409f8215113e0004205854f003e000c00a8cbb17a21e8c1e484c2802b000400a87a31a0a327c1e48242802b04fc205849903860054804869d090e27a200ac0012ada0f244008b93002a03ec0804003800204fc2f8840b0a9e313c0c38c390f46440c38c87b10005051e0008b45017b02f400c94970bea17dc1c881471882329436c8c62828f0064a0987a90c6e14eca4b85f5028e2dfc5b985a116f5051e05e80190f52525c2fa86370a76051c29483910422078c0f584db033507ae6248cb10db2))) (q (ReplayFast.packedGroup 6 0x28421f83e7076a0624a1280fb047e18443cf82ab04ee21a400e8435043620cc40081c311da0a746b389150462004a11fc81d003d014e1a08463068210fc40e94b507ce10741d983b504de0c74422829508f21ebc1bf80490386014c1e6823f1fa50dfe12c829d122a048a14ac7af05290dde05486eb17290a5621f94b507ce0ecc1378049068252d420e864d045a207421f83e707660c7413788451fb63ffc14a900e863310fca2e424186324b5a0adc4ef25be21f40f8415382b6090458e414d803e05340a9437583b240221b5d2450c650d6e20487a31506114a0efc4790216343436d81de843b042c119800104390d66056853b02590d1e0c892a480cf18540334345868a130425f84a71e810d1645284c5095e433219ec4ed0151072e29c81ca8097012c7c543338b864d8a168c4f109da3db47b482831ee10b36216840d242108569ca81e68373007c5b68c9118b227bc64641a797761cf45d241598b8a4bea098c7412451036e2fb955528f1030616880db018a138c40d40a9859a000e0dc81590372030429d8c950006016c05485af194902a60488caf037204c465485450c2e000c02d842f034e1e7c697884f044e02a41998b38834f024465781b9026252946544131800604c402d40c1812232bc001805b037203042fa920716ee08541bc8b39044e069a10ac1b90006016c30b81a7995204c6b1f8807120643c4427800300b6184421787a30cc60ec4054948518c60f3c00f873306890306001805b037232940988617018104c60488caf03720de459c813102b3504c5bb41318006016c308842f28661fcc87887c5042e2314631818919521d6c9ba8ccf003d03de1c28850812306e42ab8091194a000c02d80c18b4632a2048cd890371000e0dc81591902024400f94cb167203dc631842b00060f0c5e4948d02de04c465780c116ee184c10a41318372024400f94cb167203dc0ac8c631902000c1e18bc9291a050c3a687f311f21e8caa18cf316ee069c65440f78122007c0ac81b9299604c407b41598122056400f409186c20244166c1b927ee3202048c01f059a2ce400183bd0122318a166c44b003e07ec02b8003077a04c463140f7967232040dc8391195e50fc5bb805713560b346524091837203dca658c81003e0f245e4958321f208f40484131837206b43ad96490e8249e491484c90ebd000e0dc93f70262007c0dc8c8100060e446848c6316720cf436c8ca480073204098801f082632bc21787a308a6213c42888ed1ace32940018b391b3e0394654835918c5000e6408caf0f4604c400f842f0826114c42888ed1ace32940dc81fb070a000a098c13102b305640dc41318372532c59c8c81068e32bc3d1848306c604c4652833d18c650fc0d28b76868f32040dc94cb167210641c88c6308560cf46528347089e21443fa835b0e990d8e2f9842f0f46120c3f388510e3223b4081413183721e7c3d487bd026232ba1adc55b200d0d1e0dc832d194a0d1c5e489630842504c5bb863f0f3e1e8c31b8caf0a76155c64a85a119510d1e0dc840b0156523477781430e9a1fd442884530f3e18dc29d8c950976401a19ecc8116720cf41de89ab003d0cf64d5801f06960cf41a38b7686b323e487881b91c2e2ddc30d8d25055a1e7c6798cae868f06e42fa9497195e35d41138ca8867b10ac0dc861b1a4a0ab43cf8caf2b460bfc6798851070a32a2081c1030ee50ce6a65805f00b5054e0a9801e8667353400f4329885e1402184c84f086e115a07bc41f01ed05663d78158860f55ac8ee42f5ab4e1e7c22586d90f4631cc4dd85dc85d317cc6a942df8e1a12043a142358216207ca7382350a790b160628914858353c402b42b98c362472156c7a9282106961a9884f034a21420abc02f055a2d52017cc170c1e00bc58d815717fa10b41608ac7032258fc15c8801003e1fd4a198c132cba1cbcb3b42c1805e2c6c0ab8bfd00c20b045f9839118360b144d58c13059b1e8c1a9843f25261fcc4758710858b2ff405e806085830b145ca815717fa00bc58d8c1700c20f0c1ec879f0c6e015c4d5853b05810b160ab8bfd085a00bc58d8c170c1e0852161c18926e9055e9fb8060805f305c3078061005e2ff43d7841f0f5a0b0c7718c1b158e2fcc2d1873d182611ec6a68156805f01842fc8c17292e306c0178637058614ec56385a9180d00be3cf93c309b210340178ac7147228240ab83cf08ce2e52017d3c309b20184a65802f01ca304c036c5eb00d90b0e0308c170bf218dc319853b0b96535c160cc070b42304a15ccb1b029a0ab40308b55057217d4a4b8c1b086a18541608c1703225972160c5f5292e306ca52879f01850ae658d8061055a2d540a683610392060460995650b4616bc3f987f7182e301c878883705722fcc1a583c1150d0ae61c8875b183655140c4928d11561d042649228855b504c0304063821e018a14cd393113209f2149c23b2cd9037e0a180de85031eac00741f783ee27741d5829c84f71e242e6922284e7192c575417ba30e05ea135cc1b0dd632ba134c66516ed098e28b8b1a825f06440c98b66808710842018a990086039c0974253803a00540f0819b001a237402441cd90224b9a097c3e727ad0296052801f02be07e402483c30335029617f83c90336029402440938e9a0052027c0150e9a1fcc878800d085a) (q (ReplayFast.packedGroup 6 0x184c046916b1232000c2d081870a6e166a049c00b0336213c42890f10fea385c3a681e102860cda046c055003e00ec055820d2b16159c0c3808d0e96152c2a381e10b42004a046c447039e212a036c9a70075013e01d89a7011a00f4031801d002a015400f800d00761dd4223806d00920cbc03081a123a60b3c21082f30c7e0ad4190879f0e0a3aeca7083a5241a013a036c03b088e023401e8063003a005402a801f0016066c006842b015608342b3806d0f3e3aeca7081cf07fe0784b2a8323033238543998e62811b00f4031801d002a015400f800d0076002c0cd83c3089a0124055856700db002c0cd815f00c210dc8788e1703c23aa42a581ce80c7015400f8ce51a9a017c00980a9045a19344ca818708ea407a02ac03d001a1034005819b085600ec1a583bd00aa0054036879f0126018403188eb11e223dc41b8857044a111c4d3801d03de211c1638dc5011a1c6439081e123fa004a049c00b033603acb048425040e037c009406d807a00ec4d3801d00da002c0cd803d2b2a0032036c055002a0034005819b077a0d2c1b0840d085600ec036819929c20782036c2bd1ba220043dd82dd04dd0156006800b06c200ec0fd805712b2007417a80131a9e06243ed800b03360ef42068246807b528401dc055007a0d0401d403d80aa00f40f0800b0336003c2198cf311fa1fd447690eb1a02449c00f87e5002a01841a58d6703da17cc407910300261eec116848505ca0074101836d13dd0156007803d03c21834232800b03361cf4006948511fa015400a805702ea1194007803d03c21834005819b0e7a0034a4288fd11da015400a880f0f6201841168127003a34340ef81a3033a3c5c0c38235090e01241e190ac80ab1834005819b0e7a521447e88ed048a01840318735003e017c001403d8016066c007843311ca00740f78615007a00343d88465081a01541ef8245003e0004030834b077a426c03188eb11e223e44238837290a56a46e240638b7a359c0018ce100250156006840d11ca0074005819b002a17cc92682eb101e0d8c03086e12a860cec512884f014900f600788e5003a1854005819b086643ac1a084391a0252d4893803b07d200f447590f111f21e3437f9425064603ecaf2821b03121a4c0d8403d802a17cc00f88192206359c1168719002611e41ee80f100a900ee3cf816a8017002c00f803d001a101c031801d012600ec0e1822907960624123403b80c60074309806d00760054005800100c6007401e800d085a024c00f8755054e03940098d6711d623dc8788857042e08641d8818901f60f241db804904ea02ac11e812280db00ec00a803d001a018c00e80930016007c00780e500da004a01dc063003a00f4006842d0126002c00f81fb05d2569c01d81c3002659246ab875b1a561c4c30982e080c7269c00784410016018c0dd865f043906ee006801f002a333c16081c28127002c3cf800101260f540b5409380161e7c000809302d7118c232409380161e7c00084630f3e470400e800b000200343aa91b3243e00ec04981c31aa21dac15284eb0459024e3aa81e1003a002c00f8191079609740b5403b801a10b40f0801f002a015c2f996590385002e031800d00161e7c23283d5236652a43ba8443129a1d5400e85d10c023aec0c4842d042e20043fa8241039e00ec74684232a6a050c049400b801600540ea81c3037608cc00e400b80c600341a9800b003a10b40dd829505160a5c00795451a06042e0c48696801717cc0f68063001a0d4c0fa865f03864d9c0f0810b02fa018415f842f001e25344b687550ca20a44024800b065e0f3c305909506123e441bd9098857f018c00681f50cbe070c1a9936702fa01842f98361071e0a2c15f8787129a25b43aa865105220124005832f079e4254a418ce912ca426434d867305bd0afe085835326ce078432f81c30882003400787b10c1a1e34a4286270e6601248d383cf22d63cba145c8fd11f20a2a0ddc063001a0d4c21681bb002a0a5415f963f001e0784aa2875b058506ee68380130376168c0f042bf80c60034216894d03120d4c14a82bd8c26085a14bc063001a0d4c0e191010852075400e81e1002a10b44a681891c2a0a5640090f1051733fc16c842100c108a60318295003a007c2098001001a0f2c14b82290f3e47043aa81e1076e06448b5828a852f003421683cb001e11942614295803e0724031800d052a087400a4295999e4944007427783a23eca137c24500c1091e309869c82d70124206842d03c2183c51c875d0b4620cc3cf832f0026005490f816b02ad08a62068a09045207846a78012846308c402d423fa31e4642118c1810389041e681955b11f9034619085bf0649018e1a092370079014e1ac80ad00c604aa01ed127007a01240b18341103a041c01e80531e8a034411881c281a320b40688fd284630d0440e8053020e00f47a282bd075e03447e993f9243100f63f882ed04de014c40e84390682116c89383e90079041e029881d08720d04231845b224e0fa4118826f05da00f6a518767057e00f408342318462197c1a0843908c61e7c50980530e6620743aa801f001e007468188fd2ada0052118c81d048d028649c80b280a70d0421f8a1308c6014c3d7801480a70d04029846301421ebc14b800e81430d0423187af0682118c02994b507d2) (ReplayFast.packedGroup 6 0x18c5b98c07088e000430c879f0f321ccc0068557072230ec64d8d2318b9018e000806328b6301a031c063166d01b66c4800080c7000430c8c07001a30ecad382ad192d000e0018ca0805f53740004003802a2dcc000802f0a72000c26d80630c2e1e1c07a808d0bde301c320945b06761fcc42788eb166e1d34049931901620db4933801e80c7018c00a8b7280c7326c000802f0a72000c3c380f500c602349e18ae3180e317405295b71785018e000802f0a72000c64d8787089603d404680072786301c62e945b067607e402b402f8f0e112c0a380b900021e1c0438c9b089600545b993c318ba018c001802528f22cdc02b85d102fa049c01740638f0e02e40438c9b000200545b993c318ba001c036808d00c60d7460340878002185c047947906662cdc00184a5010e2dca05ccae3081a00545b98bbf18ba02e40528c9b178628e4233801e8173103400a8b73177e317421780010c2e1d6c1bc8b3701860ba464b801f12ca0f3c4338bc280130f143d1842f081a0ba400440b191fa200442894b91a062734aa284830dfe03ec1cb82b5087e3172052c0b1079e185420680930a86282462e81e3014a2cdc66781a5186d02c63c380f4814b516c1e78c0708120cbc3ae8c9a81271e8c1d8408d8f4610b42f786eb0b7a149467488eb0ffe3172036c3330b8217e459b806d010f328469787f311d62e3c40780c70dc201e2036c5f9166e12642fa85c9000e301c64b8ca11936569c9e1801f22223172031c44b245202f4914945b02ae16f44758ca110be326a030c5cd0c6501567d284ed1f410046008800480a714643ca404f8c2e0ccc0234049a4520002021c42f06b500f61998000807718c400040318c2e000200ed13500010056a09800080131f9c4b2952d0652002438686d50e76199a009c53b00a5003e30a80b8801b06dc22381a10eea474c17982b50e0a1d14167833b06421084060800d04e20c6400093f7002601f445a87071666097c5898b2b16060f0c3098015100e1f140074015907e155c5a181990f5205c41d14013800206843ba844723a60bcc167833b036e1084060800d04920ad405f80c700aa136c00985f3171e1fe4439866d09f5004e370830304a20332007c29900b50036136804280170acc19240018016066c01d81c3002600740c78431001a00f400086131066576400a40018f3e00f40008061081e002c0cd803b0386004c00e818f086207bc00683c106960d0421c87ab001e4a94aa286ff1002200c41e839d28121eea000c001001a0a0401d80010f3e002c0cd81c3002600740c78431001a00f41e0834b254a551437f8803107a0e7412f84948003002c0cd803b0386004c00e818f0862003401e83610002184c419801507e245a2009c9a7001a058c007803b007a070c00580310335003601e803b0386002c0cd800d0026003c23280319a6200c40f04013934e003601e836100020034203800b033610ac01d81c307820d2c00e81ef031e0124223861308f61a7410b88330e661e7c3ed880110060054b2a879903c21eec41e85cb0b82168c163839d0026097c0cb832107ae15aa024c03d001a101c01d81c30016066c0078465177d00f600f90eb003e0034206806303c200f4005819b0076070c1e2842b00da013c00a80490fce002438c86e1117608b406585a9030d01b6006840d00c6078401e800b033600ec0e18193078a1e7c036834907de0d5c0468087039e1cb44d3801d0382315c7e287330ef61dac7e14087810e01b2046c00b033647143cb84770039021e006806303c2002c0cd803b0386064c1e2833b06aa0fbc0d082f307ee3eca036c79f001a103403181e1007a111c75d8087039e49540364087801a103403181e1007a002c0cd803b0386064c1e291c52a7501b6006840d00c6078401e879f088e3aec005819b0076070c0c983c5039e1cb40368cc10ed607047e1877b1f8901b6006840d00c6078401e800b033600ec0e18193078a1e4c0a0953a80c70034005819b0076070c031806d0fb6198a036c00b033600ec0e1884f10a243c403691bb003901b63fa800b033600ec0e1800d078a10ac0ca80d7002a25943f3874d1c66004a031c00d081a002c0cd803b03860f1400787b108ca2efc331801d10a2035c4768015220617cc38c8102809f15bc206800b033600ec0e183c50cc62824428801d11da017c04380a90b7a0182024c0490016066c01d81c30326007c006840d078a00542d185f3007a1dd42b7842b0426198c00487e72c86094c42788510ce620ec3fa874d0296051402787370e7e1c8c46885db0dca1b8c0308055836e02a2027c01f0016066c01d81c3078a10ac10983a3074209841a4834f1a6e1c8c03088d1019218ea01ec00b033600ec0e1800d078a003c232873d0c1a0ca201dc03d0076015419f800b22ba0c4c188804f001a066c02483c31f0202c4808403b809e0034005819b007a0cfc02483c30076269c00e842b0676018420b8001065a046ca59806280ab013c006800b033600f419f8049078600ec4d3801d08560cec030841700020cb402a8063802a024c22740558676000402f94b3045a1934b348e6f051d013e01e8001291e00ea01ec00b033600f4006842b009e015400f803b081a018c0368015003a024c22a879f1356004ca7081e10332113c1e1804901563854404854103da)))) (q (q (ReplayFast.packedGroup 6 0x25419d822f02c2015c044401b80b6000400a833b03ce040c00d8137038e0bcc03f807d024a14ec08287a9037a070c10792ad26d2038c05e96310c79070e3b4820e837b0ce40b68fbd07ca0fa4195940b225e44c4975879a820b000402d801503ce006c081813705e6049429d81c700fa1a24082833902da3ef417e825b07ca0fa4897832a820b0cec00081030d1247940f38015026e071c03e807f00c606f439680cd020a07740e1802d0eca083a0eec64d04d659a425580cb21ad070e39e862f175d0416322810481c70cec326806301c506f619d8001020647940f38015026e071c03e807f0c9a018cb0280571b12038e071814120e259a40d3d04d034e2ed20dbc077218d068e26c801f16a22ee45e9834317b501160008159022a046c056809f056203c4022419b862a07943e181dd0e1105e60bc8b0b078e2c9a0bcc3cf078a2c220a0c063067604fe5fe86eb0151042e09f8ef6820b409c0018f0081f7043c0a040d58c5a030e0d180c281a31d6c3a0407180e2034480e81b7205503460fa81c3203102462e085c30121033e83491dc80ef08040dd90d480e340a480d81bd206d0046008805b121a0002008c077156e01c4108861300c610f4000861700b614e40088ac7019e0de455940cf80c62b7c2168001044e0b6457690f111f2569caa294850216007a03bcab700e20844000861700c62b7c02d8ad9087a14e41bc80111566066c56340718002016c038853515de2adc0318adf0422161431b879f27862b6421f807701a2033c196949910be213a067d16b087e4b5c06740d1a2d61ccc357817925560cb406840778002016c03885350c6e1e7c1088aef156e0354000805b00e214d431b879f066608445778ab70c2607bc0318adf205214744279499065a03ec132802d031215ccaa292a510021bfc28780770f2a484c8ba8aec81f70844000805b0a6a18dc0318adf0f3e2adc814851d109e52641d88767205602fc15180af157d01c65778ab700c62b7c0658211087a4f0c56c8213206a217c42783b129320cb40388fb504ca15f43b38d91205603ec151810480e30cb45778ab727862b640c492a50dfe0da455f807105423bca109cf17096d084657980010efa016a0a8c3e52509001600281510c8506c68c181b083af0f145d7413f84023bc2099cef303763bc207fc13f000103f61cd800081df14ec00040c384264072052d2f706a204aa032d64502490046032801104524fdc56f918b0fe6213c47583070e99019619d945b014a019491b8aaa80cb516c0528aa700b603bc07e95b700c9029600f805b086a18540778539067604cca74821880cb0d4c210833b07d60b3c0d0936f087e019418040118c2a1e1c0eb821100b614e4a2d822d12222aa4ad38ad527ee02940618adf11fa20040e0821901fe0042116c4130c2a07bc16d82290be64fdc56f82ff249a0ef4185884f101e54b442e871d0e3e43c411583990daa1a5433882188453516c55940fd80b603bc29c945b15b22acc206924d00b6203c3708506802352e4681842f00b614e4a2d801110a20bfc56c40118d2a07bc4768d6704522abc07e87010be6004488142298e66016c052847d0cb5089613b8eee84434c4c4c69160843b106420b8b1a843710fc8d3420f841e40ac0dd901c834708040d1901a8427065c81b420f83aa080480c41319f0a06ec7c140898152022400f8bfd295e3222022c6170666011409840618b8a0182106c2f3056107ee0fd9464840f42940dd90aa83e312740f841eb893a07aa101c49d0919000e25d8002840312e400141fb8a56000a0fac4b50005078e260800283c316a400141df895e000a0eac4ad0005070e2548002837f129c00141bd8946000a0ddc4a1000506de24f8002834b131400141a3897e000a067d18f019d036e29c80da817b112c05e415b896a056a02bc44b00ad067619d826c833717cc17541998e9a2d0a0c9cb7f010e31b40c98c8c832f12cc00141959912007cad38b32832700043d483c5031e0e3c0e4821129c254ea04ec5af0005010636186c90a7618dc3b38769015a079c498813700260cec32686cf002a05d419988c7093a0724384806f14d21c5c0e3837d053e15bc9158111032659a404e820f00821c2c448419386ee0a1411d82d11949027629d86370ece004c19d864d209a02b40f389310ed2064c36781750d8624c429d80ad03ce13441b7807f22de15bc04e80511db63dcc7bc88b11edd027605681e7126204dc04e82f3030a0b54b18832a832714ec056808f0ca5061e29d80ad09ad05f658a8a4915e901067858f4f0082090c79c41758d063b320b8c637000105ae29a800082c704dc0de875b2425057e149837682a7185c1b541478bee00020a2c00101031acc040861722dd050613381c481430f2c00f407180e20282093c071273e4a040df410383d2071402d40f58bae174c2c4858b077503ae19d80a705e604a206fc22109ae000a06bcb6d03223232067d16b25560c82065c487000503260e481528183193c74840bf89aa0d1400140b98962000a058c475000502962fd85f308321fd447686250402203c2e9850a8007018c00140918ab21dc2046c7af0001000e0018c7a80c74fdc00040038002000c6848b37011a14a4000800300c617cc29c80910dd634b40679406811b007400140878aae0002031c003002a) (q (ReplayFast.packedGroup 6 0xcec32682730a7203b405b80388067103401940418082011a022c33f065a0cec031800700420874022804f00c2168c597406180c6001c06481910c1e0004b2e84350862168c645839118a5013eb1f875d10020f3c1e587f5160e33ec5cd4045865a0cec0038021043a00cc19f800700420644307806d000e018c19d804f008a2eec5ff8b35079a08e42f983671065013e21a8b331066007a023c0631911011600380630676000458e8bdd186610541c8806d183a30ac3e29261285900ce050875c8043008400a8b03008a001c00a833b065a00cc0238269009e10bc3d18057803e0d7c054404f802a001c5c385a300da2dea023c0010bf2005429c9461170e00044a98143049a1e7c076833b006610342b78007002a0cb42178157003e0f2c228885112f6209441a86e10662015a022c021002a2c0c00380151a9a013a010c02100660114023801500af0cfc5a84047800e0054023804f8b462dea023c007079e0054196806d1e62009c22b4045800e00540a1814f26ba2dea010c01500422dec020c5a3000d00862b78007067e00840f04039a5ce124c05f4021800214ec010864b0d92393a010c33b04aa00e43928041040a1bd437680010a76005419d965322d609ec13480208083000429d86551c9e1da431b4039800214ec1b74021850e2d4200dc1e1000f004400080070a7217dc914877d0c6e05643cf801b067200640108039018e044406e833f0442079c0f4825902861d1c03f807d017e1da48c2963106561bfc0228435297223f448287f510ae01041968b2b009e011c589404f80c62cca023c40d011501160318cbd192231cc5a3889707b1010620c81fc8073006401c4021804200e60008539024a11e408488588043005400085390c6e1e7c3be85f72452031c07480dd004200cc2068b7f03d2050c5818b8703fa1fcc3b388f90bb21222019c01500c62db2010c0dd002a000429c80bf006605642fb922900422d42019d48d28f61d1a010c0bf22d609fc1108f088037001c19f8019000214e40ac85f703ce006c12c85048037000429c86370bee48a4012805700c61df43cf80151772316400f83bf03710066000811b01b5001e000805b00360cfc0208019000e14ec090811924f202e4389943925b63c5c8924007800218dc3cf815900320084031833b084e00cc003811501bd001e21f8125056202b448a800703ed00ce08d80de80330084000806306764fc400c8637087e00cc08d876724f255ec0f38103053a109c326805700a206140a086f91bd2173c01c862f177100ce00c8021087e00040ac86370ece4664abd829d008a49e4a7b8032808b0454162403386761934092927905f6015c023401980420004031833b0a76048408c9071087e0e4493c80192816079cabd832b04f235bc36886810d121e7c2138141000e37a401c40218002005419d832d0bf2011401086b5009e3ef488280bd07ce0f9420283e902d21934a1182f30066342493c8125016a00a429d91a90ba6018427192ad20e200d43cf8769065629a40a087ed04d20ddc135825f04f201bc1e481ef085a1854334820708a2213c42988f9045620843c6878b05521b54386869506ca08e43488638809f01141694021808a0004010853b01bd008600085f903e6037c05c811f02321c4c7de83e707ca0fa41f6832b257e4b6c010861701ea1392022c001022a046c090809f012a3ef405e815900660fa406240418036016c02080950242046c08a80010666056415889150e8e07fa020c05b0036000419c833f03ce040c0c481ad0352067c0b78747008a013c8b580010c6e1e7c0a1833b0c9a0104a7b8034809f040c0a181890676000429d811f1e2e19341068035009e0182022c00103ce06b4022853b1e2e02e4838821a808b011405f843f234e1344838404583ce06a40d694f706760112027c79f0081011e0a08034808b464c1a8806480370cfc00d4041802a0cec196814104d2098c206842d08aa213c42890f10fea16ec10b4035806a3d0c0dd8f38806b000c0ef90be8037000402d801506760cb400d80870c9a01c401a853b0c6e02b46ae8931030e48a40ac879f0356013c0ba85df00820b5c36f86ff062e0494063862f06ee02a402387d1081a023a01ac0010c2e00d431b8333008a037c3b382150b25023e173817c808f0054031833b16962eec10e8a48806b000430b812103ce040c0d5803505320c3c8ae81b1061a011c32b864b0b6a1a9c3b785d50bae0cd43984035800200d4a0b868901221d9404740358242079c0d581030232047c19d808f233e1d9c0ba9289056203c401a862f02420cec32683771df2403c7f78a752059023e090833b0c9a3fb41bb8ef9034a4102044d19f0ece164a038c0010c2e265c04786b70a76048408f811903ce040c7de81ab02d20f941f48033041a174c271804703360caa00dc05b0002005419d801b023e046c31b913503ce040c3cf80f90bf20ce40b3816d05f201fc03e80bf0ed2046c19d815f0676193400a80632cd2068a00dc05b0002006c08a8121015a0564158891525ee02f40448a9d00e102f60ae910481130cec0008121226a030405683330c6e4bdc071931f011202f41c5876900e1022619d80c100c6050404440c1a69a350c06093e881131934044838b0ed21d8c14381a681c702b40318115000204840ac82b1122a) (ReplayFast.packedGroup 6 0x2049c62b0001014e2fc8000804b00040499479015a02ac04d811d013e3d6c1079019039a014c012409f815a02ac08b81bb0002083c09880470a3e408204dc09b205206ec80d409b837e065c80c4093a69200040568095012618dc06a86308127001408b887e80f701ec0954091a55645ac192408f8a2650ea045c6a50e260e341924081800a02041924083800217dc350817a81031d9c0028a9d087e0adc74c405f81b6000201ac863000100ce000945b17fa14e4054853b000a00cc08b810902263ef4375864d07ca0fa411f803480670004a2d8bfd0a7202a40028033023a3ef4375864d07ca0fa4013832680670004002945b17fa17e429c80a90a76525c02f871302760c948c386eb0065017e000945b17fa02a4375805e80a300040288267026e049c91592290bf2472203fc1d9201d01f67d9857b201101d603a932080ef134c05c4071a8b60002037c065008901b63559191000a01d4111402b80563f44036890a8057278c150802a80db0a0c14d8f1080cf043c1804045808a3b7a032c08503b60892030c1e3037e065c799405f8c9a00d202bc2cf0d760c82029c4f30151011e35086d128164ab40b980e0804f009c2668ced0049010e29c8000804f33b40778026807f352414686c080730014096402780ee06dc0ea90be804b407c0dd902c803304cc00181df2031003e0078f3503be42f2007c00303763cfa003c007002a2dfa003c5f91aa2305c6848cbd000a4fdc646800700be02a432285fd0a4a026a003c00727ee32346848cbd001e32c46af801e801f353400f85f91aa2305c6848cbd000e00149fb8c8d0c8a0f2c0078fbd04120f941f4816502ee00645bf8459012500667de83e50bf2082430d810d0d7e093a007c0ed008602a2003cd090bf2354419c8aef182e007c00380e519c2537c0b6820b1a8e31b405480c7191a19141de86eb0b7a0bc4197948d0345001e5778cb10bd60ce400f87210bf2354460b840f1a12001491b86450f0223cc43980130bd6009405486eb016207ea002c03900da011c002840d002a001c00c802700c600e42a7832d0cc2003c227884f10a243c43fa8b43197a2dfc0f69545031619140cc85f30296019a007c047000e0f3c0138019067e2f4a002c02700320cec60b80470072353400380a10072009c00c8063007e00e403680391a9a007c0138015008e0064330800f000a2dfa007c027003232f2002c1ef065a011c22b8851106a213c47c90f1081a00640038615001e0ca4aa294b90456062c0c6869500a61b543748005108e0d34324400587c20b241718373000a0dc2029c8ed05de1dfc165870d0c8d00fe03686448073006401c803e809f0f3c1e28baa807300540038019004e018c00080390722064a01cc019004e32c401380150032198401c800700c60cb4206864508aa21443fa942d1685011e00c803f80c6009c6464039804e00640318c8d0002006401385f9292e001c01c853b0c6e0de43cf8601067e011c08d91c70a9a103401f86ff0b19011e19d80150032009c00085f9292e2dfc01c853b06f2180431b879f0cc2001c1968047042e43c4427951502ad011e0c4804583a6089201fc001007214ec1bc833f007e011430086370f3e009c00a8019000e15342068b7f0d3a06241124045800214ec08a811b1f7a0f941f482bb01021964020c5151a7500fe01c833f000214ec1bc86010c6e1e7c00c80270bf2525c00388950236471c2a6840d0b1900e600c80271962027400340339df2000c80f4027800200cc01385f90e71009e013806300661e7c0108c89002a2db40438c91086a185400380011666053c2c8965d18b2062406887388067021c031802719220cec5fe801516da000430b94790152136c2f785bd0c8223aa013c0870002185c003801506760cb401385f906f251e439c811f238e00cc5c3826b085a015a019c0a90bde007c1e5840d085e114402b884f035e09a2013c087006608dc04380150066009c216879f0042021c003832d0f4632dc08083cf067e2f6a019c40d002a021c000832d006600e42fa803f01061ca201fcb8701ee526201cc033081a001c00a8087065a00e45bd85b9170d00e60f68729109e214487888f90fea50cc53b8cb70c2a2734aa29485297217cc1668b8f031600fc06c4033881a005404380010c2e0cb45818b470e52213c4288d2f0a7e151459f8087168e23e4a5c90f1139a18540f7805280435294000401b8bde17cc59640198066000400d811b238e00e400d833b003219340038021032215bc00a8fb91ab2403c0ec8fa68037001c2d18001003614ec00c803300420cec02080391a9a59b2020c64d032215bc3298ee503b63f0a01cc019004215bc003833b0282098cb1f815710021fd469680a880330064019872f000214e41b74019800200cc02f8539000e15bc00c803900821a9406f404183920714aa4916e80730004019805f0a7215bc00381c9002a18dc01c89392392071408d897b10de0e2c3b1802d0af20dd47d14039800214e40038021032200e405f81151f6a3edc2898f7a8073000429c932f04c900ce1968007004200cc0c8856f008a0104023804f00da0cfc00381c9067619341398039171603b44a980b7230e04541f283e902ee0abc195404f800215bc00380151f72599408d8d592209011e00086e1028203b44bd40398002))) (q (ReplayFast.packedGroup 6 0xec02a402f8002001409580fb0259002e000800b1f6e00ac0e98042801700ac000802f0faa000c05180130002002c07180bf2391002e00180a30132004c0009213006203b40b1800a805f00bc01940438002402a01cc09f001100ce0008ef4805f004c008802f00023edc0428001000a04ac09682670cf500be0e8802b80260042012d037203a13bc7af4019800602bc367800101bd003e0018025003205ac0074025800a0092014c325087e06d2012c0190036000426780028037000400d802500520c9454e86a7087e04e2014c10f01ea173406e401b8cfe006a012c1cf0105008e1679137064a0f9403340198006008c00c800501fa05148eb4023800600640028023028a03f2011d34900550066001816b04fe03a40b58104801f13440074007804600641128003000202bc04c803d000e00c4024859501da4d242e385c9091e00860008005039248647fa900b200e40340c08057021e05247c093b31b5e3f9a003c001004608940018025000e00040b8879f19622d0c00e80c9002a0082011c003044a02dc00080bd004a3ecc90c80e5016a05c404c80b90a9e00640318023005200bc804916b006500be016806b0d36080c435919703d500a6805879f22e24024288901122b6403c05480d7168613c433089ea804b3ecc03e857d26920092011cfb3000202f407480b7000e034c03e857d0dce00a200cc225000603f42e68023003100962b0802c804705ac8e180d901fe139c057810f131a3dfc8058093200d006600180fd014202d4300816b018a03fc7d9900b0032168c0c88b7a80331e7c003808d00322d0c010cc8d0cc2259200cc00716f632cc59e8c85019e145400c401b81d203ca00bc001005e005c94a800100360084012805301da02fc0248269005a001c2be8022804b005c00d8025002a09a2012c017252a0084009805b0006403c0e981db03b23ee477c8fa7026e132c05180b10017002c01a40218002042200dc00102e2000c36780e10192005c009805b252a1bfc3b3801b004a00841bb826b04c60f3c30a8018804300e4952861503a6008201cc40d009a1e0c47b8857043e2742012c0010dfe03b4018802d000e0644952826b0045006e00086ff027e413400d80ed0062403c00381d3004715e47dc83fd2059006e10e861f00362922009c003000a004a00bc023002e01c435080030d9204d40008005007204ac073831f05e6004c8e982308047005c3508d0b000603843678001000a028c004879f0ece1da402187090da600f400184cb004a016c03880c9006a008c0c0801e8047005400184cb0d9e009404c805b033a01c436481350192001401193b303f23564132802d00d2011c027861316d501a68098fe7201e3ecc3398068808f013c0234017800202dc03680170ac501b6000803c80af3d5c806900b02b6401a026c5f30bde2cea023cb6b190a2cc42c88c5480870c149b7957c80470e2c0118d4306aa029a01dc14d002100ce1db8027825e31b40c78b7e803f007c0a695d10329008e1c4838b0842350a010c40d2a590066205952c802f1da40b8400b8a8a58b2001c001000a002c0b8803d002e003c0958039015a000c01881470ece165c1338102802f000404d9349001700040614009800205c2001c001000a00ec01880a48003008c00a800b01de000c00086cb0d42033489883ff0042005c0378043000a006408b8027056602ec01284e902a20c1400880c104d2098c135892f0c26276c0048bf2804701340014021808619340778043000620448c38447000a342c005871300ad005e031801516da184c29480430152136c00186ff01de005c64680cb0a4221e402681ef00160084648843510f600cc2b98b330be2208a010c0010d96033200bc003009a01bc07780050042008c00b800b0002025c17981228043010c0548063002a000c0268021191217a4077804709b62db430981ef0dfe14a400580870156324421a806d01e21ccc04e878f10f6016c47e81df004a208c2a98f3a80db00c43cf808928561e32026c06f01de01b2010c021018e1d9c005c0ef041d000e07780030e26002c10740038016013408b8002809b0014192400b80161a9c002804d022e0c92026c00b01de1a9400c400b800a03bc026800b01160062005c005022e002a026c00501de022c07b8005064a03bc368868100de20a43418043039a048c039806f01de001401280b3009a24bc2b4824b182503de0778117003101be07b811d01de00649ca81e700de004207bc11d000703bc00140b181ee043412b406180e21932001c10b034a000c80e400f80c2003a056c00525ea0bec09540ab8eca1da4078409581e602a2049c1f110fa4eea012c0ad012a009401891930136025405680250062464c10780ab004a024c0568117000a000405886d10d4e0c92058c68102e61db2023cc89016202a2000c047000104269978000800f001c000410584420002080c56d000103e63be800081ef049c00040f5a2c20002079d313000103c60a980008027004c00040ed86f20002074c1590001039648e800081c70ae400040e181e60002066c0cd00010376a3c800081b7072c00040d98f12000206ac36f000103264908000818f2e5c00040c59a8a0002060cfbd000102fe96c8000817b48ac00040b9a40e000205bc5f5000102d630c80008143186c000409f8f52) (q (ReplayFast.packedGroup 5 0x426580110ece001c007810f00be2984030808d10221da432680d5003e0aac0e0826517a5003e0048005064a02040aa8a9c800f006400180210012005c33f87670026004400080e90f3e028c04c800b000a1b8402c800f026a03243b4803301aa197400d864d00e2001c54e801f0051001e0048013000a002c3b380110046003400a82ab0382009c7d78289000d007e54e831b2766060c00f402180160074006802b000200140958ef51df63bdc68b8d328017003400b80030dae00bc00580af00ee48cc36380f927f9002e006802f00161bfc00e8017002a00e4919902b00121e7c8c3800f16a2023c5ed401d8002007400980170d6a00b403b80210006002400886ff0f3e02bc0068015230e003c5e98b51068e2f6a010c021005a002c020804a804300b435a800b021e0084288902102b63d8a016c00d005a00be000800500ea01ea016c00d22d60014192868d005a024434580230056000c01288bd1dd63bc43379389116e43f4017805d1dbd0096006916b000a0c940488017021e017c4084023800a004c0118fb10022074c7fa4023800a3fd40028015001a004c0158eed1ab23e740ec801080433d6c815815b2031003e32b800f1021003600b800301fe003404392bc801b000c00b800d005e02bc07f88110132000432680a301d606cc9c9813d002600c407680bd2392018c167817100b600f400282bb064a008c1f2810f28ae1bec0168035099602a433a802500ae0a8c0eb8bb8801b000c07f801300b648640018001007a040424880bd02e2005c02487410ec61ccc07f864d00c60b3c408879f0bbe171c009805b006203b400286e100b200540a18181222200340d0842102fe1fac3b380192c62037c13e898d004202a401b8025054605e45ed8b510832041a019c6f301b61bd2015c02b010a00ba015c01300ca004200bc02b0066019400b802b008a00ce00b802f805e00aa00bc04d0006000402784e7007600cc265801713ee369c28a8042806700ec02780030002133c01f804900664104276901c807f0134002916b00ea0c92019c0010006133c01d804f09ce004c0088005009a04a404c80af008e171c2e48053016e00cc80f8f8900fe41d47d38fef0302052435993b2806702dc02985c90b8e139c00980030022032427680331f0600fc7f486b3276604fc1bb83cf200d00ee02784e700060014000804d025202bc0238013001640e47c384cb203640dc83a8feb22d6457402480d10eb6014401682f70075013e00080e901290136000810f0a0e02a4000810f00f1011e0028fff00023fec0748ff701e60cf2021c4ed1f1100ee7d0833d1f4900ce00980010302) (ReplayFast.packedGroup 1 0x200740058003206e410c002851120550016010800b0049000e001802100121e7c05180990032002c0068005002e1b8402c80150026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39646 : (runProg 6 (evenMask 217) (s39646,get4 s39646 0) p39646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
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
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h62 h72 h80 h87 h92 h98 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s39646 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,(R (R Z7431 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z695 u16 16),Z4452,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1498 93),Z5464,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2382,Z6350,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z130 65),Z3706,Z7572,(R u65 Z130 65)⟩,⟨Z990,Z4671,Z990,Z990⟩,⟨Z1736,(R (R Z5721 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2550 113),(R Z6538 u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3884,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1142,Z5068,Z1142,Z1142⟩,⟨Z1966,Z6024,Z1966,Z1966⟩,⟨(R u39 Z2801 39),(R (R Z6792 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z508,Z4236,Z508,Z508⟩,⟨Z1352,Z5302,Z1352,Z1352⟩,⟨Z2204,(R Z6196 u98 98),Z2204,Z2204⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3512,(R (R (R Z7449 u16 16) u80 80) u98 98),(R u65 Z24 65)⟩,⟨(R Z773 u80 80),(R (R Z4498 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1531 93),Z5591,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2424 109),Z6398,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u72 Z179 72),Z3758,Z7681,(R u72 Z179 72)⟩,⟨Z1006,(R (R Z4719 u56 56) u120 120),Z1006,Z1006⟩,⟨(R u44 Z1820 44),(R (R Z5785 u56 56) u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2602 113),Z6578,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z398 72),Z4086,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u87 Z1195 87),Z5121,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u39 Z1998 39),(R Z6058 u92 92),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u62 Z2965 62),Z6817,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z542,Z4276,Z542,Z542⟩,⟨Z1383,(R (R Z5348 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u44 Z2244 44),Z6240,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u62 Z3267 62),(R (R (R Z7192 u16 16) u80 80) u98 98),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3581,(R (R Z7474 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z908,Z4551,Z908,Z908⟩,⟨(R u93 Z1591 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2494 49),Z6440,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3800,(R Z7740 u98 98),(R u65 Z227 65)⟩,⟨(R Z1039 u92 92),Z4951,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u44 Z1836 44),Z5954,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6654,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z455,Z4124,Z455,Z455⟩,⟨(R u87 (R u72 Z1235 72) 87),Z5177,(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨(R u45 Z2084 45),Z6108,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3020 u60 60),Z6850,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z561,Z4324,Z561,Z561⟩,⟨Z1416,Z5376,Z1416,Z1416⟩,⟨(R u109 Z2313 109),Z6284,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3327,(R Z7344 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,Z7498,(R u1 Z92 1)⟩,⟨Z944,Z4600,Z944,Z944⟩,⟨(R Z1656 u80 80),Z5674,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2517 113),Z6484,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z282,Z3856,Z282,Z282⟩,⟨Z1099,Z5014,Z1099,Z1099⟩,⟨(R u109 Z1906 109),(R Z5986 u92 92),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z6766,Z2734,Z2734⟩⟩,⟨⟨Z489,(R (R Z4175 u56 56) u120 120),Z489,Z489⟩,⟨Z1307,Z5246,Z1307,Z1307⟩,⟨Z2161,Z6154,Z2161,Z2161⟩,⟨Z3051,(R (R Z6941 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4356 u56 56) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1477 29),Z5434,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),(R (R Z6318 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3382,(R (R Z7409 u16 16) u80 80),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3467,(R (R (R Z7435 u16 16) u80 80) u92 92),(R u1 Z9 1)⟩,⟨(R Z719 u80 80),(R (R Z4456 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1502 29),Z5474,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),(R Z6358 u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z162 u8 8),Z3725,(R Z7583 u92 92),(R Z162 u8 8)⟩,⟨Z994,(R (R Z4679 u56 56) u120 120),Z994,Z994⟩,⟨(R u39 Z1782 39),(R (R Z5734 u56 56) u120 120),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2557 113),(R Z6550 u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z4055,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨Z1146,Z5076,Z1146,Z1146⟩,⟨Z1974,Z6032,Z1974,Z1974⟩,⟨(R (R Z2834 u103 103) u120 120),Z6800,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z512,Z4251,Z512,Z512⟩,⟨(R Z1356 u92 92),Z5314,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2229,Z6204,Z2229,Z2229⟩,⟨(R Z3232 u61 61),(R (R Z7077 u16 16) u80 80),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3546,(R (R Z7453 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4511,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,Z5599,Z1553,Z1553⟩,⟨(R Z2459 u16 16),(R Z6408 u92 92),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z183,Z3764,(R Z7700 u92 92),Z183⟩,⟨Z1011,Z4909,Z1011,Z1011⟩,⟨Z1824,(R (R Z5803 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z6586,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4096,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u87 Z1199 87),Z5131,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2030,Z6066,Z2030,Z2030⟩,⟨Z2982,(R Z6831 u92 92),Z2982,Z2982⟩⟩,⟨⟨Z546,Z4291,Z546,Z546⟩,⟨Z1400,Z5354,Z1400,Z1400⟩,⟨(R u44 Z2251 44),Z6248,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u124 Z3296 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R (R Z7479 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z923,Z4564,Z923,Z923⟩,⟨(R u93 Z1595 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2505 49),(R Z6452 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z255,Z3816,(R Z7762 u98 98),Z255⟩,⟨(R u29 Z1050 29),Z4965,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1851,Z5962,Z1851,Z1851⟩,⟨(R u124 Z2668 124),Z6664,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z466,Z4132,Z466,Z466⟩,⟨Z1254,Z5193,Z1254,Z1254⟩,⟨(R u109 Z2116 109),Z6122,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3024 u60 60),Z6857,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z565,Z4331,Z565,Z565⟩,⟨Z1424,(R (R Z5386 u56 56) u120 120),Z1424,Z1424⟩,⟨(R u109 Z2317 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3337,(R Z7361 u98 98),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3644,(R Z7516 u92 92),(R u1 Z102 1)⟩,⟨(R Z959 u23 23),(R (R Z4608 u56 56) u120 120),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5689 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,(R Z6500 u92 92),Z2522,Z2522⟩⟩,⟨⟨(R u72 Z286 72),Z3868,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1108,Z5028,Z1108,Z1108⟩,⟨Z1930,Z5994,Z1930,Z1930⟩,⟨(R u62 Z2752 62),(R (R Z6779 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z496,Z4195,Z496,Z496⟩,⟨Z1321,Z5257,Z1321,Z1321⟩,⟨(R (R Z2186 u98 98) u108 108),Z6172,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u124 Z3089 124),(R Z6949 u98 98),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4424,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1486 93),Z5443,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3422,(R (R (R Z7413 u16 16) u80 80) u98 98),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3493,(R (R (R Z7440 u16 16) u80 80) u92 92),(R u1 Z15 1)⟩,⟨Z724,Z4475,Z724,Z724⟩,⟨(R u29 Z1506 29),Z5488,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6366,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R Z166 u8 8),Z3732,Z7602,(R Z166 u8 8)⟩,⟨Z998,Z4692,Z998,Z998⟩,⟨Z1800,(R (R Z5749 u56 56) u120 120),Z1800,Z1800⟩,⟨(R u49 Z2578 49),(R Z6558 u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z382 72),Z4073,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u87 Z1180 87),Z5083,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u39 Z1983 39),Z6040,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2921 113),Z6806,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z519,Z4262,Z519,Z519⟩,⟨Z1363,Z5320,Z1363,Z1363⟩,⟨Z2235,Z6218,Z2235,Z2235⟩,⟨Z3242,(R Z7107 u92 92),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3555,(R (R Z7458 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4519,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),(R (R Z5604 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6416,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z187,Z3771,(R Z7709 u92 92),Z187⟩,⟨Z1022,Z4915,Z1022,Z1022⟩,⟨Z1828,(R (R Z5839 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z6600,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4104,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1224 u8 8) u23 23) u56 56),Z5142,(R (R (R Z1224 u8 8) u23 23) u56 56),(R (R (R Z1224 u8 8) u23 23) u56 56)⟩,⟨Z2041,Z6080,Z2041,Z2041⟩,⟨(R Z2997 u126 126),(R Z6838 u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z551,(R (R Z4298 u56 56) u120 120),Z551,Z551⟩,⟨(R Z1407 u92 92),Z5363,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u44 Z2260 44),Z6260,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7295 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R (R Z7484 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z927,(R (R Z4575 u56 56) u120 120),Z927,Z927⟩,⟨Z1628,(R (R Z5649 u56 56) u120 120),Z1628,Z1628⟩,⟨(R u113 Z2509 113),Z6460,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3842,Z7773,(R Z268 u8 8)⟩,⟨(R u93 Z1076 93),Z4991,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R Z5970 u16 16) u80 80),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R Z2677 u120 120),Z6680,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z473,Z4144,Z473,Z473⟩,⟨Z1278,(R (R Z5204 u56 56) u120 120),Z1278,Z1278⟩,⟨(R u44 Z2138 44),(R Z6130 u98 98),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z3030 124),Z6882,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u44 Z574 44),Z4336,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1437 u60 60),Z5403,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2321 109),(R (R (R Z6305 u16 16) u80 80) u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3353,(R (R Z7399 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3671,(R Z7526 u98 98),(R u65 Z116 65)⟩,⟨(R u87 Z968 87),Z4651,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5698 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6512 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z290,Z3876,Z290,Z290⟩,⟨Z1119,(R (R Z5047 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1940,Z6008,Z1940,Z1940⟩,⟨Z2779,(R (R (R Z6783 u16 16) u80 80) u98 98),Z2779,Z2779⟩⟩,⟨⟨Z500,Z4215,Z500,Z500⟩,⟨Z1328,Z5272,Z1328,Z1328⟩,⟨(R u44 Z2191 44),Z6180,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R Z6982 u92 92) u98 98),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4431,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1490 93),Z5448,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3433,(R (R Z7421 u16 16) u80 80),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R (R (R Z7444 u16 16) u80 80) u98 98),(R u65 Z20 65)⟩,⟨(R Z748 u16 16),Z4488,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5499 u56 56) u120 120),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2411 109),Z6384,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u72 Z174 72),Z3738,(R Z7641 u92 92),(R u72 Z174 72)⟩,⟨Z1002,(R (R Z4696 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1815,Z5774,Z1815,Z1815⟩,⟨(R u49 Z2588 49),(R Z6566 u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z389 72),Z4078,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u87 Z1187 87),Z5096,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u39 Z1993 39),Z6050,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2946,Z6810,Z2946,Z2946⟩⟩,⟨⟨Z531,Z4266,Z531,Z531⟩,⟨Z1376,Z5342,Z1376,Z1376⟩,⟨(R Z2239 u108 108),Z6228,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3260,(R (R Z7173 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3570,(R (R Z7463 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z894,Z4536,Z894,Z894⟩,⟨(R u93 (R u87 Z1581 87) 93),Z5612,(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6430,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z201 1),Z3794,(R Z7726 u92 92),(R u1 Z201 1)⟩,⟨Z1031,Z4939,Z1031,Z1031⟩,⟨(R u44 Z1832 44),(R (R Z5853 u56 56) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6612,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4108 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1229 87),(R (R Z5161 u56 56) u120 120),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u72 Z2071 72),Z6088,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z3016,(R Z6843 u98 98),Z3016,Z3016⟩⟩,⟨⟨Z557,Z4311,Z557,Z557⟩,⟨(R Z1411 u92 92),(R (R Z5369 u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6272,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3320,(R (R Z7302 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3620,(R Z7490 u92 92),Z88⟩,⟨Z932,Z4594,Z932,Z932⟩,⟨(R Z1632 u16 16),(R (R Z5659 u56 56) u120 120),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2513 113),Z6474,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3852,Z7795,(R u72 Z275 72)⟩,⟨(R u93 Z1088 93),(R (R Z4998 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1871,Z5978,Z1871,Z1871⟩,⟨(R u113 Z2713 113),Z6708,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z481,Z4164,Z481,Z481⟩,⟨(R u93 Z1292 93),Z5236,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2150 44),Z6138,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3034 124),(R (R (R Z6936 u16 16) u80 80) u98 98),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u44 Z581 44),Z4352,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1471 29),Z5411,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2325 109),(R (R (R Z6310 u16 16) u80 80) u98 98),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3370,(R (R Z7405 u16 16) u80 80),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3682,Z7538,(R u65 Z126 65)⟩,⟨(R u87 Z980 87),(R (R Z4658 u56 56) u120 120),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1730,Z5711,Z1730,Z1730⟩,⟨(R u49 Z2530 49),(R Z6524 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z298,Z3880,Z298,Z298⟩,⟨Z1137,Z5061,Z1137,Z1137⟩,⟨Z1947,Z6016,Z1947,Z1947⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z6788 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z504,Z4227,Z504,Z504⟩,⟨Z1341,Z5284,Z1341,Z1341⟩,⟨(R u44 Z2197 44),Z6188,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7028,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4443,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),Z5457,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3455,(R (R Z7425 u16 16) u80 80),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,(R (R Z7432 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z696,(R (R Z4453 u56 56) u120 120),Z696,Z696⟩,⟨(R u93 Z1499 93),Z5466,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2383 45),Z6352,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z139,Z3707,(R (R Z7578 u92 92) u98 98),Z139⟩,⟨Z991,Z4672,Z991,Z991⟩,⟨Z1737,Z5724,Z1737,Z1737⟩,⟨(R u113 Z2552 113),(R Z6540 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3885,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1143,(R (R Z5069 u56 56) u120 120),Z1143,Z1143⟩,⟨(R Z1971 u98 98),Z6026,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u39 Z2804 39),Z6793,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z509,(R (R Z4238 u56 56) u120 120),Z509,Z509⟩,⟨Z1353,(R (R Z5303 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2205,Z6198,Z2205,Z2205⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R (R Z7072 u16 16) u80 80) u98 98),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3521,(R (R (R Z7450 u16 16) u80 80) u98 98),(R u65 Z25 65)⟩,⟨(R Z774 u80 80),(R (R Z4499 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1532 93),Z5593,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,Z6402,Z2435,Z2435⟩⟩,⟨⟨(R u72 Z180 72),Z3759,(R (R Z7692 u92 92) u98 98),(R u72 Z180 72)⟩,⟨Z1007,(R (R Z4720 u56 56) u120 120),Z1007,Z1007⟩,⟨Z1821,Z5796,Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z6580,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4087,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u87 Z1196 87),(R (R Z5123 u56 56) u120 120),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u39 Z1999 39),(R Z6060 u92 92),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2970 u60 60),(R Z6818 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z543,Z4280,Z543,Z543⟩,⟨Z1384,Z5351,Z1384,Z1384⟩,⟨(R u44 Z2246 44),Z6242,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u62 Z3268 62),(R (R Z7193 u16 16) u80 80),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3582,(R (R Z7475 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z920,Z4555,Z920,Z920⟩,⟨(R u93 Z1592 93),Z5632,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2496 49),Z6442,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3810,(R Z7742 u98 98),(R u65 Z233 65)⟩,⟨(R Z1040 u92 92),Z4954,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1837,Z5956,Z1837,Z1837⟩,⟨(R u124 Z2662 124),Z6656,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z459,Z4126,Z459,Z459⟩,⟨(R u72 Z1239 72),(R (R Z5179 u56 56) u120 120),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2107,(R (R Z6110 u16 16) u80 80),Z2107,Z2107⟩,⟨(R Z3021 u60 60),Z6851,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z562,Z4326,Z562,Z562⟩,⟨Z1418,(R (R Z5378 u56 56) u120 120),Z1418,Z1418⟩,⟨(R u109 Z2314 109),Z6288,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3328,(R Z7348 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3639,Z7500,(R u1 Z99 1)⟩,⟨Z945,(R (R Z4605 u56 56) u120 120),Z945,Z945⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R Z5676 u56 56) u120 120),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2518 113),(R (R Z6494 u92 92) u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z283,Z3857,Z283,Z283⟩,⟨Z1102,(R (R Z5017 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u109 Z1917 109),(R Z5988 u92 92),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u62 Z2742 62),Z6770,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z491,(R (R Z4176 u56 56) u120 120),Z491,Z491⟩,⟨Z1310,Z5249,Z1310,Z1310⟩,⟨(R (R Z2183 u98 98) u108 108),Z6156,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u124 Z3079 124),(R (R Z6942 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4366,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5436,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2331 45),(R (R Z6320 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3385,(R (R Z7410 u16 16) u80 80),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3488,(R (R (R Z7436 u16 16) u80 80) u92 92),(R u1 Z11 1)⟩,⟨(R Z720 u80 80),Z4467,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1503 29),Z5475,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6360 u92 92),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R Z163 u8 8),Z3726,(R Z7585 u92 92),(R Z163 u8 8)⟩,⟨Z995,(R (R Z4680 u56 56) u120 120),Z995,Z995⟩,⟨(R u39 Z1783 39),Z5737,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2575,(R Z6552 u98 98),Z2575,Z2575⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z4058,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨Z1147,Z5077,Z1147,Z1147⟩,⟨(R Z1975 u98 98),Z6034,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2893,Z6801,Z2893,Z2893⟩⟩,⟨⟨Z513,Z4254,Z513,Z513⟩,⟨(R Z1357 u92 92),Z5316,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2230,Z6210,Z2230,Z2230⟩,⟨(R Z3234 u61 61),(R (R Z7078 u16 16) u80 80),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,(R (R Z7455 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4512,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1554 29),Z5601,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2469,(R Z6410 u98 98),Z2469,Z2469⟩⟩,⟨⟨(R u72 Z184 72),Z3765,(R Z7702 u92 92),(R u72 Z184 72)⟩,⟨Z1018,Z4910,Z1018,Z1018⟩,⟨Z1825,Z5806,Z1825,Z1825⟩,⟨(R u113 Z2613 113),Z6588,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4099,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u87 Z1200 87),(R (R Z5134 u56 56) u120 120),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u39 Z2031 39),Z6068,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z2986 124),(R Z6833 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z547,Z4292,Z547,Z547⟩,⟨Z1401,Z5357,Z1401,Z1401⟩,⟨(R u44 Z2253 44),(R Z6252 u92 92),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 Z3297 124),(R (R Z7200 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R (R Z7480 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z924,Z4567,Z924,Z924⟩,⟨Z1606,Z5642,Z1606,Z1606⟩,⟨(R u113 Z2506 113),(R Z6454 u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z256,Z3817,(R Z7767 u98 98),Z256⟩,⟨(R u29 Z1051 29),Z4980,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1854,Z5964,Z1854,Z1854⟩,⟨(R u124 Z2669 124),Z6668,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z470,Z4138,Z470,Z470⟩,⟨(R u29 Z1255 29),Z5197,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z6124,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3026 124),Z6862,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z568,Z4332,Z568,Z568⟩,⟨Z1425,Z5397,Z1425,Z1425⟩,⟨(R u109 Z2318 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3339,Z7369,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3647,(R Z7517 u92 92),(R u1 Z103 1)⟩,⟨Z960,Z4618,Z960,Z960⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5692,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6502 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3873,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1111,Z5036,Z1111,Z1111⟩,⟨Z1931,Z5996,Z1931,Z1931⟩,⟨(R u62 Z2754 62),(R (R Z6780 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z497,Z4203,Z497,Z497⟩,⟨Z1322,Z5262,Z1322,Z1322⟩,⟨(R Z2187 u98 98),(R (R Z6174 u16 16) u80 80),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u124 (R Z3100 u92 92) 124),Z6954,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z618,Z4426,Z618,Z618⟩,⟨(R u93 Z1487 93),Z5444,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6332 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3424,(R (R Z7415 u16 16) u80 80),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3495,(R (R (R Z7441 u16 16) u80 80) u92 92),(R u1 Z16 1)⟩,⟨(R Z745 u16 16),Z4476,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5490 u56 56) u120 120),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6368,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R Z167 u8 8),Z3733,Z7618,(R Z167 u8 8)⟩,⟨Z999,(R (R Z4693 u56 56) u120 120),Z999,Z999⟩,⟨(R Z1812 u103 103),Z5754,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2579 49),(R Z6560 u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z383 72),Z4074,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u87 Z1181 87),(R (R Z5084 u56 56) u120 120),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u39 Z1984 39),(R (R Z6042 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2928 113),(R Z6807 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z522,Z4263,Z522,Z522⟩,⟨Z1368,Z5322,Z1368,Z1368⟩,⟨(R Z2236 u108 108),Z6220,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3254,(R Z7127 u92 92),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,(R (R Z7459 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4527,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),Z5607,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6418,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z191,Z3773,(R Z7711 u92 92),Z191⟩,⟨Z1025,(R (R Z4917 u56 56) u120 120),Z1025,Z1025⟩,⟨(R u44 Z1829 44),Z5842,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2617 113),Z6606,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4105 u56 56) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R (R Z1225 u8 8) u23 23) u56 56),(R (R Z5144 u56 56) u120 120),(R (R (R Z1225 u8 8) u23 23) u56 56),(R (R (R Z1225 u8 8) u23 23) u56 56)⟩,⟨(R (R Z2056 u8 8) u56 56),Z6082,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2999,(R Z6839 u98 98),Z2999,Z2999⟩⟩,⟨⟨Z554,(R (R Z4299 u56 56) u120 120),Z554,Z554⟩,⟨(R Z1408 u92 92),Z5364,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R u44 Z2263 44) u60 60),Z6262,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3317,(R (R (R Z7296 u16 16) u80 80) u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,(R (R Z7485 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z929,(R (R Z4576 u56 56) u120 120),Z929,Z929⟩,⟨(R Z1629 u16 16),Z5656,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2510 113),Z6462,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3843,Z7775,(R Z269 u8 8)⟩,⟨(R u93 Z1077 93),Z4993,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z5972 u16 16) u80 80),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2681,Z6692,Z2681,Z2681⟩⟩,⟨⟨Z475,Z4152,Z475,Z475⟩,⟨(R u93 Z1281 93),Z5213,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2139 44),(R Z6132 u98 98),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 Z3031 124),(R (R Z6932 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u44 Z575 44),Z4342,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R Z1438 u60 60),(R (R Z5404 u56 56) u120 120),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u109 Z2322 109),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3355,(R (R (R Z7400 u16 16) u80 80) u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R Z7528 u98 98),(R u65 Z117 65)⟩,⟨(R u87 Z969 87),Z4652,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5704 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),(R Z6516 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z291,Z3877,Z291,Z291⟩,⟨Z1128,(R (R Z5053 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1943,Z6010,Z1943,Z1943⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z6784 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z501,Z4216,Z501,Z501⟩,⟨Z1329,(R (R Z5273 u56 56) u120 120),Z1329,Z1329⟩,⟨(R u44 Z2192 44),Z6182,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z6987 u92 92),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4432,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6340 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3451,(R (R Z7422 u16 16) u80 80),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R (R (R Z7445 u16 16) u80 80) u98 98),(R u65 Z21 65)⟩,⟨Z750,Z4490,Z750,Z750⟩,⟨(R u93 Z1527 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2412 109),Z6386,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z175,Z3739,(R Z7642 u92 92),Z175⟩,⟨Z1003,Z4706,Z1003,Z1003⟩,⟨(R Z1817 u103 103),(R (R Z5775 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),(R Z6568 u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z391 72),Z4079,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u87 Z1191 87),(R (R Z5098 u56 56) u120 120),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u39 Z1994 39),Z6052,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u62 Z2952 62),Z6812,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z536,Z4268,Z536,Z536⟩,⟨Z1380,Z5345,Z1380,Z1380⟩,⟨(R Z2240 u108 108),(R (R Z6234 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3261,(R (R Z7188 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R (R Z7464 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z897,(R (R Z4538 u56 56) u120 120),Z897,Z897⟩,⟨(R u93 Z1582 93),(R (R Z5613 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),Z6432,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3795,(R Z7731 u92 92),(R u1 Z206 1)⟩,⟨Z1034,Z4941,Z1034,Z1034⟩,⟨(R u44 Z1833 44),Z5856,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2651 u56 56),Z6614,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4118,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u87 (R u72 Z1230 72) 87),Z5164,(R u87 (R u72 Z1230 72) 87),(R u87 (R u72 Z1230 72) 87)⟩,⟨(R u72 Z2074 72),Z6092,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3017,(R Z6845 u98 98),Z3017,Z3017⟩⟩,⟨⟨Z558,Z4312,Z558,Z558⟩,⟨Z1412,Z5372,Z1412,Z1412⟩,⟨(R u45 Z2297 45),Z6276,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3323,(R (R Z7305 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R Z7491 u98 98),(R u1 Z89 1)⟩,⟨Z933,Z4595,Z933,Z933⟩,⟨(R (R Z1653 u80 80) u92 92),Z5666,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2514 113),Z6476,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3853,Z7816,(R u72 Z276 72)⟩,⟨Z1095,Z5001,Z1095,Z1095⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5980,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2714 113),Z6726,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z483,Z4168,Z483,Z483⟩,⟨(R u93 Z1293 93),Z5238,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2151 44),Z6146,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3035 124),(R (R Z6937 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4353 u56 56) u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1473 29),(R (R Z5414 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),(R (R (R Z6312 u16 16) u80 80) u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3373,(R (R Z7406 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,Z7552,(R u65 Z127 65)⟩,⟨(R u87 Z981 87),(R (R Z4659 u56 56) u120 120),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1733,(R (R Z5713 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u49 Z2531 49),(R Z6528 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨Z1138,Z5062,Z1138,Z1138⟩,⟨Z1948,Z6018,Z1948,Z1948⟩,⟨(R Z2785 u126 126),(R (R Z6789 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z505,Z4230,Z505,Z505⟩,⟨Z1342,(R (R Z5294 u56 56) u120 120),Z1342,Z1342⟩,⟨(R u44 Z2198 44),(R Z6190 u92 92),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u62 Z3169 62),(R (R Z7053 u16 16) u80 80),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z671,Z4445,Z671,Z671⟩,⟨(R u93 Z1495 93),Z5458,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2360 109),(R (R Z6345 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3456,(R (R Z7426 u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3464,(R (R Z7433 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z714,(R (R Z4454 u56 56) u120 120),Z714,Z714⟩,⟨Z1500,Z5467,Z1500,Z1500⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6354,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z141,Z3710,(R Z7580 u92 92),Z141⟩,⟨Z992,Z4676,Z992,Z992⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨(R u113 Z2553 113),(R Z6546 u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z3886,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨Z1144,Z5073,Z1144,Z1144⟩,⟨(R Z1972 u98 98),Z6028,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u87 Z2828 87),(R Z6795 u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z510,(R (R Z4239 u56 56) u120 120),Z510,Z510⟩,⟨(R Z1354 u92 92),Z5306,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2209,Z6200,Z2209,Z2209⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7073 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3528,(R (R (R Z7451 u16 16) u80 80) u98 98),(R u65 Z26 65)⟩,⟨Z776,(R (R Z4500 u56 56) u120 120),Z776,Z776⟩,⟨(R u93 Z1534 93),(R (R Z5594 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u44 Z2441 44),Z6404,(R u44 Z2441 44),(R u44 Z2441 44)⟩⟩,⟨⟨Z181,Z3762,(R (R Z7694 u92 92) u98 98),Z181⟩,⟨Z1008,Z4905,Z1008,Z1008⟩,⟨Z1822,(R (R Z5798 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z6582,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4094,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u87 Z1197 87),Z5126,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u39 Z2001 39),(R Z6062 u98 98),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 Z2975 124),Z6823,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z544,Z4286,Z544,Z544⟩,⟨Z1385,Z5352,Z1385,Z1385⟩,⟨(R u44 Z2247 44),Z6244,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3274,(R (R Z7194 u16 16) u80 80),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3585,(R (R Z7477 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z921,Z4556,Z921,Z921⟩,⟨(R u93 (R u87 Z1593 87) 93),(R (R Z5634 u56 56) u120 120),(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,⟨(R u49 Z2497 49),Z6444,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z244,Z3811,(R Z7747 u98 98),Z244⟩,⟨(R Z1041 u92 92),Z4960,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u44 Z1838 44),Z5958,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u124 Z2663 124),Z6658,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z460,Z4128,Z460,Z460⟩,⟨(R u72 Z1241 72),(R (R Z5183 u56 56) u120 120),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 Z2110 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3022 u60 60),Z6853,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z563,Z4327,Z563,Z563⟩,⟨Z1419,Z5381,Z1419,Z1419⟩,⟨(R u109 Z2315 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3333,(R Z7350 u92 92),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,(R Z7501 u92 92),(R u1 Z100 1)⟩,⟨(R Z957 u23 23),(R (R Z4606 u56 56) u120 120),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R (R Z1658 u80 80) u92 92),Z5679,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2519 113),(R (R Z6496 u92 92) u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3861,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1105,Z5023,Z1105,Z1105⟩,⟨(R Z1920 u103 103),(R Z5990 u98 98),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u62 Z2743 62),Z6774,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z492,Z4188,Z492,Z492⟩,⟨Z1316,Z5253,Z1316,Z1316⟩,⟨(R (R Z2184 u98 98) u108 108),Z6160,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u124 Z3080 124),(R (R Z6944 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4367,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u93 Z1484 93),Z5437,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6326 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3413,(R (R Z7411 u16 16) u80 80),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,(R (R (R Z7438 u16 16) u80 80) u92 92),(R u1 Z12 1)⟩,⟨(R Z721 u80 80),Z4468,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5477 u56 56) u120 120),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2394 45),(R Z6362 u98 98),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z164 u8 8),Z3729,(R Z7587 u92 92),(R Z164 u8 8)⟩,⟨Z996,Z4690,Z996,Z996⟩,⟨Z1789,(R (R Z5739 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u49 Z2576 49),(R Z6554 u98 98),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z343 87),Z4062,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1175 87),Z5081,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1976 u98 98),Z6036,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u49 Z2895 49),Z6803,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z517,Z4256,Z517,Z517⟩,⟨(R Z1359 u92 92),Z5317,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2232,Z6212,Z2232,Z2232⟩,⟨(R Z3235 u61 61),(R (R Z7080 u16 16) u80 80),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R (R Z7456 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4515,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1556 29),Z5602,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2475,(R Z6412 u98 98),Z2475,Z2475⟩⟩,⟨⟨(R u72 Z185 72),Z3767,(R Z7704 u92 92),(R u72 Z185 72)⟩,⟨Z1019,Z4912,Z1019,Z1019⟩,⟨(R u44 Z1826 44),(R (R Z5807 u56 56) u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2614 113),Z6592,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4100,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1201,Z5139,Z1201,Z1201⟩,⟨(R u39 Z2032 39),Z6070,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z2987 124),(R Z6834 u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z548,Z4296,Z548,Z548⟩,⟨Z1403,Z5358,Z1403,Z1403⟩,⟨(R u44 Z2255 44),(R Z6256 u98 98),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3300,(R (R Z7201 u16 16) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R (R Z7481 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z925,Z4568,Z925,Z925⟩,⟨Z1624,(R (R Z5643 u56 56) u120 120),Z1624,Z1624⟩,⟨(R u113 Z2507 113),(R Z6456 u98 98),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z265,Z3823,Z7770,Z265⟩,⟨(R Z1065 u23 23),Z4984,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1863,Z5966,Z1863,Z1863⟩,⟨Z2670,Z6674,Z2670,Z2670⟩⟩,⟨⟨Z471,Z4140,Z471,Z471⟩,⟨(R u29 Z1261 29),Z5199,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2122 109),(R Z6126 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3028 124),Z6869,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u44 Z569 44),Z4333,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1427,Z5398,Z1427,Z1427⟩,⟨(R u109 Z2319 109),(R (R Z6302 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3351,Z7376,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R Z7519 u92 92),(R u1 Z104 1)⟩,⟨(R Z962 u23 23),Z4619,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5694 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6504 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3874,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1114,(R (R Z5038 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1936,Z5998,Z1936,Z1936⟩,⟨(R Z2757 u56 56),(R (R Z6781 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z498,Z4208,Z498,Z498⟩,⟨Z1323,(R (R Z5264 u56 56) u120 120),Z1323,Z1323⟩,⟨(R (R Z2188 u98 98) u108 108),(R (R Z6176 u16 16) u80 80),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z6961 u98 98),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4427,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),Z5445,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2336 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3427,(R (R Z7417 u16 16) u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R (R (R Z7442 u16 16) u80 80) u92 92),(R u1 Z18 1)⟩,⟨(R Z746 u16 16),Z4479,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1508 29),Z5493,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2398 45),Z6378,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u72 Z172 72),Z3735,(R Z7634 u92 92),(R u72 Z172 72)⟩,⟨Z1000,(R (R Z4694 u56 56) u120 120),Z1000,Z1000⟩,⟨(R Z1813 u103 103),(R (R Z5757 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2586 49),(R Z6562 u98 98),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z385 72),Z4075,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u87 Z1183 87),Z5087,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u39 Z1987 39),Z6046,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2933 113),(R Z6808 u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z524,Z4264,Z524,Z524⟩,⟨Z1369,(R (R Z5323 u56 56) u120 120),Z1369,Z1369⟩,⟨(R Z2237 u108 108),Z6222,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3258,(R Z7136 u98 98),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z35,Z3564,(R (R Z7460 u16 16) u80 80),Z35⟩,⟨(R u113 (R u65 Z876 65) 113),Z4531,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1569 29),Z5610,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2485 u80 80),Z6426,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z194,Z3774,(R Z7718 u92 92),Z194⟩,⟨Z1027,Z4930,Z1027,Z1027⟩,⟨Z1830,(R (R Z5843 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2628,Z6608,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4106 u56 56) u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R (R Z1226 u8 8) u23 23) u56 56),Z5147,(R (R (R Z1226 u8 8) u23 23) u56 56),(R (R (R Z1226 u8 8) u23 23) u56 56)⟩,⟨Z2067,Z6084,Z2067,Z2067⟩,⟨Z3012,(R Z6840 u98 98),Z3012,Z3012⟩⟩,⟨⟨Z555,(R (R Z4300 u56 56) u120 120),Z555,Z555⟩,⟨(R Z1409 u92 92),Z5367,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6264,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3318,(R (R Z7298 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R (R Z7486 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z930,Z4587,Z930,Z930⟩,⟨(R Z1630 u16 16),Z5657,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2511 113),Z6470,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3847,Z7782,(R Z270 u8 8)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z4995,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R Z1869 u108 108),Z5974,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2682 49),Z6694,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z476,Z4155,Z476,Z476⟩,⟨(R u93 Z1286 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2140 44),Z6134,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u124 Z3032 124),(R (R Z6934 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z579,Z4347,Z579,Z579⟩,⟨(R Z1439 u60 60),Z5407,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2323 109),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3357,(R (R Z7402 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3677,(R Z7530 u98 98),(R u65 Z118 65)⟩,⟨Z970,Z4656,Z970,Z970⟩,⟨Z1723,Z5708,Z1723,Z1723⟩,⟨(R u49 Z2528 49),(R Z6518 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z292,Z3878,Z292,Z292⟩,⟨Z1133,Z5057,Z1133,Z1133⟩,⟨Z1945,Z6012,Z1945,Z1945⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z6785 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z502,Z4219,Z502,Z502⟩,⟨Z1330,Z5278,Z1330,Z1330⟩,⟨(R u44 Z2193 44),Z6184,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6989 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4434,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),Z5454,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3452,(R (R (R Z7423 u16 16) u80 80) u92 92),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R (R (R Z7447 u16 16) u80 80) u98 98),(R u65 Z22 65)⟩,⟨(R Z771 u80 80),Z4491,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1528 93),Z5587,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2420 109),Z6390,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z176,Z3741,Z7657,Z176⟩,⟨Z1004,Z4708,Z1004,Z1004⟩,⟨Z1818,(R (R Z5779 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2590 49),Z6570,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z392 72),Z4082,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u87 Z1193 87),Z5116,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u39 Z1995 39),Z6054,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u62 Z2953 62),Z6813,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z539,Z4270,Z539,Z539⟩,⟨Z1381,Z5346,Z1381,Z1381⟩,⟨Z2241,(R (R Z6236 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3263,(R (R Z7190 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R (R Z7466 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z906,(R (R Z4539 u56 56) u120 120),Z906,Z906⟩,⟨(R u93 Z1583 93),Z5618,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2492 49),Z6434,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z218,Z3797,(R Z7733 u98 98),Z218⟩,⟨(R Z1036 u92 92),Z4947,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1834,(R (R Z5859 u56 56) u120 120),Z1834,Z1834⟩,⟨(R Z2652 u60 60),Z6620,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4119,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1232 87),Z5172,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6096,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3018,(R Z6847 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z559,Z4318,Z559,Z559⟩,⟨Z1414,Z5373,Z1414,Z1414⟩,⟨(R u45 Z2299 45),Z6278,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3324,Z7323,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3633,Z7495,(R u1 Z90 1)⟩,⟨Z934,Z4596,Z934,Z934⟩,⟨(R Z1654 u92 92),(R (R Z5668 u56 56) u120 120),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2515 113),Z6478,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3854,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1096,Z5005,Z1096,Z1096⟩,⟨(R u45 Z1880 45),Z5982,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2719 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z486,Z4172,Z486,Z486⟩,⟨(R u93 Z1299 93),Z5242,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2152 44),Z6148,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3038,(R (R Z6938 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4354 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1474 29),Z5432,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2328 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3375,(R (R Z7407 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3691,Z7560,(R u65 Z128 65)⟩,⟨Z986,(R (R Z4660 u56 56) u120 120),Z986,Z986⟩,⟨Z1734,Z5718,Z1734,Z1734⟩,⟨(R u49 Z2532 49),(R Z6534 u98 98),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u39 Z315 39),Z3882,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1139,Z5063,Z1139,Z1139⟩,⟨Z1949,Z6020,Z1949,Z1949⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z6790 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z506,Z4231,Z506,Z506⟩,⟨Z1343,Z5298,Z1343,Z1343⟩,⟨(R u44 Z2199 44),(R Z6192 u92 92),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u62 Z3175 62),Z7067,(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R Z692 u16 16),Z4447,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),(R (R Z6346 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3458,(R (R Z7428 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R (R (R (R Z7434 u16 16) u80 80) u92 92) u98 98),(R u1 Z8 1)⟩,⟨(R Z718 u80 80),(R (R Z4455 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2385 45),Z6356,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z161,Z3719,(R Z7582 u92 92),Z161⟩,⟨Z993,(R (R Z4678 u56 56) u120 120),Z993,Z993⟩,⟨(R u39 Z1770 39),Z5733,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2555 113),(R Z6548 u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z331 72),Z4050,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1145,Z5075,Z1145,Z1145⟩,⟨(R Z1973 u98 98),Z6030,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u87 Z2831 87),(R Z6796 u98 98),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z511,Z4250,Z511,Z511⟩,⟨(R Z1355 u92 92),(R (R Z5309 u56 56) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2215,Z6202,Z2215,Z2215⟩,⟨Z3211,(R (R Z7074 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3531,(R (R (R Z7452 u16 16) u80 80) u98 98),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4510,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1552 u126 126),Z5597,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u44 Z2452 44),(R Z6406 u92 92),(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨Z182,Z3763,(R (R Z7696 u92 92) u98 98),Z182⟩,⟨Z1009,Z4908,Z1009,Z1009⟩,⟨(R u44 Z1823 44),Z5801,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2605 113),Z6584,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z402 72),Z4095,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u87 Z1198 87),Z5127,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u39 Z2003 39),(R Z6064 u98 98),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u124 Z2976 124),(R (R Z6829 u92 92) u98 98),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z545,Z4288,Z545,Z545⟩,⟨Z1386,Z5353,Z1386,Z1386⟩,⟨(R u44 Z2249 44),Z6246,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u62 Z3280 62),(R (R Z7197 u16 16) u80 80),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R (R Z7478 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z922,Z4562,Z922,Z922⟩,⟨(R u93 (R u87 Z1594 87) 93),Z5637,(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,⟨(R u49 Z2502 49),(R Z6450 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z247,Z3813,(R Z7754 u98 98),Z247⟩,⟨Z1042,(R (R Z4962 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1850,Z5960,Z1850,Z1850⟩,⟨Z2664,Z6660,Z2664,Z2664⟩⟩,⟨⟨Z465,Z4130,Z465,Z465⟩,⟨(R u72 Z1244 72),(R (R Z5189 u56 56) u120 120),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u109 Z2115 109),Z6114,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3023 u60 60),Z6855,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z564,Z4330,Z564,Z564⟩,⟨Z1421,Z5383,Z1421,Z1421⟩,⟨(R u109 Z2316 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3335,(R Z7351 u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,(R (R Z7512 u92 92) u98 98),(R u1 Z101 1)⟩,⟨(R Z958 u23 23),(R (R Z4607 u56 56) u120 120),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5687,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6498 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3866,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1107,(R (R Z5025 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1924,(R Z5992 u98 98),Z1924,Z1924⟩,⟨(R u62 Z2751 62),Z6778,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z495,Z4194,Z495,Z495⟩,⟨Z1317,(R (R Z5254 u56 56) u120 120),Z1317,Z1317⟩,⟨(R Z2185 u108 108),Z6162,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3083 124),(R (R Z6945 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4422,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1485 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3417,(R (R (R Z7412 u16 16) u80 80) u92 92),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3491,(R (R (R Z7439 u16 16) u80 80) u92 92),(R u1 Z13 1)⟩,⟨Z722,Z4470,Z722,Z722⟩,⟨(R u29 Z1505 29),Z5480,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),(R Z6364 u98 98),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z165,Z3730,(R Z7596 u98 98),Z165⟩,⟨Z997,Z4691,Z997,Z997⟩,⟨Z1799,(R (R Z5743 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u49 Z2577 49),(R Z6556 u98 98),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z380 72),Z4070,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u87 Z1179 87),Z5082,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u39 Z1980 39),Z6038,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u49 Z2907 49),Z6805,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z518,Z4261,Z518,Z518⟩,⟨Z1360,Z5318,Z1360,Z1360⟩,⟨Z2233,Z6216,Z2233,Z2233⟩,⟨(R Z3237 u61 61),(R (R Z7081 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3551,(R (R Z7457 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4516,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),Z5603,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2482 u108 108),Z6414,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u72 Z186 72),Z3769,(R Z7707 u92 92),(R u72 Z186 72)⟩,⟨Z1021,Z4914,Z1021,Z1021⟩,⟨(R u44 Z1827 44),(R (R Z5813 u56 56) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2615 113),Z6596,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z406,Z4102,Z406,Z406⟩,⟨Z1212,Z5141,Z1212,Z1212⟩,⟨(R u39 Z2035 39),Z6078,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2988 124),(R Z6836 u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z550,(R (R Z4297 u56 56) u120 120),Z550,Z550⟩,⟨Z1406,(R (R Z5359 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u44 Z2257 44),Z6258,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u124 Z3309 124),(R (R Z7294 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R (R Z7482 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z926,Z4572,Z926,Z926⟩,⟨(R Z1627 u16 16),Z5646,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2508 113),Z6458,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z267,Z3830,Z7771,Z267⟩,⟨(R u93 (R u87 Z1070 87) 93),(R (R Z4987 u56 56) u120 120),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R (R Z1865 u98 98) u108 108),Z5968,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u124 Z2674 124),Z6676,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z472,Z4142,Z472,Z472⟩,⟨(R u29 Z1267 29),Z5203,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2136,(R Z6128 u92 92),Z2136,Z2136⟩,⟨(R u124 Z3029 124),Z6875,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z573,Z4334,Z573,Z573⟩,⟨Z1430,(R (R Z5399 u56 56) u120 120),Z1430,Z1430⟩,⟨(R u109 Z2320 109),(R (R Z6304 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3352,(R (R Z7398 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,(R Z7521 u92 92),(R u65 Z115 65)⟩,⟨(R u87 Z967 87),Z4620,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5697,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6510 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3875,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1117,(R (R Z5043 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1937,Z6006,Z1937,Z1937⟩,⟨Z2770,(R (R (R Z6782 u16 16) u80 80) u92 92),Z2770,Z2770⟩⟩,⟨⟨Z499,Z4211,Z499,Z499⟩,⟨Z1327,Z5270,Z1327,Z1327⟩,⟨Z2189,Z6178,Z2189,Z2189⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z6966,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4430,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),Z5447,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6336 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3430,(R (R Z7418 u16 16) u80 80),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R (R (R Z7443 u16 16) u80 80) u92 92),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),Z4486,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5495 u56 56) u120 120),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2409 109),Z6382,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u72 Z173 72),Z3737,(R Z7637 u92 92),(R u72 Z173 72)⟩,⟨Z1001,(R (R Z4695 u56 56) u120 120),Z1001,Z1001⟩,⟨(R Z1814 u103 103),(R (R Z5770 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2587 49),(R Z6564 u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z386 72),Z4077,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u87 Z1184 87),Z5093,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u39 Z1990 39),Z6048,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2942,Z6809,Z2942,Z2942⟩⟩,⟨⟨Z525,Z4265,Z525,Z525⟩,⟨Z1370,Z5340,Z1370,Z1370⟩,⟨(R Z2238 u108 108),Z6224,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3259,Z7144,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,(R (R Z7462 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z883,Z4534,Z883,Z883⟩,⟨(R u93 Z1580 93),Z5611,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6428,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3793,(R Z7724 u92 92),(R u1 Z195 1)⟩,⟨Z1028,(R (R Z4933 u56 56) u120 120),Z1028,Z1028⟩,⟨Z1831,(R (R Z5849 u56 56) u120 120),Z1831,Z1831⟩,⟨(R (R Z2649 u56 56) u60 60),Z6610,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4107 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 Z1228 87),(R (R Z5153 u56 56) u120 120),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u72 Z2069 72),Z6086,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3015,(R Z6842 u98 98),Z3015,Z3015⟩⟩,⟨⟨Z556,Z4310,Z556,Z556⟩,⟨(R Z1410 u92 92),Z5368,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6270,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3319,(R (R Z7299 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3619,(R (R Z7488 u16 16) u80 80),(R Z87 u98 98)⟩,⟨Z931,Z4588,Z931,Z931⟩,⟨(R Z1631 u16 16),Z5658,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2512 113),Z6472,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3850,Z7790,(R Z273 u8 8)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z4996,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R (R Z1870 u98 98) u108 108),Z5976,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u113 Z2708 113),Z6704,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z478,Z4162,Z478,Z478⟩,⟨(R u93 Z1287 93),Z5235,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2145,Z6136,Z2145,Z2145⟩,⟨(R u124 Z3033 124),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u44 Z580 44),Z4350,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1468 29),(R (R Z5408 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),(R (R (R Z6309 u16 16) u80 80) u98 98),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3359,(R (R Z7403 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3680,Z7536,(R u65 Z125 65)⟩,⟨(R u87 Z979 87),(R (R Z4657 u56 56) u120 120),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1729,Z5710,Z1729,Z1729⟩,⟨(R u49 Z2529 49),(R Z6520 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z293,Z3879,Z293,Z293⟩,⟨Z1134,Z5060,Z1134,Z1134⟩,⟨Z1946,Z6014,Z1946,Z1946⟩,⟨(R Z2783 u120 120),(R (R Z6787 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z503,Z4226,Z503,Z503⟩,⟨Z1333,(R (R Z5281 u56 56) u120 120),Z1333,Z1333⟩,⟨(R u44 Z2196 44),Z6186,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6991 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4442,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),Z5455,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3454,(R (R (R Z7424 u16 16) u80 80) u98 98),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R (R (R Z7448 u16 16) u80 80) u98 98),(R u65 Z23 65)⟩,⟨(R Z772 u80 80),Z4496,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1529 93),Z5589,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2421 109),Z6392,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3756,Z7659,(R u72 Z178 72)⟩,⟨Z1005,(R (R Z4718 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1819,Z5782,Z1819,Z1819⟩,⟨(R u49 Z2591 49),Z6572,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z395 72),Z4083,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u87 Z1194 87),Z5120,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u39 Z1996 39),Z6056,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u62 Z2964 62),Z6815,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z541,Z4274,Z541,Z541⟩,⟨Z1382,Z5347,Z1382,Z1382⟩,⟨(R u44 Z2243 44),Z6238,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3264,(R (R (R Z7191 u16 16) u80 80) u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,(R (R Z7467 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z907,(R (R Z4540 u56 56) u120 120),Z907,Z907⟩,⟨(R u93 (R u87 Z1590 87) 93),Z5619,(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨(R u49 Z2493 49),Z6438,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,(R Z7736 u98 98),(R u65 Z221 65)⟩,⟨(R Z1037 u92 92),(R (R Z4948 u56 56) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u44 Z1835 44),(R (R Z5865 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2653 u56 56) u60 60),Z6624,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4120,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u87 (R u72 Z1233 72) 87),(R (R Z5174 u56 56) u120 120),(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨Z2083,Z6102,Z2083,Z2083⟩,⟨Z3019,Z6848,Z3019,Z3019⟩⟩,⟨⟨Z560,Z4322,Z560,Z560⟩,⟨Z1415,Z5375,Z1415,Z1415⟩,⟨(R (R u45 Z2312 45) u61 61),Z6280,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3325,(R Z7332 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,Z7496,(R u1 Z91 1)⟩,⟨Z936,Z4599,Z936,Z936⟩,⟨(R (R Z1655 u80 80) u92 92),Z5673,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2516 113),Z6480,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z281,Z3855,Z281,Z281⟩,⟨Z1098,(R (R Z5008 u56 56) u120 120),Z1098,Z1098⟩,⟨(R u109 Z1905 109),Z5984,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,(R (R Z6764 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z488,(R (R Z4174 u56 56) u120 120),Z488,Z488⟩,⟨Z1304,(R (R Z5243 u56 56) u120 120),Z1304,Z1304⟩,⟨Z2156,Z6152,Z2156,Z2156⟩,⟨Z3044,(R (R Z6940 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z593,(R (R Z4355 u56 56) u120 120),Z593,Z593⟩,⟨(R u29 Z1475 29),Z5433,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2329,(R (R Z6316 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3378,(R (R Z7408 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3704,(R Z7567 u92 92),(R u65 Z129 65)⟩,⟨Z989,Z4670,Z989,Z989⟩,⟨Z1735,Z5719,Z1735,Z1735⟩,⟨(R u113 Z2549 113),(R Z6536 u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u39 Z318 39),Z3883,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1140,Z5066,Z1140,Z1140⟩,⟨Z1950,Z6022,Z1950,Z1950⟩,⟨Z2787,(R (R Z6791 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z507,Z4233,Z507,Z507⟩,⟨Z1350,(R (R Z5299 u56 56) u120 120),Z1350,Z1350⟩,⟨Z2203,(R Z6194 u98 98),Z2203,Z2203⟩,⟨(R u62 (R Z3180 u61 61) 62),(R (R Z7068 u16 16) u80 80),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨(R Z694 u16 16),Z4450,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1497 93),Z5463,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2364 109),(R (R Z6348 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3460,(R (R Z7429 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39646 ok39646)
