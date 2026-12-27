import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s35195 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 1153052360986968152) (lf 57349)) (node (lf 119309428007049) (lf 810740301567524880) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058221) (lf 1130517865209397262) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 129751768203276) (lf 1892547) (lf 1892547))) (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 8264952076524132401176) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 14496235547) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 9076626827968315326484) (lf 7315693613) (lf 7315693613))) (node (node (lf 87420906365063) (lf 783712101566103580) (lf 87420906365063) (lf 87420906365063)) (node (lf 1433647) (lf 8264952079822667284510) (lf 1433647) (lf 1433647)) (node (lf 102762974726246480931749908) (lf 130852286480432) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17249001717) (lf 114361557975096) (lf 17249001717) (lf 17249001717))) (node (node (lf 86321931657349) (lf 1008901980485607470) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 1130480481410842632) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761931) (lf 1130537662727225452) (lf 761931) (lf 761931)) (node (lf 3490065) (lf 7969930279830390702118) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 10478020865789331144716) (lf 7084360451406527102992) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 140750441922748) (lf 1130494775867523092) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564517) (lf 1153030365653811212) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 810727101253836816) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160359) (lf 783718704608559132) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906414733) (lf 1130494776941264932) (lf 15906414733) (lf 15906414733)) (node (lf 17248936173) (lf 6125057705276382412822) (lf 17248936173) (lf 17248936173))) (node (node (lf 44531361898505) (lf 783715955963707422) (lf 44531361898505) (lf 44531361898505)) (node (lf 131404458745999) (lf 1008901985317683246) (lf 131404458745999) (lf 131404458745999)) (node (lf 9003002018649834291348) (lf 1130512371275055172) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17248886969) (lf 127556637229126) (lf 17248886969) (lf 17248886969))) (node (node (lf 1237015) (lf 954868679756505152) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 1130512367248523272) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 7969669054559328321544) (lf 1728667) (lf 1728667)) (node (lf 3440927) (lf 1071975465952673840) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9463472261) (lf 3309923) (lf 9463472261) (lf 9463472261)) (node (lf 122606218043535) (lf 7822122132363240767512) (lf 122606218043535) (lf 122606218043535)) (node (lf 1026937276495052932) (lf 1130493676490096662) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 129751902421006) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887652990688889487364) (lf 702645109250031640) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90068884478223274941366282) (lf 8264925057125391384604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1504246260973486094) (lf 1130538757407031332) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 7852679219) (lf 1153035863883120662) (lf 7852679219) (lf 7852679219))) (node (node (lf 936828446616682632) (lf 107213927809068) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 417811) (lf 7084360466799689891884) (lf 417811) (lf 417811)) (node (lf 135804116164807) (lf 972886381565771846) (lf 135804116164807) (lf 135804116164807)) (node (lf 25636552814) (lf 134155988795496) (lf 25636552814) (lf 25636552814))) (node (node (lf 118208171532435) (lf 1008923970718318627) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 738675560435449868) (lf 417835) (lf 417835)) (node (lf 1810589) (lf 1153012773199069192) (lf 1810589) (lf 1810589)) (node (lf 3391789) (lf 8560181070686570725444) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1543626759) (lf 3252619) (lf 1543626759) (lf 1543626759)) (node (lf 10773348927599370608674) (lf 963862689435271192) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7047159879) (lf 11007123492) (lf 7047159879) (lf 7047159879)) (node (lf 197919140266084) (lf 9076473705580984451092) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 10537246853) (lf 864774695835664408) (lf 10537246853) (lf 10537246853)) (node (lf 59926672416805) (lf 963862689837924382) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430150867) (lf 1130533259983028262) (lf 14430150867) (lf 14430150867)) (node (lf 16443662549) (lf 118758396592166) (lf 16443662549) (lf 16443662549))) (node (node (lf 15944596496389) (lf 864785697394393132) (lf 15944596496389) (lf 15944596496389)) (node (lf 93091568025198314593337364) (lf 8265006131814288850990) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348761) (lf 1130534362313244752) (lf 53332287348761) (lf 53332287348761)) (node (lf 3350935) (lf 972867685371478052) (lf 3350935) (lf 3350935))) (node (node (lf 48929945329673) (lf 6420169578360718196752) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056347) (lf 1130533258238197772) (lf 2056347) (lf 2056347)) (node (lf 141302345474257) (lf 1153035862943596552) (lf 141302345474257) (lf 141302345474257)) (node (lf 3473723) (lf 1153049061244076102) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548883) (lf 3342675) (lf 548883) (lf 548883)) (node (lf 7969822186296669536392) (lf 1008898685172187152) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575599) (lf 1130531059349127182) (lf 12953575599) (lf 12953575599)) (node (lf 1990851) (lf 7305649320498383061004) (lf 1990851) (lf 1990851))) (node (node (lf 92918464454791) (lf 684626312694005776) (lf 92918464454791) (lf 92918464454791)) (node (lf 96218610196615) (lf 7896161310237346398232) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663115) (lf 16846225512) (lf 1663115) (lf 1663115)) (node (lf 15906726061) (lf 1153035863748902932) (lf 15906726061) (lf 15906726061))) (node (node (lf 96217938911367) (lf 878307490923020316) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026184060967) (lf 7896161313535881281566) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510599237829) (lf 1130512370469748792) (lf 121510599237829) (lf 121510599237829)) (node (lf 17249001689) (lf 135252279214136) (lf 17249001689) (lf 17249001689))) (node (node (lf 117108257235077) (lf 954862087988478004) (lf 117108257235077) (lf 117108257235077)) (node (lf 7986421811) (lf 1130485978969063432) (lf 7986421811) (lf 7986421811)) (node (lf 1558296054108602394) (lf 7674476113383164837896) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3375385) (lf 1153052357631524902) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103914386137229) (lf 7822284257551779889168) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 1130511268542185492) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 8707836057283482812428) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 878307490117713936) (lf 13624254603) (lf 13624254603)) (node (lf 128104447385737) (lf 963862689703706652) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062970472298791052) (lf 882795697320525860) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 17248936145) (lf 1153012774138593302) (lf 17248936145) (lf 17248936145))) (node (node (lf 44533509398541) (lf 864777994370547742) (lf 44533509398541) (lf 44533509398541)) (node (lf 1071961176664260750) (lf 1008905283852566580) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254295) (lf 1130522266879852612) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153056760913526968) (lf 118761215164496) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 47830836387863) (lf 963875879145463872) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953542169) (lf 1130522262853320712) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 9127198728) (lf 1810525) (lf 1810525)) (node (lf 3178789) (lf 8560172056890246201400) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3228009) (lf 10000375941) (lf 10000375941)) (node (lf 999903581552459918) (lf 6346391613663047041048) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 126458200121538) (lf 1130511268676403222) (lf 126458200121538) (lf 126458200121538)) (node (lf 6912794663) (lf 828740400520232974) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743115) (lf 92369916723224) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745452171) (lf 8264952078723155656732) (lf 11745452171) (lf 11745452171)) (node (lf 1712209) (lf 828753601303609382) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 101166076067876) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 98967322124340) (lf 1204243) (lf 1204243)) (node (lf 1089970077883973778) (lf 7822284272944942678060) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 135804116066455) (lf 1062958374113345606) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105569) (lf 135255768875116) (lf 2105569) (lf 2105569))) (node (node (lf 963857191877664914) (lf 5829855753602429288464) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1548459) (lf 85221546786828) (lf 1548459) (lf 1548459)) (node (lf 123160269340830) (lf 8560117987306438590472) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211569) (lf 1153035866970128452) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (node (lf 95119098552453) (lf 7084324427007554584600) (lf 95119098552453) (lf 95119098552453)) (node (lf 7047094341) (lf 1269808) (lf 7047094341) (lf 7047094341)) (node (lf 1908965) (lf 108861583835156) (lf 1908965) (lf 1908965))) (node (node (lf 1171471) (lf 963853888912908312) (lf 1171471) (lf 1171471)) (node (lf 90673421238059478307651596) (lf 7084324430306089467934) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430134419) (lf 140748628738075) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 17181229094) (lf 16443547829) (lf 16443547829))) (node (node (lf 46730922074117) (lf 963864884028997667) (lf 46730922074117) (lf 46730922074117)) (node (lf 134702322573477) (lf 7822284277342989189172) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973385241) (lf 1130538760359821392) (lf 5973385241) (lf 5973385241)) (node (lf 3514795) (lf 1153029267752779812) (lf 3514795) (lf 3514795))) (node (node (lf 10330573011789929414664) (lf 7895909104260166680592) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575917) (lf 1130485979371716622) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942040) (lf 1153051256106614792) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375425) (lf 8560262142076933308496) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (node (lf 253979) (lf 7822194185559232315408) (lf 253979) (lf 253979)) (node (lf 1441187618913452080) (lf 1130538755930636302) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315726437) (lf 936825693676109836) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001325701) (lf 734173610343907344) (lf 92919001325701) (lf 92919001325701)) (node (lf 1035923583082487970) (lf 6346391615862070296604) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 15906463941) (lf 16846274670) (lf 15906463941) (lf 15906463941)) (node (lf 1957999) (lf 101165136543766) (lf 1957999) (lf 1957999))) (node (node (lf 783713206245908618) (lf 963856087936163868) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 61026049810447) (lf 810742502201393196) (lf 61026049810447) (lf 61026049810447)) (node (lf 134705007206597) (lf 1130531062167699512) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577667257) (lf 118760409858116) (lf 16577667257) (lf 16577667257))) (node (node (lf 117110136348821) (lf 963869282075697204) (lf 117110136348821) (lf 117110136348821)) (node (lf 3422871575) (lf 1130493675550572552) (lf 3422871575) (lf 3422871575)) (node (lf 2056413) (lf 7231790284410349322248) (lf 2056413) (lf 2056413)) (node (lf 3375389) (lf 972886377069330480) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3473761) (lf 2483101701) (lf 2483101701)) (node (lf 990895282651873428) (lf 8265096187314162008080) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1614019) (lf 1130522263658627092) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 90169483231246) (lf 15906676901) (lf 15906676901))) (node (node (lf 15944059559947) (lf 963849490866135056) (lf 15944059559947) (lf 15944059559947)) (node (lf 1044928033423917192) (lf 7084324429206577840156) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449747531) (lf 1130522264732368932) (lf 7449747531) (lf 7449747531)) (node (lf 17248886993) (lf 1044917583901753366) (lf 17248886993) (lf 17248886993))) (node (node (lf 10035389090457605750796) (lf 954870333990141982) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35737416622097) (lf 963886879764824148) (lf 35737416622097) (lf 35737416622097)) (node (lf 12617969311018801217558) (lf 1130533261996294212) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1153055660596461752) (lf 135253889826896) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 47830836371475) (lf 1008911876090257472) (lf 47830836371475) (lf 47830836371475)) (node (lf 101716973658265) (lf 1130533257969762312) (lf 101716973658265) (lf 101716973658265)) (node (lf 761941) (lf 114358336749576) (lf 761941) (lf 761941)) (node (lf 3309861) (lf 1153030368606601272) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3244397) (lf 13221666949) (lf 13221666949)) (node (lf 352291) (lf 7822131139562495524888) (lf 352291) (lf 352291)) (node (lf 1035945575395639430) (lf 972862741730230294) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 7969930266636251168782) (lf 15638257831) (lf 15638257831))) (node (node (lf 11610988683) (lf 878296495538143256) (lf 11610988683) (lf 11610988683)) (node (lf 1417261) (lf 7896161312436369653788) (lf 1417261) (lf 1417261)) (node (lf 6510223377) (lf 891803996086911014) (lf 6510223377) (lf 6510223377)) (node (lf 9224480056519836713138) (lf 127554355527716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 117659019796566) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412517) (lf 8265096202707324796972) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076770979996205891734) (lf 1130537660177088582) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162371) (lf 135256305746036) (lf 3162371) (lf 3162371))) (node (node (lf 1253401) (lf 6641512492847125954576) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 1130512367516958732) (lf 1564843) (lf 1564843)) (node (lf 193520556802136) (lf 8560172030501967134728) (lf 193520556802136) (lf 193520556802136)) (node (lf 3424565) (lf 1153040265016705092) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355786375) (lf 3506557) (lf 13355786375) (lf 13355786375)) (node (lf 99517413499013) (lf 6641611576436974796824) (lf 99517413499013) (lf 99517413499013)) (node (lf 7046995977) (lf 13154607172) (lf 7046995977) (lf 7046995977)) (node (lf 7449976939) (lf 129752305074196) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080514063) (lf 1008913529116033048) (lf 2080514063) (lf 2080514063)) (node (lf 130304812884133) (lf 6641611579735509680158) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327135158293) (lf 108862053597232) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 13959299120) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 1008900885470511148) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 8265096207105371308084) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441764505) (lf 1130534362850115672) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293449) (lf 8707836070477622345764) (lf 3293449) (lf 3293449))) (node (node (lf 84122774184073) (lf 6420178585559972954128) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074909) (lf 1130494775464869902) (lf 4094074909) (lf 4094074909)) (node (lf 876647) (lf 81373255860236) (lf 876647) (lf 876647)) (node (lf 3506497) (lf 9076770976141740277840) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 1204359) (lf 1204359)) (node (lf 1302683) (lf 7084333429808762830864) (lf 1302683) (lf 1302683)) (node (lf 175926222979120) (lf 16845537300) (lf 175926222979120) (lf 175926222979120)) (node (lf 7852630117) (lf 7305793435686459179020) (lf 7852630117) (lf 7852630117))) (node (node (lf 756683911430455428) (lf 774708755769425936) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101716168335525) (lf 7822131141761518780444) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027366541) (lf 2097179) (lf 14027366541) (lf 14027366541)) (node (lf 16040943791) (lf 127553416003606) (lf 16040943791) (lf 16040943791))) (node (node (lf 9346855575561) (lf 1008913529384468508) (lf 9346855575561) (lf 9346855575561)) (node (lf 11142328842320922066958) (lf 810743601713020974) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8117540287063797563540) (lf 1107986673805738040) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443580633) (lf 135253084520516) (lf 16443580633) (lf 16443580633))) (node (node (lf 7822230220957885309074) (lf 1008905279020490804) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1396146674166186006) (lf 1130504670667014152) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 2056415) (lf 82472499068936) (lf 2056415) (lf 2056415)) (node (lf 3490077) (lf 1062963868517138480) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (node (lf 1288046537603203086) (lf 6346382606463792283672) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1613893) (lf 10066550806) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 108861181181966) (lf 1892455) (lf 1892455))) (node (node (lf 24740152582149) (lf 1008885487810928656) (lf 24740152582149) (lf 24740152582149)) (node (lf 1400875) (lf 6641611578635998052380) (lf 1400875) (lf 1400875)) (node (lf 7449747471) (lf 1130533259848810532) (lf 7449747471) (lf 7449747471)) (node (lf 140753462165712) (lf 8560172038198548529174) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 114908697059465) (lf 1008893184392323102) (lf 114908697059465) (lf 114908697059465)) (node (lf 1369129474381414416) (lf 7084333445201925619756) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 119311441748167) (lf 1130538759554515012) (lf 119311441748167) (lf 119311441748167)) (node (lf 208914994659388) (lf 130856380121176) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 118207768879251) (lf 1008922871206674467) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526441) (lf 1107970729612066824) (lf 12953526441) (lf 12953526441)) (node (lf 1843421) (lf 135249057988616) (lf 1843421) (lf 1843421)) (node (lf 3227943) (lf 8781623057767711047736) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1006706695) (lf 1006706695)) (node (lf 1400995) (lf 783718704340123672) (lf 1400995) (lf 1400995)) (node (lf 4765294601) (lf 1130533258909286422) (lf 4765294601) (lf 4765294601)) (node (lf 16577781959) (lf 6051207677487115059220) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293082253) (lf 810737553325326360) (lf 95118293082253) (lf 95118293082253)) (node (lf 24741897609229) (lf 783718704742776862) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206673) (lf 1130522264866586662) (lf 15101206673) (lf 15101206673)) (node (lf 7852564565) (lf 11140464678) (lf 7852564565) (lf 7852564565))) (node (node (lf 15944596496403) (lf 783720897659125804) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325255864341) (lf 7896017207143898185774) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348821) (lf 1044949473161969744) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227907) (lf 9002758795676143108132) (lf 3227907) (lf 3227907))) (node (node (lf 31337759301641) (lf 8264825971336519286800) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466523) (lf 1130522263121756172) (lf 1466523) (lf 1466523)) (node (lf 141302345490649) (lf 8560181037701221892104) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506487) (lf 8560226107782356140102) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 8412526040113757855906) (lf 8264925054926368129048) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7047159817) (lf 16845946950) (lf 7047159817) (lf 7047159817)) (node (lf 16040943787) (lf 6125057704176870785044) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154370575) (lf 92369916755996) (lf 3154370575) (lf 3154370575)) (node (lf 1062944631225090188) (lf 8264925058224903012382) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327135043605) (lf 138003205521456) (lf 64327135043605) (lf 64327135043605)) (node (lf 974935) (lf 16509747248) (lf 974935) (lf 974935))) (node (node (lf 117108257235091) (lf 810743601377476654) (lf 117108257235091) (lf 117108257235091)) (node (lf 6936804533563976614036) (lf 8265105220901695832128) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622493337) (lf 1130533264412213352) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326221) (lf 9076626837863919976486) (lf 3326221) (lf 3326221))) (node (node (lf 119309428007063) (lf 7895918111459421437968) (lf 119309428007063) (lf 119309428007063)) (node (lf 499741) (lf 1130511268139532302) (lf 499741) (lf 499741)) (node (lf 1925349) (lf 101164465455116) (lf 1925349) (lf 1925349)) (node (lf 3260741) (lf 1153055658985029712) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 548869) (lf 3408207) (lf 1153055659521900632) (lf 548869)) (node (lf 828746454143238280) (lf 864783497096069136) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058205) (lf 972862741193359374) (lf 12685058205) (lf 12685058205)) (node (lf 1892515) (lf 134149814779916) (lf 1892515) (lf 1892515))) (node (node (lf 1677860873) (lf 13087604771) (lf 1677860873) (lf 1677860873)) (node (lf 3154436103) (lf 7822284261949826400280) (lf 3154436103) (lf 3154436103)) (node (lf 876619) (lf 14496784472) (lf 876619) (lf 876619)) (node (lf 1639370194860933164) (lf 7305793440084505690132) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 96216999387271) (lf 810737553593761820) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941189349415) (lf 7822284265248361283614) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311307530437) (lf 138004682096688) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577896681) (lf 118759604551736) (lf 16577896681) (lf 16577896681))) (node (node (lf 99516339658901) (lf 864790088797028387) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 698136016694919176) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761883) (lf 1130537662861443182) (lf 761883) (lf 761883)) (node (lf 3522833) (lf 1153035864956862502) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597579) (lf 3440987) (lf 1597579) (lf 1597579)) (node (lf 10478164998020038606868) (lf 7822230214356251344912) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 140750441922744) (lf 828747553519894548) (lf 140750441922744) (lf 140750441922744)) (node (lf 6778560549) (lf 7969930265536739541004) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885787659) (lf 810737552788455440) (lf 2885787659) (lf 2885787659)) (node (lf 128104447402121) (lf 810740302372831260) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970472298791108) (lf 90170355744804) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16040960209) (lf 9002749780780306956310) (lf 16040960209) (lf 16040960209))) (node (node (lf 44533509398543) (lf 810737553727979550) (lf 44533509398543) (lf 44533509398543)) (node (lf 855780147877691534) (lf 864790095776448564) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 936856485035114564) (lf 1761367) (lf 1761367)) (node (lf 17248755897) (lf 134153707094086) (lf 17248755897) (lf 17248755897))) (node (node (lf 17044108140563) (lf 954870336271843392) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362543157) (lf 936833943771676680) (lf 4362543157) (lf 4362543157)) (node (lf 2056395) (lf 8559964864919107715080) (lf 2056395) (lf 2056395)) (node (lf 3473695) (lf 140751984590896) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000343173) (lf 3342691) (lf 10000343173) (lf 10000343173)) (node (lf 855771350710796430) (lf 7895909108658213191704) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630279) (lf 1130494776001740822) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 135249460641806) (lf 7986864231) (lf 7986864231))) (node (node (lf 9887652997285959254020) (lf 878287699444989976) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745468587) (lf 7084360458003596869660) (lf 11745468587) (lf 11745468587)) (node (lf 1504262754050588686) (lf 140748494503963) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7986896979) (lf 1153040261929697302) (lf 7986896979) (lf 7986896979))) (node (node (lf 114358941237388) (lf 95668787241006) (lf 114358941237388) (lf 114358941237388)) (node (lf 12148170899) (lf 7822230229749414133804) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 1130522267014070342) (lf 118211661586583) (lf 118211661586583)) (node (lf 3129462) (lf 135255500439656) (lf 3129462) (lf 3129462))) (node (node (lf 118208171532423) (lf 1008923970718318659) (lf 118208171532423) (lf 118208171532423)) (node (lf 1414163271698956314) (lf 1130493675819008012) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 15101321431) (lf 140746615554056) (lf 15101321431) (lf 15101321431)) (node (lf 3457327) (lf 1153030369411907652) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (node (lf 10773348923200854310916) (lf 1008898685709058072) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973270537) (lf 16845668388) (lf 5973270537) (lf 5973270537)) (node (lf 1908967) (lf 90169885884436) (lf 1908967) (lf 1908967))) (node (node (lf 11610988677) (lf 954852741401444376) (lf 11610988677) (lf 11610988677)) (node (lf 59926672416781) (lf 1008898686111711262) (lf 59926672416781) (lf 59926672416781)) (node (lf 16309199059) (lf 1071947981182058534) (lf 16309199059) (lf 16309199059)) (node (lf 16443662517) (lf 127554489745446) (lf 16443662517) (lf 16443662517))) (node (node (lf 29139004497941) (lf 878307491996762156) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740197) (lf 7896161322331974303790) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973401625) (lf 1098992668690514000) (lf 5973401625) (lf 5973401625)) (node (lf 3416479) (lf 8781478931584518651940) (lf 3416479) (lf 3416479))) (node (node (lf 48932092846101) (lf 6641530507245635469328) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227824150015983770) (lf 1071941932861472780) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345441489) (lf 8560262102494514708488) (lf 141302345441489) (lf 141302345441489)) (node (lf 3506491) (lf 1153051260267364422) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 972878684850667656) (lf 6420241635954756255760) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575583) (lf 1062934733740933134) (lf 12953575583) (lf 12953575583)) (node (lf 1990819) (lf 7674584201973245181964) (lf 1990819) (lf 1990819))) (node (node (lf 92919001325703) (lf 878285499884830736) (lf 92919001325703) (lf 92919001325703)) (node (lf 127005338443943) (lf 8265096191712208519192) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772246155) (lf 15838961772) (lf 15772246155) (lf 15772246155)) (node (lf 1941733) (lf 1153040261795479572) (lf 1941733) (lf 1941733))) (node (node (lf 6420178585566483398790) (lf 954852741669879836) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026184060943) (lf 8265096195010743402526) (lf 61026184060943) (lf 61026184060943)) (node (lf 134704738771141) (lf 936849887965347896) (lf 134704738771141) (lf 134704738771141)) (node (lf 17249001657) (lf 17181376568) (lf 17249001657) (lf 17249001657))) (node (node (lf 117110136316053) (lf 954862082686738484) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825524759) (lf 10402988040) (lf 3825524759) (lf 3825524759)) (node (lf 1827037) (lf 1152998479547695112) (lf 1827037) (lf 1827037)) (node (lf 3408153) (lf 936849882931986480) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 121506572181645) (lf 7896071233846752313360) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 891797948303196180) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 1153040261258608652) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 954852740864573456) (lf 11476787339) (lf 11476787339)) (node (lf 128105521160329) (lf 1008898685977493532) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062970471896088716) (lf 1130511269615927332) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 17248919785) (lf 828744798566744086) (lf 17248919785) (lf 17248919785))) (node (node (lf 44533509398537) (lf 878307491057238046) (lf 44533509398537) (lf 44533509398537)) (node (lf 1071961176664227982) (lf 954868685393788992) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426781003799) (lf 1044942876092203076) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153056760913395896) (lf 127557308317776) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1677910023) (lf 963877535526600768) (lf 1677910023) (lf 1677910023)) (node (lf 106115288703145) (lf 1044920334828765192) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321749) (lf 101164197019656) (lf 6510321749) (lf 6510321749)) (node (lf 3195173) (lf 1153029269094957112) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3342697) (lf 11074117765) (lf 11074117765)) (node (lf 8191210140077751713934) (lf 6420178589958019465240) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117661100425350) (lf 1130512368188047382) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040927463) (lf 972855590743572494) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731940491) (lf 107213659242520) (lf 9731940491) (lf 9731940491)) (node (lf 15772016811) (lf 7822284264148849655836) (lf 15772016811) (lf 15772016811)) (node (lf 794705) (lf 1130504672680280102) (lf 794705) (lf 794705)) (node (lf 16577880275) (lf 107763145932836) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 105564391891008) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 7896071249239915102252) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 1130533262130511942) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105537) (lf 17181802604) (lf 2105537) (lf 2105537))) (node (node (lf 963853893275631750) (lf 756688309945827344) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548443) (lf 882790748511567884) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 7305793433487435923464) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 8560262135479863541828) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (node (lf 125905692598437) (lf 7822194189957278826520) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436383241) (lf 2056240) (lf 5436383241) (lf 5436383241)) (node (lf 15638241449) (lf 114359142055956) (lf 15638241449) (lf 15638241449))) (node (node (lf 1140973579) (lf 1008889885857439768) (lf 1140973579) (lf 1140973579)) (node (lf 95119232770189) (lf 7822194193255813709854) (lf 95119232770189) (lf 95119232770189)) (node (lf 16309182611) (lf 138001057775664) (lf 16309182611) (lf 16309182611)) (node (lf 16443416757) (lf 12348489776) (lf 16443416757) (lf 16443416757))) (node (node (lf 46732801155093) (lf 963864889196724268) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447589) (lf 7896071253637961613364) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288921) (lf 1044953871208480856) (lf 6510288921) (lf 6510288921)) (node (lf 3547567) (lf 8707755005684329529380) (lf 3547567) (lf 3547567))) (node (node (lf 10330573028832560988180) (lf 8264843985735028801552) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575901) (lf 10403037198) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942032) (lf 1153052355618258952) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408193) (lf 8707836094666878156880) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 221203) (lf 7895981161854204739600) (lf 221203) (lf 221203)) (node (lf 1441187618913452080) (lf 698140415546802196) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852597349) (lf 972854491231944716) (lf 7852597349) (lf 7852597349))) (node (node (lf 92919001391241) (lf 711647910458277904) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486285992611741450374) (lf 6420178592157042720796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13624713357) (lf 16846323828) (lf 13624713357) (lf 13624713357)) (node (lf 909419) (lf 107762206408726) (lf 909419) (lf 909419))) (node (node (lf 783713206245908614) (lf 963877533110681628) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 61026049777679) (lf 864785697729937452) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510330671253) (lf 1130534360702631992) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248985321) (lf 127556503011396) (lf 17248985321) (lf 17248985321))) (node (node (lf 117110136283269) (lf 963877534721294388) (lf 117110136283269) (lf 117110136283269)) (node (lf 7986372647) (lf 747682759421771784) (lf 7986372647) (lf 7986372647)) (node (lf 1810587) (lf 7305577260705321746440) (lf 1810587) (lf 1810587)) (node (lf 3391773) (lf 1062958370958917680) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 990895282651873420) (lf 8265105194513416765456) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1630403) (lf 1044920335634071572) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 9529851918) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740152582155) (lf 963859940119330832) (lf 24740152582155) (lf 24740152582155)) (node (lf 8560118005452542083208) (lf 7822194192156302082076) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5436432399) (lf 1044925283906158628) (lf 5436432399) (lf 5436432399)) (node (lf 140753462198504) (lf 140747555078166) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10035389090457605750792) (lf 963859941058854942) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35737416605713) (lf 1008922876038611028) (lf 35737416605713) (lf 35737416605713)) (node (lf 12618104419557713788950) (lf 1071964473856475204) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056435) (lf 17181573200) (lf 2056435) (lf 2056435))) (node (node (lf 47830836371463) (lf 1008913531800387648) (lf 47830836371463) (lf 47830836371463)) (node (lf 12416622761) (lf 1071941932593037320) (lf 12416622761) (lf 12416622761)) (node (lf 6241820701) (lf 118756383326216) (lf 6241820701) (lf 6241820701)) (node (lf 3326245) (lf 7969930289725995352120) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221798021) (lf 3260781) (lf 13221798021) (lf 13221798021)) (node (lf 417827) (lf 7895918115857467949080) (lf 417827) (lf 417827)) (node (lf 5436399685) (lf 1130522263792844822) (lf 5436399685) (lf 5436399685)) (node (lf 16577847527) (lf 8781623034677966864398) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321394720901) (lf 783715955561054232) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941055131685) (lf 8265096193911231774748) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843409) (lf 1130512369261789222) (lf 1843409) (lf 1843409)) (node (lf 2007157) (lf 129753378816036) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 123156577935456) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412501) (lf 8265105209906579554348) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061472918) (lf 1130538759688732742) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3187075) (lf 17181868148) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 7084234350616960499728) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564827) (lf 936833944040112140) (lf 1564827) (lf 1564827)) (node (lf 193520556802128) (lf 1153029265873731592) (lf 193520556802128) (lf 193520556802128)) (node (lf 3522869) (lf 1153049061109858372) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10134610055) (lf 3539325) (lf 10134610055) (lf 10134610055)) (node (lf 125906229502117) (lf 7084333434206809341976) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047159889) (lf 16845930564) (lf 7047159889) (lf 7047159889)) (node (lf 7315742763) (lf 134150351650836) (lf 7315742763) (lf 7315742763))) (node (node (lf 3154255887) (lf 734173611149213724) (lf 3154255887) (lf 3154255887)) (node (lf 130303739076749) (lf 7084333437505344225310) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327403610181) (lf 138001997414448) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986896983) (lf 14496235568) (lf 7986896983) (lf 7986896983))) (node (node (lf 83418980840614172431630340) (lf 1008900880973979692) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 8265105214304626065460) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272279) (lf 1130537661385048152) (lf 15101272279) (lf 15101272279)) (node (lf 3178765) (lf 1153040262869221412) (lf 3178765) (lf 3178765))) (node (node (lf 119307280507029) (lf 6641539514444890226704) (lf 119307280507029) (lf 119307280507029)) (node (lf 499765) (lf 85221681004558) (lf 499765) (lf 499765)) (node (lf 843843) (lf 7674512144379207122956) (lf 843843) (lf 843843)) (node (lf 3522881) (lf 1153040265822011472) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 1269907) (lf 7822203192758487072784) (lf 1269907) (lf 1269907)) (node (lf 106115624304824) (lf 738675560972320788) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 7969876222341210996748) (lf 7315693637) (lf 7315693637))) (node (node (lf 756688309476966532) (lf 774698305241579536) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 92919941079177) (lf 7895918118056491204636) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832771213) (lf 2097307) (lf 14832771213) (lf 14832771213)) (node (lf 16040911023) (lf 134150485868566) (lf 16040911023) (lf 16040911023))) (node (node (lf 26939175854093) (lf 92369916772382) (lf 26939175854093) (lf 26939175854093)) (node (lf 96218744414351) (lf 864786797241565230) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002018649834406036) (lf 1130538758749208632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443580601) (lf 17181474884) (lf 16443580601) (lf 16443580601))) (node (node (lf 7822230218758660702340) (lf 1008913530995081268) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1396180759429398566) (lf 882790748243132424) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 1826971) (lf 6789077433839769534472) (lf 1826971) (lf 1826971)) (node (lf 3522845) (lf 140751447654448) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3195235) (lf 2483200005) (lf 2483200005)) (node (lf 157232243359766) (lf 6420169582758764707864) (lf 157232243359766) (lf 157232243359766)) (node (lf 11953940565910645915652) (lf 10403102742) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449944167) (lf 114358739402766) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957921293) (lf 1008885487811190800) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154485291) (lf 7084333436405832597532) (lf 3154485291) (lf 3154485291)) (node (lf 7449698319) (lf 1071946881670430756) (lf 7449698319) (lf 7449698319)) (node (lf 140753327947984) (lf 1153029266813255702) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 114908697043081) (lf 1008895937332641822) (lf 114908697043081) (lf 114908697043081)) (node (lf 1466419) (lf 7822203208151649861676) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 140750642962500) (lf 122610110881991) (lf 122610110881991)) (node (lf 208914457788476) (lf 135254426697816) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 87421443301511) (lf 1008922875703066708) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953526425) (lf 1130538755527983112) (lf 12953526425) (lf 12953526425)) (node (lf 15101304989) (lf 17180983304) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 8781695115361749106744) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543577607) (lf 3195253) (lf 1543577607) (lf 1543577607)) (node (lf 1466531) (lf 810740302104395800) (lf 1466531) (lf 1466531)) (node (lf 5973352519) (lf 1130534358420930582) (lf 5973352519) (lf 5973352519)) (node (lf 16577781927) (lf 6124994653782087483412) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537279629) (lf 810731500307120152) (lf 10537279629) (lf 10537279629)) (node (lf 59926403964965) (lf 810740302507048990) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 1044926383417786406) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 101166210285606) (lf 7852564533) (lf 7852564533))) (node (node (lf 29138736029715) (lf 878297596391964716) (lf 29138736029715) (lf 29138736029715)) (node (lf 64324987297813) (lf 8264952088618760306734) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401685) (lf 1130531063778312272) (lf 5973401685) (lf 5973401685)) (node (lf 3260675) (lf 9076545771971115532324) (lf 3260675) (lf 3260675))) (node (node (lf 48929945346057) (lf 5829873768000938803216) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056371) (lf 1044920335097200652) (lf 2056371) (lf 2056371)) (node (lf 141302345490641) (lf 1153030365385375752) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522871) (lf 1153035867104346182) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355901063) (lf 3441023) (lf 13355901063) (lf 13355901063)) (node (lf 8412490009117514285188) (lf 7084360455804573614104) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12101460473105837752328) (lf 13959299099) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 9224444023324234301610) (lf 6789149498030877360148) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81604190059559036492267526) (lf 774708756574732316) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1062952877763674252) (lf 7084360459103108497438) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726248130400632900) (lf 127553751547952) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880279) (lf 2097200) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626131) (lf 954858784151855150) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 8265105231896812109908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564368537) (lf 1071984265065775208) (lf 14564368537) (lf 14564368537)) (node (lf 3162383) (lf 7969876236634862157862) (lf 3162383) (lf 3162383))) (node (node (lf 101715094446217) (lf 8264852992934283558928) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559221) (lf 891797947900542990) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 107761535320076) (lf 1990885) (lf 1990885)) (node (lf 3293509) (lf 8707908156658962727000) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90119) (lf 3457359) (lf 1153055660864077932) (lf 90119)) (node (lf 972861642219094152) (lf 954855489643642896) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12684992669) (lf 1130522263255973902) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 135249326424076) (lf 1990891) (lf 1990891))) (node (node (lf 9739988966106397196292) (lf 123158389325859) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6912598055) (lf 7896071238244798824472) (lf 6912598055) (lf 6912598055)) (node (lf 614411) (lf 16846094424) (lf 614411) (lf 614411)) (node (lf 1941739) (lf 7674728321559367811092) (lf 1941739) (lf 1941739))) (node (node (lf 96217938927759) (lf 864780749122306076) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026184060971) (lf 7896071241543333707806) (lf 61026184060971) (lf 61026184060971)) (node (lf 134704470319301) (lf 17180262427) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896633) (lf 127555697705016) (lf 16577896633) (lf 16577896633))) (node (node (lf 117108525703317) (lf 864790095440904244) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825623079) (lf 1130481580922486792) (lf 3825623079) (lf 3825623079)) (node (lf 680011) (lf 1130538762373087342) (lf 680011) (lf 680011)) (node (lf 3195157) (lf 8781623047872106397734) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 10478164998020038606860) (lf 7896017190651223769104) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 140750441906360) (lf 1130504671472320532) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906709733) (lf 8707800028486463782924) (lf 15906709733) (lf 15906709733))) (node (node (lf 5033271307) (lf 864780748316999696) (lf 5033271307) (lf 5033271307)) (node (lf 101716168319113) (lf 864783497901375516) (lf 101716168319113) (lf 101716168319113)) (node (lf 990906280788394124) (lf 828752501791981604) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 17248936169) (lf 9076536757075279380502) (lf 17248936169) (lf 17248936169))) (node (node (lf 26939175837705) (lf 810734798842003486) (lf 26939175837705) (lf 26939175837705)) (node (lf 1071961176664260774) (lf 954862088324022324) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254343) (lf 1130517868833275972) (lf 65426915254343) (lf 65426915254343)) (node (lf 15638143161) (lf 135253218738246) (lf 15638143161) (lf 15638143161))) (node (node (lf 1677910035) (lf 963875879145439267) (lf 1677910035) (lf 1677910035)) (node (lf 3825639449) (lf 1130517864806744072) (lf 3825639449) (lf 3825639449)) (node (lf 1663131) (lf 1153003977105915912) (lf 1663131) (lf 1663131)) (node (lf 3490079) (lf 140753058463792) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074084997) (lf 3178857) (lf 11074084997) (lf 11074084997)) (node (lf 999886538786652302) (lf 8264843990133075312664) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 712775) (lf 828747553654112278) (lf 712775) (lf 712775)) (node (lf 7449927751) (lf 17181032462) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887652997286160605188) (lf 734173610880778264) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11611234443) (lf 7822230220953321111580) (lf 11611234443) (lf 11611234443)) (node (lf 1504262754050555918) (lf 91262686642203) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 7986896947) (lf 1153052356557783062) (lf 7986896947) (lf 7986896947))) (node (node (lf 114358941237384) (lf 95668786454574) (lf 114358941237384) (lf 114358941237384)) (node (lf 16308936883) (lf 7896017206044386557996) (lf 16308936883) (lf 16308936883)) (node (lf 135804653068487) (lf 1044943975603830854) (lf 135804653068487) (lf 135804653068487)) (node (lf 3129454) (lf 17181769832) (lf 3129454) (lf 3129454))) (node (node (lf 711652314142883974) (lf 1008923977362178134) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1564861) (lf 747682759690207244) (lf 1564861) (lf 1564861)) (node (lf 15101321375) (lf 7231952413996934955016) (lf 15101321375) (lf 15101321375)) (node (lf 3506479) (lf 7969930296323065118788) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (node (lf 10773348927598900822020) (lf 6420241640352802766872) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047012361) (lf 16845684774) (lf 7047012361) (lf 7047012361)) (node (lf 15638257833) (lf 9932505108) (lf 15638257833) (lf 15638257833))) (node (node (lf 11611119757) (lf 954846689523949592) (lf 11611119757) (lf 11611119757)) (node (lf 59926403915789) (lf 6420241643651337650206) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916691) (lf 1130534359494672422) (lf 14295916691) (lf 14295916691)) (node (lf 134706483601589) (lf 129753513033766) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46731190542357) (lf 954857684640038947) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740181) (lf 8265096203806836424750) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288981) (lf 1130537660848177232) (lf 6510288981) (lf 6510288981)) (node (lf 3449251) (lf 9076626836764408348708) (lf 3449251) (lf 3449251))) (node (node (lf 48932092846089) (lf 7084252365015470014480) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548349) (lf 1130534357749841932) (lf 1548349) (lf 1548349)) (node (lf 9445746397716005191888) (lf 1153040260990173192) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522875) (lf 1153052359779008582) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 972878684850651272) (lf 6641602564839673528336) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819226783) (lf 1071941932995690510) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 7969732107153134878732) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 84122371432581) (lf 734172510832263184) (lf 84122371432581) (lf 84122371432581)) (node (lf 127005338427527) (lf 8265105198911463276568) (lf 127005338427527) (lf 127005338427527)) (node (lf 14027415749) (lf 16846258284) (lf 14027415749) (lf 14027415749)) (node (lf 15906676909) (lf 1153055654958497812) (lf 15906676909) (lf 15906676909))) (node (node (lf 711647915559436422) (lf 954848888547205148) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 25841409253391) (lf 8265105202209998159902) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311307415701) (lf 1130517868027969592) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577798361) (lf 108864805060676) (lf 16577798361) (lf 16577798361))) (node (node (lf 99516339626117) (lf 963869282075574307) (lf 99516339626117) (lf 99516339626117)) (node (lf 7986421799) (lf 16845438984) (lf 7986421799) (lf 7986421799)) (node (lf 1810643) (lf 78074452492296) (lf 1810643) (lf 1810643)) (node (lf 3424537) (lf 972885277557686320) (lf 3424537) (lf 3424537)))) (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 846763051944411276) (lf 8265006115321614434320) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 614467) (lf 1130512368053829652) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 82472901722126) (lf 16443613413) (lf 16443613413))) (node (node (lf 7453250302387237781643) (lf 954842291477438480) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 828755251310133384) (lf 6420241642551826022428) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1062970472298741900) (lf 891802896575283236) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 15906709713) (lf 936831191234248726) (lf 15906709713) (lf 15906709713))) (node (node (lf 10035244958226898321416) (lf 954849988058570782) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 35737416622125) (lf 963875884648546368) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426780905495) (lf 1130531062973005892) (lf 65426780905495) (lf 65426780905495)) (node (lf 1108019664322756792) (lf 130855843250256) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 5838675991) (lf 1008911876090232867) (lf 5838675991) (lf 5838675991)) (node (lf 106115288703129) (lf 1130531058946473992) (lf 106115288703129) (lf 106115288703129)) (node (lf 794717) (lf 107761266884616) (lf 794717) (lf 794717)) (node (lf 3227941) (lf 7674737348549831868472) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3178861) (lf 13221601413) (lf 13221601413)) (node (lf 303139) (lf 6641539518842936737816) (lf 303139) (lf 303139)) (node (lf 126457193447558) (lf 936833944711200790) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577798375) (lf 7969876223440722624526) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049483) (lf 774708756306296856) (lf 95118293049483) (lf 95118293049483)) (node (lf 15771984011) (lf 7896071240443822080028) (lf 15771984011) (lf 15771984011)) (node (lf 663569) (lf 882796796832153638) (lf 663569) (lf 663569)) (node (lf 16577880243) (lf 108862657576996) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 116559508168788) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579221) (lf 8265006130714777223212) (lf 31339638579221) (lf 31339638579221)) (node (lf 8191327264458147414166) (lf 1071965573368102982) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248821441) (lf 135255903092846) (lf 17248821441) (lf 17248821441))) (node (node (lf 963857191877664902) (lf 6346364587667236257808) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 2056381) (lf 1130511268005314572) (lf 2056381) (lf 2056381)) (node (lf 1585320401323098192) (lf 7674728314962298044424) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3309873) (lf 8707836088069808390212) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (node (lf 99517145063557) (lf 7895981166252251250712) (lf 99517145063557) (lf 99517145063557)) (node (lf 7047159877) (lf 16845832248) (lf 7047159877) (lf 7047159877)) (node (lf 15638241449) (lf 118757188632596) (lf 15638241449) (lf 15638241449))) (node (node (lf 1140973575) (lf 1008895936929988632) (lf 1140973575) (lf 1140973575)) (node (lf 130303739125925) (lf 7895981169550786134046) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 107762541953072) (lf 1744981) (lf 1744981)) (node (lf 134705544077493) (lf 13153894448) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 29139004465157) (lf 963864884029186092) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447573) (lf 8265006135112823734324) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709622509781) (lf 1130531064315183192) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178761) (lf 1153030367264423972) (lf 3178761) (lf 3178761))) (node (node (lf 10330573028832560988168) (lf 756691608480759824) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 532541) (lf 738675560569667598) (lf 532541) (lf 532541)) (node (lf 1153045214564909264) (lf 1153055654153191432) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3440961) (lf 8781623070961850581072) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 221195) (lf 8264916043329066860560) (lf 221195) (lf 221195)) (node (lf 175926223011896) (lf 1130485979774369812) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047258181) (lf 140746883989516) (lf 7047258181) (lf 7047258181))) (node (node (lf 6198790635083801870468) (lf 92369916657680) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1035920284480454790) (lf 6641539521041959993372) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14832771269) (lf 16510050422) (lf 14832771269) (lf 14832771269)) (node (lf 909415) (lf 108861718052886) (lf 909415) (lf 909415))) (node (node (lf 783713206178758790) (lf 1008895937198424092) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11142328842871013457958) (lf 963864889532268588) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 134704470204565) (lf 1098979474550980664) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248985305) (lf 130855037943876) (lf 17248985305) (lf 17248985305))) (node (node (lf 6641530511650192507012) (lf 1008905279020367907) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7986372631) (lf 1130494775062216712) (lf 7986372631) (lf 7986372631)) (node (lf 1827027) (lf 7674512142180183867400) (lf 1827027) (lf 1827027)) (node (lf 3440925) (lf 140750776483888) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 8117414155484147122316) (lf 5829873772398985314328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 1130537656821645332) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 101164599672846) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957888523) (lf 963849490866397200) (lf 24740957888523) (lf 24740957888523)) (node (lf 1044936279962468488) (lf 7895981168451274506268) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7449747527) (lf 1130531060825522212) (lf 7449747527) (lf 7449747527)) (node (lf 130857723298000) (lf 9076626829067826954262) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10035389090457605734408) (lf 963857187447791646) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1369129474381430828) (lf 1008923975550238806) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12618104419557713690646) (lf 1130534361507938372) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2056427) (lf 127557845188696) (lf 2056427) (lf 2056427))) (node (node (lf 5838725143) (lf 963886874261880899) (lf 5838725143) (lf 5838725143)) (node (lf 12416622745) (lf 1130534357481406472) (lf 12416622745) (lf 12416622745)) (node (lf 761885) (lf 127552476479496) (lf 761885) (lf 761885)) (node (lf 3162407) (lf 8560226100085774745656) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7231862348606289805445) (lf 3342701) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351843) (lf 8264852997332330070040) (lf 1351843) (lf 1351843)) (node (lf 5973270597) (lf 1044920335768289302) (lf 5973270597) (lf 5973270597)) (node (lf 16040911047) (lf 1153040261392826382) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743109) (lf 783709902542848024) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131661) (lf 8265105201110486532124) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206673) (lf 936839992360697894) (lf 15101206673) (lf 15101206673)) (node (lf 7852679253) (lf 135250937036836) (lf 7852679253) (lf 7852679253))) (node (node (lf 7748434236364146507923) (lf 123158389915744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 7084360467899201519662) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 972891879123910736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 17181884534) (lf 3195139) (lf 3195139))) (node (node (lf 31337759301653) (lf 7822104113566684741648) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056383) (lf 1130517865075179532) (lf 2056383) (lf 2056383)) (node (lf 193520556769360) (lf 7674737322161552801800) (lf 193520556769360) (lf 193520556769360)) (node (lf 3359031) (lf 1153051260133146692) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 125906229436549) (lf 7822203197156533583896) (lf 125906229436549) (lf 125906229436549)) (node (lf 5973352457) (lf 13288128539) (lf 5973352457) (lf 5973352457)) (node (lf 16040960235) (lf 135249863294996) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080497675) (lf 711654507528044572) (lf 2080497675) (lf 2080497675)) (node (lf 846771849111306380) (lf 7822203200455068467230) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972254741) (lf 114359611818032) (lf 48933972254741) (lf 48933972254741)) (node (lf 974963) (lf 15570108464) (lf 974963) (lf 974963))) (node (node (lf 86321931657363) (lf 1008913530458210348) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702859460773) (lf 7896161332227578953792) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564384921) (lf 1130538760896692312) (lf 14564384921) (lf 14564384921)) (node (lf 3195149) (lf 140748628820006) (lf 3195149) (lf 3195149))) (node (node (lf 101715094462601) (lf 7084261372214724771856) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094009373) (lf 1130504671069667342) (lf 4094009373) (lf 4094009373)) (node (lf 106994141370981130044981282) (lf 90169349013516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3547567) (lf 1153049061915164752) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 1597575) (lf 1597575)) (node (lf 1269899) (lf 7895990169053459496976) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151800) (lf 1130493676355878932) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 7969885229540465754124) (lf 7315693605) (lf 7315693605))) (node (node (lf 756688309946753158) (lf 783705503086960656) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 128104447402149) (lf 8264852999531353325596) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906513037) (lf 2097403) (lf 15906513037) (lf 15906513037)) (node (lf 131407344877742) (lf 135249997512726) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 44531361898509) (lf 107213659291678) (lf 44531361898509) (lf 44531361898509)) (node (lf 131403384971407) (lf 954858789789138990) (lf 131403384971407) (lf 131403384971407)) (node (lf 9002984002601856041108) (lf 140754334187576) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443449529) (lf 114362497499206) (lf 16443449529) (lf 16443449529))) (node (node (lf 7822230220957683957892) (lf 954868679756480547) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1396180759429398550) (lf 1130511267736879112) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 1728715) (lf 7231799291609604079624) (lf 1728715) (lf 1728715)) (node (lf 3359007) (lf 1044953867785797680) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3228003) (lf 4630683653) (lf 4630683653)) (node (lf 157232243359758) (lf 6641530511643681980440) (lf 157232243359758) (lf 157232243359758)) (node (lf 15369674949) (lf 16845553686) (lf 15369674949) (lf 15369674949)) (node (lf 7986815079) (lf 118756785979406) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740957888517) (lf 1008913528579162128) (lf 24740957888517) (lf 24740957888517)) (node (lf 3020251147) (lf 7822203199355556839452) (lf 3020251147) (lf 3020251147)) (node (lf 7449665551) (lf 1130534359360454692) (lf 7449665551) (lf 7449665551)) (node (lf 1990771) (lf 1153030366324899862) (lf 1990771) (lf 1990771))) (node (node (lf 79724123619464) (lf 1008893184392585246) (lf 79724123619464) (lf 79724123619464)) (node (lf 434227) (lf 7895990184446622285868) (lf 434227) (lf 434227)) (node (lf 135804250415303) (lf 936857584546742342) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711431637323710524) (lf 17181638744) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 118208171548823) (lf 1008922871206674499) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416524441) (lf 698136016963354636) (lf 12416524441) (lf 12416524441)) (node (lf 1810645) (lf 1153011673687425032) (lf 1810645) (lf 1810645)) (node (lf 3326247) (lf 1153049060304551992) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3228021) (lf 2617319431) (lf 2617319431)) (node (lf 1351717) (lf 864783497632940056) (lf 1351717) (lf 1351717)) (node (lf 7047094343) (lf 1130538756467507222) (lf 7047094343) (lf 7047094343)) (node (lf 15503777959) (lf 6789077440436839301140) (lf 15503777959) (lf 15503777959))) (node (node (lf 11611021453) (lf 878300893584719896) (lf 11611021453) (lf 11611021453)) (node (lf 59926403964941) (lf 864783498035593246) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839167571) (lf 1130531060959739942) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 107763280150566) (lf 7852433461) (lf 7852433461))) (node (node (lf 46730922074131) (lf 810742501865848876) (lf 46730922074131) (lf 46730922074131)) (node (lf 93089501971846011145191444) (lf 7822284274044454305838) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106603545) (lf 1130533262801600592) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293443) (lf 1153012775078117412) (lf 3293443) (lf 3293443))) (node (node (lf 48932092846103) (lf 756690508969115664) (lf 48932092846103) (lf 48932092846103)) (node (lf 1400987) (lf 1130531059214909452) (lf 1400987) (lf 1400987)) (node (lf 123709890961617) (lf 7969930263337716285448) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359035) (lf 8560262136579375169606) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3473791) (lf 13356032135) (lf 13356032135)) (node (lf 8412526037914533249156) (lf 7822230218754297856024) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12101532535098593296392) (lf 13959913552) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 1941613) (lf 9002758786880050085908) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365067) (lf 878296495806578716) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709974640019669132) (lf 7822230222052832739358) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762089264516544363790356) (lf 138004279394352) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577781975) (lf 107764488110136) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 963865983540813870) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 138001997414427) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272217) (lf 1130534363923857512) (lf 15101272217) (lf 15101272217)) (node (lf 3408145) (lf 1153029267886997542) (lf 3408145) (lf 3408145))) (node (node (lf 119307280490633) (lf 774711504548495376) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559213) (lf 1130512367651176462) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 114358605185036) (lf 1876163) (lf 1876163)) (node (lf 3408201) (lf 1153051261475323992) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 155659) (lf 3293523) (lf 155659) (lf 155659)) (node (lf 972878684850667668) (lf 963862688898400272) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864795044384964764) (lf 1044920335231418382) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1925315) (lf 17181016076) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432583) (lf 734170311808974864) (lf 84122371432583) (lf 84122371432583)) (node (lf 10847144907794593103878) (lf 8265006119719660945432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1925323) (lf 15570526312) (lf 1925323) (lf 1925323)) (node (lf 15906726061) (lf 7674737328758622568468) (lf 15906726061) (lf 15906726061))) (node (node (lf 96217938911371) (lf 864776894858919964) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189316623) (lf 8265006123018195828766) (lf 26941189316623) (lf 26941189316623)) (node (lf 117112149942421) (lf 1130511270958104632) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249001705) (lf 129754720993336) (lf 17249001705) (lf 17249001705))) (node (node (lf 99516071190661) (lf 864790088998453300) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825623063) (lf 698140414741495816) (lf 3825623063) (lf 3825623063)) (node (lf 614427) (lf 76974940848136) (lf 614427) (lf 614427)) (node (lf 3277077) (lf 1153040263003439142) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3539291) (lf 1597587) (lf 1597587)) (node (lf 85837127663780156267462668) (lf 8264952072126085890064) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1597507) (lf 882790749048438804) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 1153035863212032012) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 864770297789153296) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160357) (lf 954855490448949276) (lf 128105521160357) (lf 128105521160357)) (node (lf 1062963874826322060) (lf 1130504672546062372) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040927441) (lf 7969741119849947774998) (lf 16040927441) (lf 16040927441))) (node (node (lf 44531361882121) (lf 864780749256523806) (lf 44531361882121) (lf 44531361882121)) (node (lf 1071952929991475342) (lf 963869287578779700) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106488855) (lf 972885282054144068) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153056760913527000) (lf 17181491270) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 2080579607) (lf 963875884313002048) (lf 2080579607) (lf 2080579607)) (node (lf 4362543129) (lf 972862740790706184) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956932425629850) (lf 90169080578056) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522847) (lf 7674728341350577111096) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 13221568645) (lf 13221568645)) (node (lf 999903581552459926) (lf 756691609017630744) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 127008023044231) (lf 882790749182656534) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927719) (lf 1153012773601722382) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321394720907) (lf 711652308504789016) (lf 86321394720907) (lf 86321394720907)) (node (lf 15772000427) (lf 7896017197248293535772) (lf 15772000427) (lf 15772000427)) (node (lf 1504262753647902734) (lf 91269867372582) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 16577896691) (lf 11006246948) (lf 16577896691) (lf 16577896691))) (node (node (lf 114358941221000) (lf 107214062026798) (lf 114358941221000) (lf 114358941221000)) (node (lf 16308920467) (lf 8264952087519248678956) (lf 16308920467) (lf 16308920467)) (node (lf 122609976533143) (lf 1130531063107223622) (lf 122609976533143) (lf 122609976533143)) (node (lf 25636552814) (lf 134156257230956) (lf 25636552814) (lf 25636552814))) (node (node (lf 7895918115861830975622) (lf 5756068777307456864272) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548467) (lf 1130494775330652172) (lf 1548467) (lf 1548467)) (node (lf 14967038111) (lf 7674674271766769500168) (lf 14967038111) (lf 14967038111)) (node (lf 3178801) (lf 8560226106682844512324) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (node (lf 99517413531813) (lf 6641602569237720039448) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352517) (lf 393243) (lf 5973352517) (lf 5973352517)) (node (lf 15638257833) (lf 107762072190996) (lf 15638257833) (lf 15638257833))) (node (node (lf 6346382602072256233604) (lf 963859940656201752) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90673421238059478307651620) (lf 6641602572536254922782) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16309215443) (lf 1130538757541249062) (lf 16309215443) (lf 16309215443)) (node (lf 16443547861) (lf 135251071254566) (lf 16443547861) (lf 16443547861))) (node (node (lf 29138736029701) (lf 954857689941966892) (lf 29138736029701) (lf 29138736029701)) (node (lf 99517816152213) (lf 8265105211006091182126) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287332377) (lf 1107999867945271376) (lf 53332287332377) (lf 53332287332377)) (node (lf 3482023) (lf 7969876235535350530084) (lf 3482023) (lf 3482023))) (node (node (lf 10330428896601853558792) (lf 7822122127965194256400) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362575925) (lf 1130538755796418572) (lf 4362575925) (lf 4362575925)) (node (lf 1013431976714764496) (lf 1153049057083326472) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3350935) (lf 1153055658313941062) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 237595) (lf 7084324422609508073488) (lf 237595) (lf 237595)) (node (lf 1581121) (lf 1130534357884059662) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 891789696731316236) (lf 1876069) (lf 1876069))) (node (node (lf 92918464454789) (lf 702640711203520528) (lf 92918464454789) (lf 92918464454789)) (node (lf 783718705347707014) (lf 756691609286066204) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027415693) (lf 15973179502) (lf 14027415693) (lf 14027415693)) (node (lf 1941677) (lf 10066722838) (lf 1941677) (lf 1941677))) (node (node (lf 783705509597364358) (lf 954870333855924252) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 61026049810471) (lf 783720904437121068) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704738771093) (lf 1130522266074546232) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577798329) (lf 114362363281476) (lf 16577798329) (lf 16577798329))) (node (node (lf 117108525670533) (lf 963869287243235380) (lf 117108525670533) (lf 117108525670533)) (node (lf 7986421783) (lf 738675560167014408) (lf 7986421783) (lf 7986421783)) (node (lf 1810635) (lf 81372987424776) (lf 1810635) (lf 1810635)) (node (lf 3490073) (lf 140750642249776) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 990878240020267148) (lf 7896161305839299887120) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 680003) (lf 936833944576983060) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1153003977508569102) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 954870333050617872) (lf 1155085) (lf 1155085)) (node (lf 1044936279962468516) (lf 6641602571436743295004) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5436432455) (lf 1130512369127571492) (lf 5436432455) (lf 5436432455)) (node (lf 17248919761) (lf 972859988790083606) (lf 17248919761) (lf 17248919761))) (node (node (lf 10035389073414974177288) (lf 954849988058832926) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 26941189365777) (lf 1008911880922333248) (lf 26941189365777) (lf 26941189365777)) (node (lf 12618104419557713788998) (lf 1062957274601717828) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1153056760108089528) (lf 134154378182736) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 2080563219) (lf 1008911880586788928) (lf 2080563219) (lf 2080563219)) (node (lf 12953526453) (lf 1062934733338279944) (lf 12953526453) (lf 12953526453)) (node (lf 6510321693) (lf 108860778528776) (lf 6510321693) (lf 6510321693)) (node (lf 3260709) (lf 8560181064089500958776) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074183301) (lf 3195245) (lf 11074183301) (lf 11074183301)) (node (lf 319523) (lf 7084261376612771282968) (lf 319523) (lf 319523)) (node (lf 1035945575395639430) (lf 1130517865746268182) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 1153030365788028942) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537246859) (lf 774702703288090648) (lf 10537246859) (lf 10537246859)) (node (lf 8633859947400709554314) (lf 8265006121918684200988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510223377) (lf 1130511269750145062) (lf 6510223377) (lf 6510223377)) (node (lf 16309182643) (lf 114360215797796) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659219) (lf 116561320149076) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864371) (lf 7896161321232462676012) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002144061571222) (lf 1130534361642156102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248821441) (lf 17181818990) (lf 17248821441) (lf 17248821441))) (node (node (lf 963857191810515078) (lf 6420151563962208682000) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564851) (lf 891797947766325260) (lf 1564851) (lf 1564851)) (node (lf 1585320401323098192) (lf 7969876220142187741192) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3391797) (lf 8781623064364780814404) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (node (lf 125906229469349) (lf 8264916047727113371672) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973254153) (lf 13153894427) (lf 5973254153) (lf 5973254153)) (node (lf 1908905) (lf 127553281785876) (lf 1908905) (lf 1908905))) (node (node (lf 25840603766799) (lf 1008889885857701912) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915460010125) (lf 8264916051025648255006) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327403610195) (lf 138001863180336) (lf 64327403610195) (lf 64327403610195)) (node (lf 1103514964915290292) (lf 13288128560) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46731190509573) (lf 1008900880973791267) (lf 46731190509573) (lf 46731190509573)) (node (lf 101716973625493) (lf 7896161325630509187124) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384981) (lf 1130533263338471512) (lf 14564384981) (lf 14564384981)) (node (lf 3211529) (lf 8560262117887677497380) (lf 3211529) (lf 3211529))) (node (node (lf 10330573028832560971784) (lf 6346391609265000529936) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4094074925) (lf 747682759824424974) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214430691536) (lf 78074720927756) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3473729) (lf 9002983999846767853648) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 1286299) (lf 6641611572038928285712) (lf 1286299) (lf 1286299)) (node (lf 175926223011888) (lf 9932333076) (lf 175926223011888) (lf 175926223011888)) (node (lf 7047258149) (lf 7674674273965792755724) (lf 7047258149) (lf 7047258149))) (node (node (lf 684626317392527492) (lf 107213659176976) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035923583015338118) (lf 7084261378811794538524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15906513093) (lf 16846340214) (lf 15906513093) (lf 15906513093)) (node (lf 909359) (lf 118757322850326) (lf 909359) (lf 909359))) (node (node (lf 1187857) (lf 1008892084880957468) (lf 1187857) (lf 1187857)) (node (lf 11142328842871013457934) (lf 1008900885806055468) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 9003002018649834406084) (lf 1130537659237564472) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248985273) (lf 134153572876356) (lf 17248985273) (lf 17248985273))) (node (node (lf 7822122132367603810436) (lf 1008905283517022260) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7986274327) (lf 137997836484616) (lf 7986274327) (lf 7986274327)) (node (lf 1827019) (lf 1153002877594271752) (lf 1827019) (lf 1827019)) (node (lf 3473693) (lf 972891874627551280) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 1302559) (lf 756690509505986584) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 1130538756333289492) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 107761669537806) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944059559941) (lf 963877532305375248) (lf 15944059559941) (lf 15944059559941)) (node (lf 1044936279962452104) (lf 8264916049926136627228) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5436399631) (lf 1062939682415673380) (lf 5436399631) (lf 5436399631)) (node (lf 140753462198480) (lf 7674728322658879438870) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 79724190736521) (lf 963877533244899358) (lf 79724190736521) (lf 79724190736521)) (node (lf 1369121227842879504) (lf 6641611587432091074604) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12618104419007622332438) (lf 1130537660042870852) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 208914994790460) (lf 129756868477016) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 87421443301523) (lf 963886881576763476) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288604825) (lf 1130537656016338952) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101305045) (lf 134149546344456) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 1153035866164822072) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 1368227) (lf 774711505085366296) (lf 1368227) (lf 1368227)) (node (lf 7047012421) (lf 1130531059885998102) (lf 7047012421) (lf 7047012421)) (node (lf 16040911015) (lf 82473304375316) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940485) (lf 878297595049787416) (lf 9731940485) (lf 9731940485)) (node (lf 59926672416811) (lf 774711505488019486) (lf 59926672416811) (lf 59926672416811)) (node (lf 1712273) (lf 1130517866820010022) (lf 1712273) (lf 1712273)) (node (lf 7852679221) (lf 17181212708) (lf 7852679221) (lf 7852679221))) (node (node (lf 1220629) (lf 783720904101576748) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 7822230230848925761582) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777753) (lf 1130522267685158992) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 6789149506826970382372) (lf 3219847) (lf 3219847))) (node (node (lf 48929945346069) (lf 7895891089861657165840) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466539) (lf 972862741059141644) (lf 1466539) (lf 1466539)) (node (lf 123710025179345) (lf 7969885227341442498568) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424567) (lf 7969930297422576746566) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 6641602578041397330052) (lf 7895990173451506008088) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047094281) (lf 13288824902) (lf 7047094281) (lf 7047094281)) (node (lf 16040943819) (lf 17181081620) (lf 16040943819) (lf 16040943819))) (node (node (lf 2080497671) (lf 878288799225069596) (lf 2080497671) (lf 2080497671)) (node (lf 1062952877763674276) (lf 7895990176750040891422) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327403610133) (lf 138002668585008) (lf 64327403610133) (lf 64327403610133)) (node (lf 974951) (lf 15838576688) (lf 974951) (lf 974951))) (node (node (lf 99516071190675) (lf 810743593928343587) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 8265096213702441074752) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272277) (lf 1062977065811017832) (lf 15101272277) (lf 15101272277)) (node (lf 3244301) (lf 9002839861568947552294) (lf 3244301) (lf 3244301))) (node (node (lf 119307280507017) (lf 7822131135164449013776) (lf 119307280507017) (lf 119307280507017)) (node (lf 499757) (lf 882790748645785614) (lf 499757) (lf 499757)) (node (lf 1892581) (lf 9395634188) (lf 1892581) (lf 1892581)) (node (lf 3178821) (lf 1153052360450097232) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 1286173) (lf 8264925050528321617936) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151800) (lf 747682760227078164) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 8707754992490189996044) (lf 7852564549) (lf 7852564549))) (node (node (lf 756688309946753156) (lf 783715955024183312) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 101716168335497) (lf 774711505353801756) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906611397) (lf 747687708499165220) (lf 15906611397) (lf 15906611397)) (node (lf 16040960233) (lf 17181098006) (lf 16040960233) (lf 16040960233))) (node (node (lf 26939175854089) (lf 774708756708950046) (lf 26939175854089) (lf 26939175854089)) (node (lf 131403384938639) (lf 963865989043896366) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002017000365523092) (lf 891820488761327684) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248887001) (lf 118760544075846) (lf 17248887001) (lf 17248887001))) (node (node (lf 7822230220957885309060) (lf 954868685058244672) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1396180759429300246) (lf 891797947497889800) (lf 1396180759429300246) (lf 1396180759429300246)) (node (lf 2056403) (lf 7674521149379438624776) (lf 2056403) (lf 2056403)) (node (lf 3408159) (lf 1062968266563715120) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630814725) (lf 3260771) (lf 4630814725) (lf 4630814725)) (node (lf 105014031999119) (lf 7084252369413516525592) (lf 105014031999119) (lf 105014031999119)) (node (lf 14295801989) (lf 738675561106538518) (lf 14295801989) (lf 14295801989)) (node (lf 7047274567) (lf 127552879132686) (lf 7047274567) (lf 7047274567))) (node (node (lf 80999653353768227677749252) (lf 734172511369134104) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7181033515) (lf 7895990175650529263644) (lf 7181033515) (lf 7181033515)) (node (lf 1504262754050588742) (lf 1130537657895387172) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 7986913395) (lf 8560226081394077073430) (lf 7986913395) (lf 7986913395))) (node (node (lf 936828446616682632) (lf 94569275613228) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3557187603) (lf 8264925065921484406828) (lf 3557187603) (lf 3557187603)) (node (lf 119311441649815) (lf 1130517868967493702) (lf 119311441649815) (lf 119311441649815)) (node (lf 25636552814) (lf 130857453863016) (lf 25636552814) (lf 25636552814))) (node (node (lf 118207768879239) (lf 1008922877850550356) (lf 118207768879239) (lf 118207768879239)) (node (lf 864792845361676440) (lf 10403020812) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14832803997) (lf 7969741112153366380552) (lf 14832803997) (lf 14832803997)) (node (lf 3326251) (lf 7674737355146901635140) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4764803079) (lf 3277173) (lf 4764803079) (lf 4764803079)) (node (lf 10773132750418740527108) (lf 954855490180513816) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436399625) (lf 11006148635) (lf 5436399625) (lf 5436399625)) (node (lf 1908841) (lf 9002686729286012026900) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049477) (lf 864780748853870616) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 954855490583167006) (lf 26941055082509) (lf 26941055082509)) (node (lf 102158438002440724053245970) (lf 1062940781927301158) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724904574675183108148) (lf 108862791794726) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 29139004465171) (lf 878300894926897196) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593337380) (lf 7896071250339426730030) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510288983) (lf 1071971070926241872) (lf 6510288983) (lf 6510288983)) (node (lf 3326211) (lf 891802890870849572) (lf 3326211) (lf 3326211))) (node (node (lf 31337759285257) (lf 6346382602065745772560) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056363) (lf 1062934733606715404) (lf 2056363) (lf 2056363)) (node (lf 141302345474265) (lf 8560226073697495678984) (lf 141302345474265) (lf 141302345474265)) (node (lf 3391803) (lf 1153040265150922822) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8412526040113556504708) (lf 7896017195049270280216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101532535098593280008) (lf 16846028880) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 7315742765) (lf 9076545763175022510100) (lf 7315742765) (lf 7315742765))) (node (node (lf 96216999387275) (lf 783715955829489692) (lf 96216999387275) (lf 96216999387275)) (node (lf 1062952877763625100) (lf 7896017198347805163550) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726248130400632852) (lf 129752774836272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805928259798) (lf 108863999754296) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 117110136283283) (lf 1008901984982138926) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 698134917183275016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008925627905638552) (lf 1099005862830047336) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3457297) (lf 1153030367398641702) (lf 3457297) (lf 3457297))) (node (node (lf 119309428007061) (lf 783718703803252752) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559197) (lf 936833944174329870) (lf 12953559197) (lf 12953559197)) (node (lf 1876131) (lf 127552744914956) (lf 1876131) (lf 1876131)) (node (lf 3457353) (lf 9076870059731589120088) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p35195 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x458e1a58172a2c3415c208451380fa420a283c5130a0d457e03c829690d7093c435515d8c8244ba054c0a90b4d456e03b9084a29307ec8a4515990c2021289bc545226d44ee03d913aa2af16f428d51558c9e113621980710899213e433884ea2a7011c31490db0af6026a8a8c61f09f21b7a3bdc8650ef5453e171861b227945363da8336a29707f48a4c0430135451e31491318a1a44c23eec8770fba0f0a897c24f225d45160fe8043012d41f612b907ca28707c404d45218086025228ec51d0b1a1482220c431088145062df822e8f8f16742cb854a8f6b1f1c3da513f87920c8a1b6c36d06ca0f8a89ec6710d0544ee327844ea27318043018028a26f15042d3483b90ce20ec2fa513584ae0a52898c431226144ce3c9879ea263014422050b78ca242da897c307050d212e18081148f7b212c3de512d8b2e128a302c6530dfe181434e486b86120a1a2a9c43310d515462a885950aa5426603e9098a25715c4894c4e10a9d449e319850b21b540ee218903a90971f9c42586609c1700c40168e0a8ee320a43b8512583ee01b404d50cb849a432a891c011001a0712224c43308914486155809ca23f01dc226438384da064c1bfc383078e0dfa11dc2110e86408c11d507d80fa41f288ec1bd0b8e153a88dc1850b7e146a88cc53d089107361f683f7168107260e6801903913d4e7a98ed706b639da6d3cd8f1b6e0d6c6d3511784aa012c13b5115829e0652821c01f019e410a889c2bb062d444631b827e8a0f141c2d3510f814e039a0e3c14f038d40ce819831684c7093401b82e504c544361dc910b8e96027a884c69d0d69441e053810ea20b029c085510382fa43d214bc2570cb60a5a880c74d0bd943fe1dc809e8bdf0f4421045ed8bde162c2f650fd91021f961e187f50fc943ee27485c70a9543e61ce90f790f61f5e43187d6a1eb16fc8074233842e08ca879c3b9083543c62e285e6a1df138c368485b908e219c42d50ed814e0432875c259058a00a280fd01f076e0652874c4090835217e00d860c90af215c42f50e787960f7417a50e580a2065a871c2570cae1832430c1310ed91eae3d588670edd1f2e43087ca8f8f21943e350e188ee11745d04c359a2e0d5461a50df89f64376437880f90c6203a86dc43110d7011c22046cb8c1a1ccc36585a68ec721ac3b190d9905a174286bc3eb082943561f68736a1a7093413150d180da025a867c2af056e0a2404b50cd8eee1eb2865c3550c2e00ec13250c9858602ac08550c7829e065a862c1bd0b8e092a3abc7570ba1430e10881a70475430610880f9047942fe1f685ad217b174c3abc417084b20cc41a87f0848f086412344238eca1e820cfc20f0ba213dc1114199833200440cf437184aa011431a8371054a09f204fc425078a108a04ec09f001a02723aac00b0eae1d52228c07b08a142ee2e990b98e8a1e3643a882a8a93218c3c644518866152432c8450a16f095c15082948a23185c131444f8866113a282c5050a22169a85ac5bd095142ce375872ca1630fb420b50af829e072a225c433089542b6218825500a600a2607c4e10b4d1e164338784981b303c60685a6a157211c854c8670f55429e1d18a5a889714fc22547b38c9e428a227c53f089d1d863b087b2815b087405650a58866112a851c4330899428632a909f8cba0c9284cc43321310da61b486350d921bba847c3c906511e76847879ca13b1a44194509b86360f8a81bc4c10ece1e8a402d0371009426632e844ca12f196c14a509584ae0a5a849c14f038942462028230a11f21dc415508d831e05f4014508b82f20624014508985860ca2118c5bf0461421e2de8518a10b10cc2285083886619742285079842e41e2840c2570cba0a5a83fc3ff084141de270851e8eef21843bb4851842e41da400c87710011fe60b987f90f0f215c3c347d390c221423b5c76b0fa541f632e8294902721dc409507b8f2620b23b3c76710091f0643687c0903740a44164817906a206a3b2c765102d1f6640d88350fb141e62e0907787fe08ca3fdc7fb10521ec283ac3fd20b5404e2e09012a0e71f444318794a0e3086410e810ca03317d480c884ca0df1f44431886ea0db0b0c192506ba02221c2834c0af0cfa416a833c193087e1482832c87510d1418e1fe841aa0c30eb480e505f81c208ca82ec25904b60f8a82dc2c305f541668238414a0af1fac3c9c86d0f251e0682384128ed31da43c0505584ce100417a4249821209223e7c86d0f9d414e21a84370b4d414626e8532a09f038c13882fca09b055c369851aa0970b0c20083e2a093083c2da8222a08f40a43f550458806060c8075043846608bc201819aa0830cf41ce503f8b6a1ce281ec18b041940ee3198440a0731ea4098c8650f69044e05781308223044400b81129073220420987f38ed61fca3a9c753107217d2819d0330e8940de42c887ca06b0c5c819c87d0f8721643e15031829e00a2817c0e305f540b610c8248a057138428d502990da21aa813c7e9204b21dc3ce502390fe1e9641a87a490eb21dc43a5021815e0bea80fc3ab203b0fec20d501b88020bda80cc8651071405e20b901590ea21dc3f45013842e03942028232a0231da43cc477d8f2621b43be4231842e0614118500f842e08c2806c20f0b5e0fac111500b842208ea804c4870945401e33d83dd0b4d) (ReplayFast.packedGroup 6 0x1a443a2529b901e13fa94cc75d10454a5e34686870c194a562bb9278a5271d2c91d529187e61b7439c4817902e14ca947c26706860de2937c40501b208b40ba8181010e024c875926e81ab110c2a540c981aa0322946c57d24f14a2e13383788193032401452898b2e12a2943c48909521294942c62f08814a0e3f1887090231e0439c476b8ed62042940d0470e7549fe3ec839ca4fb146c93dc59d095143de1ce90f70e8549e63a4925ea4ef03740a352758316146a837c3f320de1ce2939c4e502a949c63cd8810a4df036411682fb05ea0604318827ca4db060c1be526b84ce0dea934c3fd2465499e270854ca4cb1b4c1be52638e96495a930c3bb1085497e26c85eca4bb055c1bf525b83160df292cc08b056d495e1dd809ea4ab01ac08a52538e961082928c8710fce173290ec2a52439493e34780dd05f5493607c8238a4971f0c18a52358df20cf491a5229881a48a2924c743204608f2923c6590891491634b8744a487058c111506fa0de0d82920c745100a130a91fc3d705ed48f60c8900ea4770ebc04f52398fc621fa27dc80f09f548de2e185730bd148d687e8746a4671024210523188120ca229ac4450a6948be22286f90ab61374297522d8df21d0a915c33d0fb915b62e1856ca44f15dc9135229820a2162913c5b70bd115b62b685e8a44b1d3487f5223820a0ca2910c6510521487e90a81e6a43b011404d4817902e21fa90dc659089948663788742a42f036411952158f261e2a909c04f04ed48462dd8850a41f01ec852520d8efe1e8a905c62323b148263159207808a09ea902c059023e0212818c0732061480e3248286a33301d48cc47bf862e1f0c3df520180ee45ba420c075108147fe025827aa3fb0d5412f51ef8c6e47ba8fdc62106b602143d58264a3d7013c8f551f98b8e40b2364c6c9069147de40a852ea3eb185c8ec51f38fd610528f8c679059d420e29f9082a3df014c22045398a7614e42d347878f0e099228ac0510a2947b614e91ba90d7191c43551eb854e18ac8f4c36f04f9479e03e87b2a3c30d5c8f051e580f61eca8f1c64f223d47863108264a3bf121c33d47878f0e05ca8eec65d0525476e037809aa1a307dc86851d9806e0b7c86951d7807a0d5413251d58a7e45e28e9c80f1011474631a827ca39f162c2a751cd8bee428a8e5c40120b5472606e84a6a38f06e40aa51c5a2de1ad28e1c06d03ea026a8e0c06f237546fe315827aa37b45bc3d986b4a377194489a51b98c6e09f28dbc1a30ea146d619689cca3670ff420d91b187a20bea8d7c63704f546b603681f5012946ae0228276a35301c404c51a7a196469685488470cc11e1e3c387aea347011c04c51a18306467e20184ad8b82403a253c4a70b1e12b28cec01f0395466e34786b4a3330c7c8cbc65721290bfe0a782ff038d210618f8840a32b17443f0882ca3270b2c306519182aa00a28c5c1fd2315463e2058420a31b1bac28b518b89da065a8c4c7932019461e1e48232a30b102420f518382fe05528c0c3ff201d45fe1a18154a2fb0a8c0378098a2f71704117503b8b7a38c628c859d0949219e4338e308eab052c01a80a10ea9219e8bc88671d9d145628a903aa2f301c4852515d80e220f2857c4cb1411419e24480aca0bf32b465785a69d4b0e2c1c68ea4a0831d743dd500780c6457243bc641050d21b632a9084869b0b541a6875a8d8f1cc4363872e90cf12dc76648658c7a216e35f866110b61b7a431c0c7005121662e2902c90871d3404f48418cae0a4a41fc6110cc1002e3c3800a907b193c842419f8b5e067a41ac735200d20ce03c90ae905301648ae4511849a1442413c5bd20cd088e1078222847b084411e48258b82417a130c24d04c1097e126825e84cb09341324225841e0892113c20f044d08861078220887710a421d47f58746410211cc21104710a1e12782868493103412447db8fea1f6a3d3c7f50f4d1e6e3fa879a8f071fd43c147e3906a1f8a3f3c83510651e3e41a878e85831f9c160475f8fce1d7a3bcc7e70ef11f7e41487de8ebb20a43ae47ff90b21ffa3bfc8590efd1f4643187d08fc321b43f0475b90da1d6a403c877100d1f5643b87d48eeb219c3ba475190ca1d422fac8430be9208e42085f4904320fc2fa481f907a17d22c4c8270b1120264118588900f207c2c447e3904a16223f0c8210b11137e40484de8fbf201c26f43c38fc60f0a3dfc7e107851d6e3ef83c285831efc160400b8eb6002a3acc75900151d463a8800a8ebb1d74005475f8ebe002a8a0c217228144861009120a23f10cc88f511184aa4442877c73321dd098e30e8262a18b086486250638812418a225c07b0895113e03d844e82ab086c0aa46d18e661b42167c259059d0a4e12b82928523095c148422d842e08b2117c217045d08d610b823484ff095413f427d84aa09f213cc25504f109ee12a827a851f095c147467b8e6a19ea1a4c25b069109de12a8276848b0864122424b8432092a121c219048540fe1fc903ea2ef01e484b50b780f242da840c07d210145d60db802885ff03f401442f985f20f2417f516b8b120f0c8b58824a2e7065400f80e6a2e301c48b7c655214545b60a881ca8f331e641e1916b906a1f8a8b4c06f052b095c32b8294a2cf003c08750438b82410a84bc257212d446632c9118a2cb20b4406c86d1019)) (q (ReplayFast.packedGroup 6 0x2dfc5d98b8f17460b7c8fa81290f5a1f2c5ef833717060c040a3810a9727086c10e847908e211dc232914f1a4635545e98e0b1abe3b3c69e843105be47d43d687b10f961dc419b830919aa095c8418029189a014402d8c2e970f31a405f8b87174e11c42328b93092e2f2a5c9cb93191e427c24b8ca917ee0b7c8fa8d2f17bd2e4e2d2859b0b26168482f8b931a992e9e5c38c6916fe2ecc5c78b938c76185c8d291f4970f086c10e90ad1a762e6c22b846d173e2e9c21991190896428c5dc8b870cba0e5c5c94d3b843a086c85680bf08e21abc69d509f87ba0f4c10e8219022a427c88f53138b4a086c2c9821d215a12928a7c12b024a2f4a89cc14720e135de028911499ff19d48714ce38436087489c4cdf897a2fca5d7cbaf19e1331e35680be996f1d842fa4baf99ea12dc5f947ab8f56021205fcc69017e322a02dc05b03a602124adc0a10236030205fc95b017e2e2c2c985a5196d186e63b8457190d02fe5df861b12b62ebc663805f017e11946038ca306020c7c66d8649050e1edc22c90a91a56098c0298cb2817f017c215812505c600ac050846508b234ac0298051196630cc12682630f521eb43d887510eee1dc405f81590109331e8b7812505c6351466387b70f920cdc1808ca317f6401c8cb8cd0998f169410d859b0b26168410e90a904c6417c85684711a3d306e60d8d3d08ea350260dc45f08c635525d7c61b0d4e16942c984a88c370f741e98cc706520c044ad821d0432306c66f802b19c633fc5bf8047008a2f2c5d78bc10c360cdc8698d2fa1521f2267fc2e3066e1f2442790a9229e098c67f8053008e2e3a67fcb9b008a32a2671c5a50b2632dc5d94c1b87ba0f4c663832506520c044ad802b1a5e2ebc60d861d21a61eb43e5833707ba0f4c989832899bf045c0864cbb8cba447a60dc02b0b4a166c2c985a1175e2f0465d812519be0cdc3e487cd109e1dc48a78ca900a2306c67f808500be338a67fc21b043207440e981c5187d331e6978cc718c1338e88f905e99bf19743288cad08ca32ca663ccc71a5e323c5d782630f5a1f2c5ef821d043204545f54cc7998e256c6978c8f175e00ac5e08b7f0c3a434c3d4813119be2f1402e886a99bf337c5ed86512129337e2329081179d331e2c985a512b632de02384aa97bf0c2c08d8336979305643ae47b58ca20a4a323c3090c8e017419b87b5050d256e697895a975f32dc98a8bde92b72f245d783cb07ba0bec2d2821b07a6164c10e84ab086200a412b832519462fbc4ad8cb719be2f7a65bc2df05c632da5f7cbef06160c1c6714bef8b4a166c2c985a117de0c246064ca3843a086408a4bc9975e0f2c1ee82fb0b4a086c1e98593043a086467f8bc91a02328c17284ab086200a412b8325198e256c189811517e52ebe1e583dd05f6169410d8593043a08645d78cff179234bc65182e5095610c401482570c06247c66390a304c633c43d4864900d204c41438301022a03e45f94d2f8b4a086c2c9821d1a5d3526666830717ed337e5e28bbd17820c1c170895a975f2ebc2d2821b0b26087466f82e105c62f04697d0ad0955337e2d2859309560f2c1ee82fb043a086c2188029215a2ebc98c85a507a6164c2548d49127e337c5e286a70562302c9818d2f1779352610e821b215a3182697c30712b5337e10e821b086200a449f8219123e42b41e9861d04c61eb485487d3108e1a9c1588c0b2606256c07c8683180e17c62f88660981704e48384bafa632169410d8593043a2f7c66f8baf005209543018cb7214635242548c0b0f6e42a48fa93169817087410c864900d2302a5d7c3cb07ba0bec98c8cdf17be087410c8431086634bc6a480390c9201a45d78cb705be188c869931d0f512ebe2198d49086234bc2fe827b263635dc1548459175d4c760988c0ba25e0a1c4258c0aa63710cc6a4843108ae34ba98cc5a50436164c10e8257005210c425553178d4e35da4adc21b043a256c4ab8028a62b0b845e05313822e41c2988c1a904714c3e0c583b104114c3634d90a2a6170ef43378209009e0ada342c6850d161832984c5ad20b21cea983c399082a4c163eb87ec8cef1cd433b85a6a607096412b8322a60316bc92152ff8382070c01452fd841e16bc3f052fb86ee0caa97cc2c906514bce15d80f325e54bde2e381bd04894bd62e381bd048d4bce19792f18d2e40ca977c5af25bd4bb62d792df20f61742975c4cf25d316bc96f907b0ba54b9e07884cf047a1e742ea47838f0620da972c0e104694b8e11e92e18f3a1742962c57125894b7e1fa80bb04494b767e38ddf08b23f6296dc0af01d2050a96cc597095212940289284a5af02240a252d58ae649e2969c5c30ae6179a968c4dd0aba13fa967c5770bd94b360498146a597135c253432b8c6a09fa193c32b07a20c9a964c18522814ace20192b2a58f137440352c5830a1462961c5bb20894b0643d8742862f1a5c18b52bfa02a1d0a95ec0db045d4aee3a485e8a06b1a5c81a8746a57305d495bc4e902a94ab637c92aca56b01d4147529ba53621ba959c18304594ac6318827aa4cb055c93252af88124182956c1b50e8e408c11c509d81d24272954d2a9062d4aae1d7841e84f318c413c52a98f4a1f122b6c5b70ad943d61ff90f4a54f036c83c52a587820b4c1af52a38dba41ba950c093077a4a7e33782b6a53b) (q (ReplayFast.packedGroup 6 0x2f3c4148c8b07960f64037806b10be015c6688d3d17f6401c18381230f721f2c2aa83370c5e449c86d84a105a22e3c286827b04fe0a941be405780d62fac414831310be01bc03680570856322c22b845d1a463354626862f21b6128412790070a1a2f4c3db8755185d217e0358bae86270c4c5d58c8a90530c4c6434771981633d23b6c0fb17151a8e05f83dd0796282c4ff82a905e9169601f862321a5164e6788d0100d6337a10ec217043a1a3c07340fb81f60c4e64586ab19350a4e00e885e84bf188c8eb41ff83fe27440b289e283ff05c40b589c681f7322c07d8c8708ee11c424e84a11a4503ee64580fb04be07fc6a2425f88ca11dc69e8471092e347a0ffc1ff08be35620ffc46508b2125c69540fb817e01640408c8b00fa01dc07d82b103fe05042d2859283ff020402c807d01f60ac41e9807707ba0c8c64586a3092e07fc66d8471199907fe0ff8d7b08e234ca0ffd0e70eda0c4c587877104be11c414940fb80b201dc03e807b00ae02fc0408c8b174e0ad407d849703fe1dc6676847119f507fe6458497170e1db45cd8471177e333462381ff1052309c3dd877100b52e6e3b68b8717b6315466d8ba31a5602842378c1a8edb301c2388bf681f7020402c807d174e0ad403b807b00ae003405f8c0d01f6301c23b8bfe81f702046458c2b08ee2e6c23c8c4d17a633549428d55005a0284183850d01f630bc3b6805a98572f6c62a8cdb1746356401680a108ea306e07d8d6b0eda07fc02d8c32981b33ec23b8cf4974f016403b80bf01022e9c67d8c1b028230342c94c1b991611c424b8cec974f01641e9807707ba01f419180bf010230345f78ba6981b16946454c0b99aa0c1c5ff4bf390ae1b7a5f6d07117c704dc02c4bcf801a010402c47878c420d6c3c34bcb8e4a0df23bdc13b008202622f9c36f0a3503ee127877b02620a1c07d85f3035e1d425e2c5b507f21cea5e0d02708292efe23884791a4d2ef603e91dc97671fac2084b938ac606a462845a58d42326a2c9c21913da16941ee859b07a6164c2d0832913fe03e45f98bff181a2fbc25a807d17f5186e8fa8d2f066d05ce1838b0e818b0c248a6886a8017002c0b940bf80b231a45df811b024a2fac0358b8a80b302fc02c80c5092e186c10d821d1726095402282a9005210cc5d5c49717652e4e05f80c5092e31c46348059018a2efc01c8c6105be482c3d6877712b6302c5f54b7f97262dfc22b846d1a812e4e68f8d2b08c2349a5bfcbab1a89186e5c980c500b231a41ee83cb0c36095417a893f04be2dfc16f8c0b04ae2f141e99303177a0c1c4a14b7f8c0609548518bca8c3701645e08b9316fe31a45e78bbf18e20b7c8fa87ad0f96186c8b7909f191e2f7c5f54bcf808a31825e0c21d04362f040144bcb88ae32b25e0c43316fe2ece30d8c70975711546b54b93990e2dfe66380c48aab11742348d1e818b0164062825716fd0a4e5ed82df1965097e12f8bca818b0a4c2aa8293018a480463b4b8f8b4a166c2c985a1179e0b7c82f4293818a4c4c63e805918d202fc1498b8f17de1a7c5c9803705be2e8c8fa87ad0eee2eac2348d489757256c5fd804710952e8e603830719b52e4e64f830717d92e3e634829307a60f7419180c507964c4c17a8b8f0c06255c16f90a319592e3e02c8b7f9c16086c10e8431008e00a2149c0c500b22f3c149884b99c6428a149c5a50b26011c25240c5818a31f425b8bea818b03141e583dd26260bd463e805918d202fc2d285930526155465184a504360874023802907960f6422e845b250a32cc6b5850b0a1a0b7c6bf8c3307020d6c4ae455587ba0f4c5c74293888611745ed869f16fd097e16f8ca8818b16942c98431094901661ee83d3043a08645c98d3b018a34f412f8d5f00b20c9408a84bd17fd01665c980c5174634ec69e805f109631a48a78bd300b22eac1ee821b0796087412b829305ea3b3c16f855505422ecc5f1802908622f025f1c051178311646914bb39a1630bc5e087ab8f5647f22aacecf05be34f42cd85a1176642dc84b8555189a359c2968b1497673b3c16f83cb07b2342c60d87191ac60dec5cfc35716210a4e5c980591a762eac328825f07ba0f4c14e829322720ca25bfcbe3179d212e10d821d16fe42b45c347cd8eea0302062c0c51a762e7c12f84b51765097e05f8059172634ec34f8baa818b02fc6348059172634ec5d585a50436166c2c985a1043a453c22f846b18362f3c68f9147215a30ac82f82df018a097c34f8d4c84bf087410c8bdf066e212c5fd40c5805a1f243e6877521521dc406080c504be00140b1808497c712d45f14e0b8b4a164c2524bab9756356422f8d449a7701643d98c8699471a7c05f4bc1985e077c6854bb980ba45644354ba7827a27fa5c9c059198e321a0ffc21b042e013c1b781ff03292e3e1928ca2970f00b40198bca970743340604b7f806200b45e0489b809e4bea02cc0bf170e1a8c5c38c69043608745cd90ad00b22dfc5c78ba305be00dc8fa845d0f5a2e7c3bb920112b62e0a02cc3cb07ba087410d8b9b215a0bd45c38c69043211e423b8465229e35545e98e0b1d9e34f412682df23ea480443687a90f6205045ff853f0ee2226c4f780a100b231348db9204970f086c10e8b87172642b45cdcb9b08e211dc6914b9b974611a45cd4b93970e31a410e82191726) (ReplayFast.packedGroup 6 0x1e4c3f4902507da49d40ab9049260549d619890b10fd640a41f687e9204a4c2439c86d324ea4c7443a8117266215d498a5175837645d298cc3ed1582028c20b8d3d0236099c99a93190cde1a8c15b879b03fa21cc8a7872ca65f46841f6932f1582028c20b8d3d04ce4c6433782b7266a055c0fe90490e5a1e6c439914ea66b099c200837926671a3c3b840a38b6a100416887eb25521e4c81486a3207e1cec051861925894cbe1f6833121621fac3c99029265e055c0c5904915a616c48a7873b0cfa1d54555532f866242c43f590290fd221d420083ed022e4c748a7927506fa0f3c9979331a45a2cd2997d0c5037a15d4104932d80d6026298ec40104ce4c72995c0e504594ca654e80ef15814c9e68590488b0b4c8422285850a6d4c9666a8b52a6472bbc66a8a9ca4e706dc9395321899a1114260531f8d1e1aca089c4cd02254c761bc837f0ee21b4c33e8736a637409c80553198cde099c98b9259052d4c5e3378267055d4c56106820700da0262989c57109c2446a984c5b5260708f454e52fb815e42d2972c5b50e754b1633982c110aa1a0a954c7eb0fd2083c5f5833b0fb90c3e1e0830f07354a96814873aa097086c1a1904aa52316d41fc926d0445475e08491d6a4eb09c40c3837e9d833e0c760838b1f6d49be0c692e4a4db41ac81f526ba05a029c6a4526582f6063401452439a16335291fcc030a3948f6813823ca42f4bfc12352098da6453c39b867d1a45480e85887e9204a43028fec0af0d450f761eb83c907ba420a8fdca8d036a29528eec3d707920dea8ebc107005146de0bb8028a35f0d14368519386f60df4027827aa2b325c44ba860c8f1f1e3c3f85153874e29ba8a7c6d30dd61ce481f85b115a545361a18028a2731004825905d068a1832866c79f219a2b3a897d2a9218144661c88238a2230fdc2da8cd520d61cea873c7eb219b1e4c66a50c98da60e0285bc28902120c9a606c5c108063034412900f049231a4856c17b0051427e1998b16a12f1da43f85043864a410c1945083a0ba464c1f1507181e22e1a82fc33106662cfa821c0752269382e82b84189aff432488290549af7049c6fb4d6b814e41526b3c34507c5358e077823c85fb0bf41c04d5f858e18326acc27305f135565e090c29a9b0b140874d49848e40b4039810e9a8b409c2084d41908e42a41304d3d86622c8269dc06f051d34ce0c882349a5f0cc48584bed8b7e2fb2695c2c723bd349e3f984149a47101407282fa9a3f03c411e4d0b8f2634063f5841699f721cc3f9841699eb06841034cf188063032676c1b52015338e0c5851c99bf0e9c7754cdb84de0ada66ac5b525bd0bf61eb82fc99a317dc37f4ccd99461aca663c6530dfd32ce201900e995b10041398ca985860bda651c6990d361832647cbab24dd322e01d91fa990f0fb49844c8387de4a92634c00f208503ee31080fa98c313849624c5582064b5a02dc02f00b53146201926c989b0fc49214c47807647f2619c063225d1f7e21787de89bf10bc26f42c184a20b02425c57b10951a8e1fc86a2985f01c43bd4c2b80d2480a613c5b12521306e2029216981b16fc91e4c0b88162162412c2171049092610c8248980f0ffc11842f38c620bca601c053235d2ffe154920897f7014c8884befa04a21d45f74bf788164bd25f7c74320161bc40d0854e8af317142bc85e897db403c11980a721192fae1fc85b50f2640a41119265207d2f8e2d8816507f2088a5edc4a3094e1674057851f02ae08825ecc5b909a617925ebc3e9066610425e9d02510ea2f3e8058bbf871e1d0a5d7cba70c1a1ccc1a2904a975703649594ba785161a6c8364ba3905617425cdc0db2591164e3378592972716bc2e84b8f97b22f5c2d34b87847a4834099400b814200d40054b7f8352402a43bc5c50e9e17aa42fc5d10f1b1e343a1484b8b161654414c6eb24e91dc61eb83c704ce0bda3b6c401247e0dea3aac4010766099c91f926a8d4716d411245a187a20f1434782fa8b371704119459381b2101413383b320aa0adc1eb8089011e0de40bd90ea893f01bc04b42f380960bcc13f44918922127c2d3455580ba21da1ecc06f0546454a132c4d722f90876036814f03e2072a07dc35b04c902fe03981ce80af03ec02b8b8a80b30edc1564057817e015c0358be280af015c645805900e20874645805700b201c41ec8d411806349c24b84b71aa90f666458057017e0164037808900da01c41ec849707950f662cd85a100ae15341e983dd06460f6469e8771189a149c58f43d99916116c2398bfb1a8a1a7c25c8d4c80b32f3c02c8ce3093a128485183d91a8234f42338d1e87b30f64693845b1a450f6622a84531aa90f2e638821d9906115463b40bf80ae322c1ee83d3043a016405f807100de01ac19183cb07b2164c2aa8cfa8b27015c10e8059017e0f4c03783dd00d60c8c1ec83cb00e2322c5d1855596fe125c3b8845d08e635021ecc0710b361684036854d043227fc50e89f101162e4c4e743cb843a0164038859b0b42015c036854d07a601bc1ee806b064602fc645869f07b22fbc1e582a913fd0f66038859287970164038806b07a601bc1ee8323017e2fbc3518a1d088a2e3a10ecc8b179e087202bc76d00ae01c45e7884a8627025c04c8201055d015e07d8b8b0626015c63b8c7d096e2fb45f540578626)))) (q (q (ReplayFast.packedGroup 6 0xfac9c8c16504454e3e035806f064534f669e8b2ea71b10041389370a71700540138196883f102c20f50cf8b2e0334056468788021a1c867826707a22f3a867d0cf25262cba831c3f92091353627386fb0dc646ba343d063219e26bc4d98d4d0d0e2cba9c4c2bf0e894e1e774838d1e151a1e161840104ce0bdc33e80570d0d4e162ba8550a703115c6ea5063875e418a98ac3f92629418e8318d4da19e4e0459783b31a994e0e81290c28e7b21cc39e5381875e35329bfc24700e640b29bdc401031a037c116536b90d24d6643a922ca20f05546bfc595048d35ae88382428ccb19943064d4da19e4dec133937f0802106c5b090811a9a0adc328909500ea01e41218b0701de36347198e39024a04ac6f78e3b0932116471b4d4d8802106c9bd826726fe2d844d789b3022e01bc9c08a871a9a2c1c6bf80ef034e38b49ac81c49a9b35ac12191071a9a41526b5d36b04ce10049ac93750b8e35ac816536b84ce1004021804126d535ae97f90eb1ad54e069bf806f263e4dec15190810802106c5b0811727022c1c6bf80ef1c72390c71f8e35071e118471681f71c794e068cb931f16c24bd45bc86f90d2e3d329bfd31726f54df60208096a6f7100420d8b2ea6f3448c03680948efb1a8c3be812c9db71d0c1cb8edaa6ef48b40da82bea43f0fe490f904886cf0d9c1f1537580da072a1cfc7d7073d4dce161832320da4dbe0748691241208f23c5c80d0f154d86205841aa2d30ca48b48322975f01bc89a4687995a1a1c5d75341856e0abc98fc06f052d465e0379196a63b010c1bf5209a0461d1287dc4f70e7132b63468caca19f4d04161931d0146045c87d826720aa037c1d9866f219d43ee9a0931d01464d6c1f680a3082a1fa43f587ed204a21d48148549253a254c4aa8a63058648b48618b3515c610341948325208641f433186fd21f64c7c0418723241143ee161840121f64dbc13891d6a4130b0c9048a6308021cb42ab9360a6e3037c17a536f81ca0bd2828c55d20a14db60d3839ca6834d04133931d0802028c08b83b30cde4c5c15b806f012e037c021936ba0aa0f5c1bc536987da4d9a699c5bf1a654d9e20b93658fd24d8e43a9244a6830fb40519340a6c307bc0ab932aa68334f49ad84110fd221d49228b20a6671334099531da6660b0c98e840101460fb434782f704ce4d049ad91f2a6bb0e9c20a5333a63a0cc40518d3d14f20e9c1f682671582100420a87eb0f2640a4999935ca6bf02746d4535da09240fc864c15721914c7698e8efaa6af070c122531da63a028c1d987230e2e4d5c3f587930fd221d41f6935d14c549f62de927ca6bb2aac8248be3245a055c5998b350b7a40aa98ec0a326ae1fac814879307da4d7498e8eeb02ae41249aa535d9dd64d6e1d38a62a6b30d0c0a78378a6af106420b83eb26ab0e9c522535387da1ce23a0c09d1b750c3e1878740a6a31a448cd534f98060dfa9a6c6eb03160dfa9a5c26705f109be374826f06fd4d2634782f8a68f1bc41cd5345a266347a9a1c26d06fd028e1da80a2a6830fb484f931515554cfe035807304094cde6938880814746840515335a1321542998d07d0aa14c9633786b8a29f1fa480cd0251a3d0afe811900a8147028c1f69019266e0ccc15f8aef229e1e443c98bd323e5453e1998ab707da2bbc954903f0da61a8c08d823d0cde1e9443f9330857f028c80c933706660fb415f87910f3621d4439922d229e4cd45a942bf857e10340519019266e0ccc55b85b5041e25c44ba83ed0d46088c057811b02ae19bc992914f267e4d02992c40d07da21a443988750fe648b43a18745082a4c9437883890d2206f42ba87dd0aa20ae484c8324a67f1cec8a7867d06fe09b499f91d6a683431499286f9266221ec43e87650ece48bc2c28b510342212c125533f868606dc9398155267b47bc99dc58d0b3a12aa998d22d0e864c943789330a66f0fb420b87eb2052453c99b5339881a431299bc3ed082e1fac3c987e910ea48b499293358e861bc433793318aea1cb280cc0a320314cbe3c983331a014ca633786b2a64b4c9456a5019a13e4062921d24315554c8e12d914c81470afc99180a2a13b1d1484e823c81470b0c20080a304ce2f3e34782f681470c041f68aab01464c5420a88790f3e48b459a9329179e2b8a994c575081a06f43a187450de21a442a8907d20d94c8e0c1840126554c6683586a2a62b40a43c985b50d461cec057867d23954a262c59288a6131cd416383e2a12f100413986e906f50afe15f905f07da105c3f58793212e2cfc66a91a11581425e8d082bf20be0fb420b87eb0f261fa481290971ac64c8a84bc0f3212e0afc82f83ed082e1fac3c9930902ae412498a530987da105c3f59029229e1fa443a922d0fde1dfc3c99309262b4bcc55b53098cde16d466a873b16a619f40de857504121cb404086f102661d0426493038d221ad284bc2bf20be40661f684170fd61e4c58b8cd515550c4684b8132857f4cbc15f8af920320c42954c86910e649d65e98d26a033060c68f83ed0f3e409481487e9263a34f420b431187da2b0498c80a3047a105c3cf8d3d0f264cd40ab9048857f100415f818326550afe19890b10fd640a43f48875265e100416883ed24ea03bc9948939127a16d4954903f0e760afc18886190e821a0c37a86f7203149d619890b10fd6) (ReplayFast.packedGroup 6 0x50d633e82f88f33313419e8798a86741a43f546cf8d9e13a41a45431867a0d7a275c4eb0da150be384942ea60f0cf49834e15a856370c70a81271f3550be38a86d0a85b50643a2542ba85604a40958d8aa857389c0928de0a60f0e8c98354298e660d1c1f1509da04a21d484e506f8dba16c40b5906ea84f4fbc92453fda09240fc0ab93fca84b05ac569542382d639daa10d3df20d6309a9a3d3470e59502e2e3940aa8330fe4a0c541f87524e5c626541d84d2024415b541b90921a0aa0cc8791102349e18e8d26a82f095412b82aea82b05c4839541384d2038c17c5411870a0c52a07c3fd21e550360d690f8a81715bc894540990d21e441f8904906a640faa03c40b07fa1082820c42b208150162bd8208a8070b743ee540182e237c2195c2af06560ad2988c0f126214ffe327860ca08301a48208c2aa7fb1b4c81553ed863a3baa856d0ad0f2945ce0249172863b0fe49f640ab863a02aa195c045065543e637c90f924594fee0af816d0ebd4fe617b804b80964fde315827ca7eb1b8487753f3a04a08f29f8c2c320d221e43cf909ca7df1bc439753ed8f2640a48248359207d4f861ad903ea7bf0fc42d9817104454f5e2da8171254541a61fc85b50f2640a435190690e754e9643a9218a72b193437f53558f26088a97cc0532371490e3ca87d106b94746035810ea0e741cc1b051538dce183239ec5b507f21cf435150ed85f60bdc02591d0906b20d414950e78b2e40b2866c1211b513a3e006819697af0df4027837a92df0ca4192807521d91a1e011801501cd0eae21f8193210d028e8a990e7219a0fdc3438e8f01460ecc9ef84170fd221d45eb922d0756171c59a43ab81460ecc5eb83ab0492254c4b7515381460ecc7478b2ea1cf3a3c05183b3165e1a1c74780a307664f7c86683f72485433634380a307662c5a747c3af014537e62de84ab0b3a147a4b7c9551049028e9f78bd707561a1c0518e8f12de37e487381090cde4332873d3ef22a63bac19990e6a2a7100c1d58bd7081a0864873833318d641741d388f11049439e4d989af10494336201840d205a090c2c585c7201e08740bd82b50512072a6fcd3ef01460eac747868717ae25bc9f78df90cde43326fcd3ef07562f5c2068687022e3bac1998acf017633549368df90f221b4c9cc887501ce443c97c8744a19b0fdc8668333082e439c9aa50cd950e2b3c66a926d0f221e5436988750a9248b43a18b790de20e3c39685570ade4e949ca81e892df10344ba897312de25c45a6915327ae0fb420a86930d2a1fa433788751e0a48b43a18b530dea171c8168247020e4bfc015826d1d92144430b8cb69d1f028c9f7868727be4fc2051d3ef01463a3c8d08ace9d1f0eac9f7868701462d345eb840d25ea2de466a93590f21337e9e7804506f12f5e66f83a11d1e1a1c1d993df219a2b8c1d08b2f229e2f5a866c687169a2bbc1f6914f0821424e82b8bd69d1f0ebc66fc68727da4fbc7478aef160e337c52a4e8fa7da4fbc9f9868727ea0fdc1d590cd19e2100c10893e1034e430c3cf87a10f4a152443f874327ee3bac747838d1db217041449093201d4fde378902907ee0ccc5bb866f0b621cec39c82d70da61d6c39683890aae4e940f653e1950e4f84775841717a61fa2866d3f527ee3bac9f08333219a430a9fbcbd30f2233549aa8ace99bf0ccc66f53f5969a454c53783ed1aa9409e81390c2a7e71a1c9f793df27da4fc6775935ba6b62cba9f7c3ab07f643a29f6d1a10d0e4fb483083ab0d0e10249f6c0a3169a2c1c9e48acea7d71654125412d826a12e409653e989721d129f3c2c9019e419a9f2c2db0e6d4976369925ca7c7300c25353e1950e0ccc53753dfa13e2cba9eec1ad034e2c329edc69101d20c9a9ecd20d047109d613a837ea7af2d348a983ed27ab4cdc3a253d384b2095c19253d1880634cc0c891fea79f0de431a827aa79b0a2c19353cb8df21d1a9e4d34519a94a7643a929d0422409443a823d275603a43ee82b906514f1e8f8807906454be634892f8a78b16f481553ab8e860e548054d678e66359a9ccc04900960dfa8f8c329052a0c8a1d5c68727324f149d583ab076647c2607c5bd181d4d7e006810ea3e3045c9af808314c502ae05591f0a78b4eac05183b1165d4e661d793aa87574e641d5905ea4df1704201926ea2a7454c5a653c3871e07a29e0c3e9082d4eee3d090ad8a9207aa412ccf10806085c2e091a1104a31a48568cb2a7574eec97993aaa77f1be4916855d09ba06b440b53bd842e170482953b58dd616fc9da51ff8c6a47fc1bc53aba7761a1c9d5874b20be4da45a653bb8d0e4eac3a5905f16c2028c66f8a788c6b0de431a837ca773190433053b780f6072a9d5c687013e3bec82fd05f27562d829dac19120554ece16e875aa7630dec3189192a75f1e842a481e6a75b0abc15b806f21294eae198832f16994ea643a8742a687061c9a1536787d64d9a142c08302590a0e142828325310c3e43a87d5061e1f72815c56f20554e9e2e3824aa74b020c54353a3a08e40fa18bc0f3062d4e862de84a2a03b102c80e539fa02221fa936d26d19a94e7633786baa737102c830473d8f361cf23bec0bb0ef90e1e1c387dca7332c841978b16a72f415c20a5395950e4e545675215a42a07ba9c8c5b327214e560b28b7690931f4c42453938b66)) (q (ReplayFast.packedGroup 6 0x1c1c79e42658e0e1c343268e2f1c56391c1328fa3175e3e1c0348ec50d3e1a3c8008bff018a0b7c7b94ec58e0e1c347f98669088216f421884a90b2e121c5ec86690c9a3b127c4d3f723961a72762c4cb088a2cd44a986fb0c19099624b82650d4e3e8c7fe8f8720020b8c03480c49c8f045c9968e5502363e8a717c45b1c5e1c1c03691a309ae3cca717c70f0c9a1c1c7178baf1d8138bea76870704ca1a9c26b932d1c8e0e2c76284bd1c5d391e7c484bd1c8d53c60358096a9df19a432684a9248e1ecc24386fb052553b6383870f1e1553ae7e484551fb553a61708260a9cf342c80654e5a57e42c2a71cfdf08a241f4761cec307163e1aa70c5bd095540162ce858f0a2d17962ca85e489e713cc8024ff98b7a145a7dbcecf1ff20d5c7db4fd593fa020c52b4e8f80323a3a279cffd09e63f52a6fc5b9225a17927b4cf6d08aa3da290bc40b242d53760d392e0a9b716ec11a42fd8802099c17e481b8b6a173440d903ea20315f48805133a0c644cc80554d9989a44cc5bf540d867a503291ed23d0831535e1f685d3105620b441b887520521fcc3a18739082a1bc436983a10e5953561d18412a9a7193c224529b984e1b7494d54d187e2088a3dac0750f694c5e1d9931698d3085c634534387624d0a20fc3ff083d49ce0bc92728af316dc2bc40fb807603ea980c3f1260113ae1a384ea85ff01cc17f530b81224c2aa14c56b0aca2a0a8e3c3eb238d086e10d9428a17342e42e854cf8ad6159452f54978866095ca4b4dcf9b9e11a46f154cd86f614541bc54cb87ee1ce2a64c3f50449531e0c586eb247e4d32a62d39f20194a961f692a4a98715d4842534d876a4d329afc55f0aca26da8e3d397044943be0bb91c6a04314349d04beb97d61a8c1eb90209c674ddc5af4def8cba18326c6c7910f264094416823d0246174a08ed35f023a36340928dee8cf738cc8778d8d025638ea166c2cd0cf53ebe7d484591f5d53061a2942ea97f0fac85e54bd8b3a163c28d54bb87ea088aa5cc78d0ba552de1e783c506f552d6375851ea94f0954a53549d8ad652721a1c011068605fc9e754b383165012699c4031a65460e2729182a963020c0f646e5868a1b92a57c4711f8952b60cb837ea957499480754a987d60892a53c25905ed52968f784a6a94710cc32c9447210952862b5856513a9527e4e98567145152762af89d6a38f13a48e3549ba9362ac41988aaca9370ccc1978abaa93347bc1bf54978cba1a12712c2e105be3892313c6270c560deaa4ac6290881524e49f8333129552164e4856713ed35eea428d7a87031c5c1c0549188064c8c1be837b04aa49927ebc5c10945255e1f68414913f09547eb489992ae227c196889892af0ccc1988956a91f035c01451838686460a8e3c343238d52361eb83c919bd522e601851ea1df38cc08f81231b611b9637290ee86ef300c28c83770a2d52264a1832d127d46de02491b69faf095c1564dfd9fae3fa42328ddc9b0f010c8db809a824f010c1c0411d823e046c6c34119824e047408c8dfc824306d49704119823236c208ec11d0242361a866c071008a0262093ce3b1bde049c6c64e339c66433477852e1a5c2402aa43c20506de082aa3cd47d28f15216a428dfd024a36c2a42c1290256361aa41c3d707920e026bdcef11af636a2a40c34302ee0552a37c32f16bd2c4ea378b12a29b41748a683e2a8f32ba4579832f13e92c4e58d947916253e1618583071f0951bea3a946e99f70fb467d9352a8ff27b456e833115b1166e06d859aa8fb51f4572833113dd51f6196833313e1384e7098f6185ca3d823cec5d30f3a08f2a3dc125177151e61978a02a8ef0cc452c546fa8de27faa3ac33306622c3aa39c56b0106134423d431186221062a38c331066629928cec3f71671005e00b919ca8df0cb44fe546d8b7e306a8a9d3df226633b20cec019001a0672370c6e122a551ae0498144a8d3300c13c9117094d50d62bd908b04194b961fc879320521a8c97280af28690e6e3eb839aa8bf13845f75065a0ca1cea3fdc33d2885097e3fd825e98c316fc6305439a872517c30654678c6209fa9eec0792129042e5fd827f0c62128a05fc10b017d47ee9ee91faa6e32ca41d18b2e84df0ecc137426984d24dc2a32c5bf0a31060606f818104594d7e6fb8da9023238ca007c00f26bd518e0fa8246a8c3003c006810c8217007c00c810aa8bf0a4c011810aa8bb05441a446cd876209b404882ac86931b341a4545b877a082a147c28f1a7601e41015459841e084454e5457829e090aa25c5c10302512a41cc839245951561f683a30f031e04613525b8dd6496aa29c1b521f151460df806b0415485e2e39216a657101499553f187fa10249f8542582c65092a27c5c7225150560d393afa75e402a1b0c33d28290ba61f38360857b0af405982e8a89b013c17a544b81c208baa24c3ed0e75511e37d86fd0d09511618183988d97196436552d182d64b429b6c7d726d9510e15d83ef0eb5463e1ff918e9a471a3c691536d867a0e949b654418bee18c49d6543f8f3e1f3c1b043518e6e0b9e3e0875b06a20b9a705c3a91c163132982c33d082a4c141cd4d4587463512824d3e1209119963358664a87b0ef4a1dc66f056950561f8941527bd50e6010801b021550de00f8019021d0e761d2839c892716f42d384930a3d) (q (ReplayFast.packedGroup 6 0x322232dc65b0dfd3f8e6328ec1171a450c098884520063f8c8c2847908ee355a8c2d18508e211e46945185a772184423c84971add3f8e8a18131108a400c3208fe30e3a461433084771d8546167f1871d228604c442290030c82386c330514380ba400c7f1847708e211941d99142a2fb33dc803886b22f9450e8c28cef228633da8c2d00710d645f48a18d21215a34d28a1d14317f545f66b08d3f240230028a1c3df079a3da2761c6110c263b0a856c73507be0f5432a920106461a7281cc49705f5400e7f182a7191140061688e4700ba33f432a8d7d20022f7424c8d5b02560312800ce470caa35f4168805d19fa04940624ffd829e226c396853f03e64eda7fbc7350e6610cc9ff4fe7829e07cc0e54fe58e6a168c1f085990b2234e469084330d953f8e760943a99c3335c667849719c114f629e86fe9fbf11942388d209eff3dfc69484691aad3e2668784611a113dfe23684731a493b0676082a5053630f66368c3d071631927b6c6130cc13b067b6844b1f123db42288ec1054a0a6c7bf8f8f88da31ca7c4c3df1eda391c32a80450c6e154c152845105520f347c7849709320bec7c44f8fa3363e26859827e9edb0a6c1528ec11eda3e3c72385990b3e3e2437e854a9efb3df463c4f89808a3e3c8f790d10a1a3e227c7cc731f0f115c63c4f6d808a3db410e8f8703ee43440e48f891f1e3ede7db845d08d234827dbcd3f08ae34927c7c59907aa04e48164f89808a0f7c1e683db0c6e449c1be924f04fd3e1e63c84611eff3364687838d1ae93db67b68f831efe391a7c1cf8308ae11846944f839a8611b46904f7f808a0f7c1e685910b3e17dc7be8d4308da11cc6908d3f043a47bc24b84990a360bec375827e9efb11846424f6d8e1232727b4c49709320bea761cd651b03125c6c04ec18552322275eccd700d234fa75dc38d192d3a3632a869c9d17194c34e4e478e6a1ccc12a84310c6e1832717c63f0c82334a715cd4b092e34fa713cd6f092e355a710ccd919f2401c6024e1d9a8e34b422c8bac9c3718543098d368b4b192461990390b49386617090d29c1b383422b84611c35383670c846d1c3937b63de90069bd70b847064de980de011414d80989b831d2c1d791849b7b0ffc1164da58ba2109420a4d8b82ca42b49c84d5f89ae256e34786b6906b0ff4834476181e2133c3ce46bd8fd61fc434fc79320521f9c0cfc19f207d18862e2840b048d15160d390c3074a4eea2a0c06d0086450a28ec6210a82376a015c66f00550996619895b0eee1ee2015c64d005a003489a87070e1a53b4016826500a2011c34f87030e1e014c1bf804d0056003435e86ad0d4e0be42a2851d0ec237b46f48dc306ae0b8458847618ec2118c02f90031f463a2c715812519151d867ca8f7f1c4251ec7f246bd8d3e0dfc35e844308a2082452d8fb729c611d46f683571b791af635e87611fbe117c7f9476188c611d47ed46bd9bca378422d8dda8d3f1a7c6f281e31b2d1a7e0f281df1d1514766de8f7308c63db2132c02d001a1934386870704ca428c279ce471fb63f0c2338fde84cb00b413280410d5a011417c87030e1e010c1bf870d0a3a0034a7687070a8a38bc34f84f306aa0d5c74644f3964a2c4417084f28d3f3e8c7ca84551f1d151632690a284cb1934016800d0e1a1c1c310876121461502016c6690c9a1c1c3868265005a1c0ca7686bd0ec2150483e84510a8a3df41c58eba8a8b11bc76145419f8611bc7ef402d8e0e1c3432687030cd253b413286bd005a3f7c8f384511d8500b633487070e1a193438194ed04ca1af43b0847503ca150424b84a10d3e3f6c7cd942b1c4e3fdc8f3802d17723e0a2a0c669088216f438787071abe126435384d7091a15047ca8fe31c423f9401682e3024a2ee47bf917713fa272c17c94b327ed1506334864d248e1ecc37d85410a8a20d26afcfdb08a2479c76047618e0e376c8f387071b8253b4228838b1b491af63108431088213b475e845b08c637b46f08499092e1a9c6c58de91b8637ac17186190ce21a0c429885510ae1d848ec8dbd04aa4fdc13d834b08021b7c17d86bd1abd3af63108de508be017c7f98499092e1a9c26b8e2b1ffa3e8c80082e3024a27f406284bd05f23e1c72a807523d918863108de508b23f42310c45508c6374a132c70d0e0e09943108f3d1c9f115478d4e479c8e3f442298ff29c8f110c22d94ea9c5f3da47b9484b81b6129a310c64d0e0e113479342658cd253b43878707088216f4132884b1c8e135c717862100e253bca518021013e53ca717c4d70b7a1934383868f09521adc17c84871f11188638387031fce19a43268e4709ae110421894ed17fe38bc1ab86211c4200dc2de84ed23c21ebc42b86df0d7a393c9a6809b00360a4c34284870951393e4a48b110d0a0b947f14e478e0e46a48be91a31efe01b475e838b29d9212e132866908821c343838499298e38bc5ff93f701ba391c8d4809d265a393c7ed884b02462f6485754c784ca53b438394c701ba46a48be91a31efe01b41c58ebca98f099424c8669088253b4381870d0e0e53d48d4809d1fce3f6ca638357099a2802a7ad4ed0e1e1c1c065809f1e4e53ce33484410b7a10c4381870d00e2457404d902b2116531c762c94b07462522723d1551f2938be8aa8f6c84cb1c1c1328e2f08b612647994e2f8e1a) (ReplayFast.packedGroup 6 0x214e4298f2b08c23c72429c47308b63c82424d2f90dd647ba3c6c3f920b22f1232cc4b51a0519363918d428c6b0e5c64b460f909244f22aac3090aa917ce1808309177a2e52285d09921590f8603791ad027247c469d43718f1a1732139c011001a072a064c04f23d101f613983e11d824be48f780c900fa0dc48a38c79171a118c64243e1819201f463c8b8d08b231ca1b8c3cd0b220f6c2cf86eb1796146a139c273191109de7ef8ba108ae2e72139c07d019231e42328b8c829343845d284651a7d032603e8ec107be0f3402280c904e64fdc13b92f904fa18c40a48d471f6e3e0c1b8809d02760bea1b8c06f00da312c6698201071634220a4cec104e64be402293f7019201b4037807d0292142c09d809d18e6115c22a8d6d04020f820a4cfb7029109ce064806b00fa09cc00e87350e6609541b88fb70c1e34fc5fe8d470c5617cc306460f819201f413983711f6e007439a873304aa052431584f58cc618321b8c0c900de09cc21c8ec11806391c307809d06e21934035806d0c6a13d2326ccd708b63364100865889eb02745f48c0108b611746028c8904021c3432584f48c6b0dc476080c904e6300c723860f013a10e403684b7189e12f46b0864b19120e2c31a43719d8201f406482731806391c307809d00d634fc5fe83711a8e17ce32585f28c1f0f7c1e6924e8be712e46a7427380fa3b041ef83cd04e6027409d8c790be6115c6399039180517ce03e80c900d601bc03682731d82027409d8c7907be007439a8733079a09542f98c5717fe18ac17d860d092e19343258c4908aa183c3928c528be731e439a873304aa17cc66e8bf10c56183432584bd19c917ce39a873304aa17cc604862b0c1a19341cb8c108be731e439a873304aa3224315860d0c9612f46484273819201b4037801d00fa1cd4399825504e6334c62583711a8e18ac306864d072e354a1b8c0c900da01f4625806f19a60e2c684820106e109ce064806d00de09cc23084570c6a0e8432c838b079a0f6c62985f3189119661e683db19b2333c2f9c1fd0be518d61e683db06e208040fe8d070be7449c1be437180fa16442cf8f831f1247bc1b885f284e70324035806d00de09cc644864d0c960ed4307c4f518b612f45f444f589ea2fc41c58bf489eb13d4665838f19cd13d625e838b1a250f8662b8cdd07163442139c3d507be0324035806f0646021c00e8ec10e6a1ccc12a860d0c5609cc67e906116250326022807d1d820f7c1e6809b019210c42fe827b04fa0f843bd82fb09ea3e0c3568d6d1a8e115469644f581360f341ed8ff70e3232247c3843118e50f861e683db0c1e3edc7fb87191a8e052669684531ab5032676080450132026c1ef85a3079a0f6c0a4828f0192214c32c92f88193168c1ef8ec1008a02640a4828f003e026c03e83cd07b60954307914b04020f8406491ff04ed0f867608045013601f42d183df01320524147860f0402452c7db81170e6a1ccc1e683db04aa02b407f850b256a337c31a82d10c1a0f84639845318f10f866ad8cf719ae3af432580c51ac10a3e3bd81390159052676080450136074404c807d0e6a0f7c2d18733079a16641ea859107b6167c12a802902920f84429877b0272142c1a58d8702aa07d466f863523e20bec306828f092e3e0c27a8d431ada33e45c78d29180a33643258f8500720284127904089eb216c6698bd117fa3484616824f00c610a427a800a90b711545e68bf9199e33bc61480350142093c183904090a73b04022809b00fa16442cf860f25f220a48f746cb88e6116c6a3460f8c1e1b2c6a184531aad1b2e23384551a7d183e6908d2508b634a2285cec107be0f3413b827d0c620bea1f0d1252296055203ec07d18e60f842858ec1219a0f7c1e6860e8cb3449c7fb460fa49e300a1f0c07d0cb20f84696865904aa18dc6f78cdd1d82400460143e180fa11dc23c860f07c114f642986bf17e50f862198ec10e6a168c1f085990b22095429e8c030c6e391c1688def0d9618e432a885b171235c46c283970896316a5c4ce470c72198402e8ec118060b444238845109e04c489e844322fa166421982550b221cd42d183e10c6e1b2c24b8f491ade0e5c2258c5890b733846728671283620fa29ecec11a5214f483e8cce8a7b112c29e8c49072e34e2307c07d0886095430786111bde338442d8d291c363f9438e838d1a0d216e76092f923de1bac761450b80fa19647608bad173a4be48f7850b0c261bac5db450b84aa01f45ce86370b3210cc2c887350b460f843658bbb1d82300c32c8bad07be0f342858f691749142e8f784ed1c8e18e476092f9069611cc5d4850b10b62eda03ec4330e6a168c1f085990b2209547f1847100fa37bc3658d0d00f601c45c48b95072e2eea686cfe308e2095403e8def08da11a46868b950e6a10cc2cc85910b460f843658bbb1752112c1cb8b889a1b095439987350866183432a8def1d820f7c2d183db0b3e0114866809b04f60b448c29125229608040aa8029019202b409c8cd7189e0e2c6865185822e355c6b88139180a33e466c914380c603127fbd14b04020df203ecfe308da11c48e6807b00fa01c45c48b9517520e5c29e8bba9fc7322432cc2550c563fda29ec7330cb214f2760cfe321323b0463c4def8e6a1ccc2198deea00716b4a6b4ec19d822e342328fe3053a))))) (q (q (q (ReplayFast.packedGroup 6 0x344479045df805a10cc79384311c9d175e2e285bb0bd113ce219843109e63f042398fbe89e7118422d8fc6805b00b433785e2884f103497a430b8b16403a016c4f3002a00742eb8099022e0c2c21385e30c021dec229802d0c8a178c21386a70bbd00b600a801d0bae026408b809b0616109c2f185fd04fa0ed43bd845304f60b4403480c5005a3ecc3538fb8805b109c00a801d0bae026408b85fd0bc601a4185827b05a203143bd8453071a00b47f886a71ffd1dee2fe801504f61804168801d086244d47bd8069018a3f3c3528fd08bc710c478884f308ae3cd2279c4331e3d109e2198431084e13cc7c84427802a00742eb8099086610c47c8842702721a9c72584bd1f410c2e219830b1e3d13ce7ce84571f190c2e18584310bc6109e7cb84531f190c2e21984310616109c35686ab09e5109e2188f3508ae3c42185c01d0bae10c418584270ef60be44a0843308621ebc22b8e0d05c63f323d7cf6f05c23fea185c30b0d4e1ebc2298f288f5f005400e85d7013210c47b38fcd05c247244a04645a26a3e022f1c015003a175c26b80988bc30b7c7144427884e3f1422b8fe8884f11742298fca8617005400e85d701320c2c26b86b48617220c00a801d0bae026408b84270862177c35b87130e421c1c2f085e31ece3f34185861d05c20cdc89e884f0f91178e32284531d9e3fac7f78fb31fe200fc311867123c21afc65b45e19fda114c7e745df802a00742eb80990c0204e489a8327128e3e1434b8e528bb3009c00a8431086e17640cd45dba2ca13f22ecc5170b7e06522ebc4310bae176423184551b5917662eb85d9086610c42378f0c8bb310cc6d745d7886610c47888f1f08b236ca2d2c4330862315a1e5c57522390bf6206902c849b12d47a64065886610c40324039886610c401c806580ca0bf412683cb18ee114c2eb42fd886631e422b84531a223222126c24d00ca10d421b82fd0b4a17642ef85a68b4b10cc6818d1110a50bf621a84370bb617842d3424d80ca10cc7938cdf08aa175c79e406597e610cc2188c731e363c34638845b18923c4201cc601086610c46868d1100723c347878f1308ca11846d68f110b4a178c2ea882d0f2640a4831903f178a1b4c032820103ee3bf4749838b1dba2ebc218803908663c346868d111e2611842f185d5105a1e4c83184651b5a3c4478785a520522f1481f86d300ca080477e81f71d260e2c76e835902ae0a6c77692e506fe0b8c4af40658cfa00d40ab80af086210cc7868427003a005404b809b02723bb471b82e300ca02843d8824d0eba057c0ac88dd05fa2342126c24f049a1eba2f1c5a5007210c42198f0d1a1a344478984651b5a3c3c213801d002a22142f18c1102723bb471b80650142187c04d88f10f621eec733803517911eee218803908663c346868d111e2611946d684611e22178c608861f0b4a02bc10f938b0a1e31f23d8c7bb0f62401c8fa87af9dba0a6c765461f812625522f1c039086210cc7868d0d1a223c4c2308f1108ca36b410f834b284226fc30f85e31ccd187e013801503fa06522f1c1630af623c22d2c039086210cc7868d0d1a223c4c2308f1108ca36b4787801d002a1a8c6fd87930f3604ec4168873228a025c2ea903f1cce080460883591df900e66868d11003a1ebc22c845508ae3cac79a8db50b4a3c1401c80af02761a8c8a287930f3639bc41688730baa40fc1ac8c1080731ebc22b8d0d1a223cac22a8f3508b236d42d28f05003a00546ff8039129e451486880971cde3a640e8814b0bc620b42ea8c11117a508464889be8bc7178c18e87f90c3d253e3d784571a1a344426b8f2a8c3f40a42f1903f0c3e10ea2d2c01d002a080404b809b027604e4152829f1dea37fc71f8ed11dc60b7c2d247af8866343478e8d111e423c9c2388daf08da3c7c219801d002a1c2439187151e4a3bfc79187af0136452c2bd8e6909f2253a3d7c6bf0c7a185410f84330f5e3b3414d8eef1dbe344c219801521a20e2c74a4d138c2a10cc09c8ded1c711ebe2198027002a00fc1ab91e10f5e215c8a886df231639a2688c4331a223c743588f269a23344400a845908aa344c79e8dbb00561c947aa8f0b1a4244941c78e9e9a430a8c9c34d139a22115438f86b11e5134462188f1b0d623c3a686c4330862337c67e871f1a063c3422d8f109a07119c2298f1e99fb10cc2188ce199c23c3422e8f1299c3114c2348f2099bf10cc2188f1b08a63c9a667c471270132462de86070c0217f421a8609086231f425586d324da1a3c8ac4c7d886a10c421b85bd0a3e12ac0ab867d180a418a62bcfb11f56115c7de4c5384a2094c3ad4c4f87f637022ebc5d718fa31fc6248f3298971c847804bf398962fcc21885db0bc231cc6389052989710c47874c498bbe17648294c298f2a203c27e4c11917a028c4cd4c05a0d62f122f1c7932052418c27c903e8bbb1b4c0ab92908baf178c64d85e30bae177464e905297ff4d644154bf98cfa02bc5fad31917892fce2188f1a97e316749d0425f9c463b3c16f8f96807b00f4311825f08752c960b58163154d1ed65928aa302ca296a185c30106160c2472687b51ef52fa60379148979b227c4a54bcb852644d25cec3ff24652e362e285e890a7214c79a8f2908ba3c7a294cb8d1d2a14a47924b8d8a4e149474e4b89896e390a42dc61d1c31) (ReplayFast.packedGroup 6 0x348401c802d004e242448988c30c0e1c8c3848c488d0f1be442f460799be26ca300ce3b1e5a12f478e4027a4c6009a2fec0d905e9009e013874b1aae357c3a590ff0e96027c3a5801d002a025446585fd112d009e70e827f004e1804343926312aa132401c88fd0b5a0fdc2e9882d2052362c39c867d1a221d2c5f9460189ae2552167c3f52721009e3a582cf07fe498c4aa8601004e007400a92a70b82025c303849d0d5a08d40cd8dc1075e235c84a82b5112d181e3a58d570c0e1aca44bcd53112d181e931801d254e25543a58e1d04fe13246ab8601004619bc8c7810d226a0c9c45e891c8bfb1c9401642cf8e960ffc2df8851254e085c723905324c6181c00e802324660b3c2fe83ff042e102c2e38d6b22da0f8a46bc8d111164bcc46b441f8e96107a304d22d136d17f630086070c1217f4a1c8d5708663d3c79384bd1c8925566ab8e4f1c3a09fc265867d12aa00b42ab8e1d04fe16b42e6882d1b1740a439d8bc507ee23f262bc7630e75255621a84311fae315c1ff85c1005a387413f801d201e45142658433086225543558d8a9d3316b4749c4cf0ba5394e17282df1f31393e3a586b69c8f391c0164e4d8e96463a725c69701e64902723c3cd07aa106c39184209c5301f476782e119ed38763a68e1c9a1b0f7c6864dcb88ba11dc6e54e1d89a6355c3d886b90e4a027a70dc7490bd5355e6ab8e1980ca09fa707c5b109ba05ac94d4e0d8aee1ec2701c1a9088a3a526ffc57d0f6137ee3a58b9c9ba7024ca1e4d8b9f923f6c22c8de09b0f1a4485d4d6d84fa0bda6a9c4330862354a6abc4cb0d2216b485d4d53810634a66e98d291bb50bf608282fc9a7741943a249638b5a1cec1f683f712c534e605781429a5b1e4ca644c57886a10c462b4d2988ae379a688c43508625382686c07d05ed33f601c88f684ef09dc70e4ce387ea0b8c1124cb780fa0f7c1e682f698af17046864c1187da1d5a4e2cbc116fd26fe2d794be936710c462b8f1a921f16bc2d5890e92ab10cc218895525ba115c4bac4651b99255621984311f7e333c7ec494fa722059490a4947906e1fcc63948f18b5a4d4a45ec8cb128e43042d69025105615ac2e7473d8e1e1aea2efc1ad1b1517662b785168b4b1bac2bd8ce28a1f06142bd8cfc886f10cc21b85750b8e177a27fd3df24e213fa13fc95504fe34446908c10892710d4218868f129d09fe13f834b0b4a009c00a866f09261cf445e819528da143c2ec48bd886610c445e450f880a16fc807850f005917662d284330862176445ece691cce115c73745d9917a23c4219801d086217648a28083123336bc6d684571b691cf61a585a50bfa009c00a8609137e1bbc0cd871d8dba39ca249c34b0b4a17f4304802d192215d44df86ef138a1b7473981f3196d09fe1a5871d136617f42198015086225d413f8d29066622f433792a109263b3476584571da1124e38e89b312ea0ccc45e82e105be015c24986d30e7a348448c4493869616940138015086210dc69686dd137e34840ca8df11832147c2c584929a5b009c00a8e731c06036c0ca4d2988623bb42198eef0cde115c77a4d25857603e48974d21886a10c42e084d71a1b036c2524c918af600b2624c027003a0e9c37c81ad03963ad24cdc1a71cad1c763a5809f0772255230fc3fb0e39169630f88f10b4a24640b18c4913351c761d793608b4b16942c8858b2779169630f88f102ae32440ab91811366343432f861f11e210c421b8cfd0a3e348438e871513360ea42d24d0d9a4a005430f801d012e3432692c61f11e2055c692899b02c631f448c4d2582ae312468989189a4310c421b85bf2969312630f8157086210dc62486eb0b7a147a686cd0d1a2300e448c4d0d82ae343445e861f11e234444df816b1336344e2018d12992326fc0b58c909a27170406d82349a23055c21b84310b7e147c67e8d130c3e23c40ab8431086e077c0168d11137e16fc28f8719086610c438e8fae9a23255430f88f102d6266c0ef843308620ecc3378fae9a1b055c08b8d0d19fa3442686c1170c3e23c4686861f11e2055c2198431086e16fc2b7851f138a1c6404184451bb1344e38c8db49a23187c4788d0d937e05ac6084cfd886210dca324c919966266a63ec5c12579187e63e861f005a15d44e28433086232442228f0c992300b42bd89bf09f2324438c871519fa315a681c4591b69324621984311b6e32447914c7d805a31f4681834b03f217f400a84310aea15ec38e83bd138a26fc65b827d09f20d6c7654d03876a266a63ec02d18fa07dc608802d0af626fc2ba89c50bfa18241a586ef0dba32de21984311d363c5c79184570a5a3d043868f509923116478b4c7da4c626cc219843118220e8c6d58efd08b23bfa408c3ed10211e061f9878098ef415c1114c7387da4d72638c40b2555315e2198f271a22115c7a24c49937e05944784bf388623c6c0138015032e00e448784f91ced2f264348c2692bf48b4489494f8b8203942554941905a22168148c2691074d7c2e847f98342074c12580e9025d1eee154827c8f631d243d7c4d30bd91dee37787308bd3102c8fc45e3807224222efc1bd0a9913ce7c98f5f05ca383a016c02d0bd2116c2f185df1a2213ca2efc02d0bd211842f185df08621ac47894645877a025a2f4c4310bc610cc78645e3805a115423684670866)) (q (ReplayFast.packedGroup 6 0x1aac35886690cde198c82182f7175e18341498021022a219c0b9865919e505ce31a8ec51995052603e8149194e32fc1ac8c1c829330d41ab835b184904ae32882a3175d001603e8cc106aa30da000c00111063222000c12b18d6000464e87170e161c8c0618479051e35d466c850b0c7a35c43de8554800304ac6358005110632740a4850b00fa1c5c38580c302e619340008be719ce1b2c66040018a16030c1ef83d5064a01f431e8661108e000485483351941000631e83df079a01f417a80710186142c4238845215204c41cb86af0f6a17cc3e491f521a62f94000886a8f93093c03e8cbd197e0c2433886bf12b220ea326c071185e0ef430d45f380fa316465c81f523ea186c5f0417381860f7c1ea832500fa2e541588bbb176a2edc12786410be61afc3308945108e20ec357867117610526635812b000a327438b8723018605cc7c18e2f00fa05246578661108e42a48fa849917a105267c180471c5e01f42d185990b22167c2308cb119b219844238845215204c48fa8c2b1c422e3c180806b02910f8603e8cb105c2389c7c14335a3ea2f1a095c005193a04ac84c8173193a4264147417382e62e82147c47908ca19320b9c461116d04ae14f812b02e602741008f8f190905ce14f812b07be0f5409c8173177a1c8c7c141738d520ca2095c015053e2fa4037825707be168c1ea83db0b3e011c8d183e1051e4642062d4430fd5030e03e86170c2632fa002cc6b110632742c8859f115204ac02381730cfa128494286a1000a0a7c0378be90136080438b851a800b168c2cc85910b3e00145ee8bd508e6232a002c07d10c600147678cb508e6222a002c03705be030c6ad8cdd02520c240628337000a1f343e440c3874231948fa87ad0f961ddc3d4813105be00dc184886b066a00143c680c290c701f46be8cbd19ca185c365d1f50c824692323c5b5238d05ce64e8883115204ac468890907be16641ea86cb00de01c4036806b115e092c191864710c60c1c47b817305c212dc6a548f7941603c4572486391ee3022323c8d100e201bc45783df07aa01ac191859900da24242cf80890e46191c2a68b0f10c60c1c5fe46cb993a220c39186ca91ef300422e8bfc915f3374669845d19ad1b2e8e288528c8f05cc17086cb1add05262cc83d5026e22ba095c883025605246ad8bad08be351a095c8a91106327403e86470256243c47b8cb505c235e2487c07d17220b845d848f7993a220c4548647025611dc0b9ce291ab904ae03e812b02e63b3c5d286170062144485488470cc218f447b41738c8e05cc90086b48c3b426415841738256242423b9099170a01f41ef83d505620c8c0b98b948257191c03e8735196a356c6bc8bad0c3a04ac01890d30f5a1f4c3e58337060244f47468d7c8f6b01f448787b51971243e17082df17c1191e484807d0e66128435094970562191c4878ecf174a2f546b08cd7024a0c2421a490f87be0f54192890f08ee2e52487c07d121e24ac23b8b9092570b7c23b8b80921f2c3c23b83091769191e03e8cb51ab62eb45ee8d7d19ba04ac16f8646921301f41ef83cd05ea128468648a9910632244548c9c91ef1c2c6b448d180fa318a465c723171d22de3918ba8915f025ca31910491531c8c7bf488b8e4632c2441c72119391ed61718bc28c6b18d462d87b518b1196632c8cf690c7111458a47b586120b84587461b82764df2304c11b0869181e1f585af044a1e4c6c68d008bc70ea44e245c987ae0f241bc443780a6300c8e591b8886b0b7c30d4433802a032ca47427f802a034c4314065964a1ed201cc03900ca2ccc2b08b3080cb159c2ae8b348073297c531855914c1009e0c1928a803b491481190c0802b00e400e80151a4233f200ac027002a00b641588370fe60fb45e98414802b0054016857b0aea019413f85ad1105008e19993c0803b019413f84cb086a10dc00a802d0aea00e449b8433003a008c08684451c7110de01c8015005a15ec4988575126e1374032827f0b56155c2ea882b10ea1d1441684330b9212ec25e880725fa2df49de88f6886b019413f802d0aae175441580150af615d4812806504fe08f410888750e8a4b9c25d88af116e16ac96340398072324400a4277899e42f201cc01504ee10dc032827f121e220c41588750072257a13bc02d0aae0054032827f086e16b42e8882b105a21d481482770c12309c916899284ef468400a4027804e005413b89ab0aea00b213bc02704ee10d44d1806504fe143e2d584938ab21a1a21ac50f00290dc62d583708863174c80c882a802b005470c4277804e178a00ac0150aae00b200ac039004e222c48485c1004e222c2d685d1105621d400a922d1355005601385ad0ba220b4814882b204a00e448482170c0e22a4219801d002a10d421888cb20a6327424989630cfa3f5c358809704ed232e01385c71a3e24aa445c6071196225c44548cb9196234446ec3331365234646888978b5a225a465c9b7106e1fcc46e8c7311952376416883720521fcc4a385ad07da4d4c39d84150da619f41d1875511b926de2d685d0936716b46084955a6c620aa212c5af0ba2109486b491da31220b2489c105081a422247ec3e70752105246bc6972171230e2069222917b171c17e46079a42019413f80390c0e00b42ab8027121e24244618897928e1742303c02d0ade) (q (ReplayFast.packedGroup 6 0x22fc1f88257118a10545e087e910ea3b6a381cf0b000b00940098197032a302400d899b038a072c606840b20ba304460a83a50292304c464838d0e06001260ac8d91206078c0b289890ade3212608c0250026065460c4c0d981a0e941d188de981b23641d38984933700940098197032a302412b825904b6303460883e3182a23641d389850816266c4914c15804a004c0ca825704aa0e944648c151cb639641c683571cc21c0c72f4c15874a232412b825507160e3c73c8e7f06ae1c0c73e4c1198420e2c60a4c0d832e302412c825b04aa303460e838b183e0e941d1835511be31046084c1f9812065c6068c1d071a0e2c301860b11b2240c1d381e302ca26144c4840b1d2e41742b786ff18b9307612b825904b6304c46c83a703aa26146218c109827095c12c825b04aa0e941d1835511be3284608c40b07c530360cb825704aa30341c5838f03aa23641ac835511923d643818f5a981b065c12b825518223a841aa88d91246240c0f181651d4e26242bb8c0d0b5e265a608c25518220e941ac835511923a8c3818ea49823065c46c89231206078c0b289890b6a3a5c606c8d90ade15dc4c78bbb132d3026009801b004a086410b8197032a07146048c0d11b2248c0d38c3a981b009400d8219038a095c12a8c0d199232946228c23072e0d6c68c87031a29303612b8255181a0d5461f838b193d303660f838b182530260128013042e065446488f91292058c1d28c22832f004c012825b04aa0dec1bc86eb032d12b60098021095a039a381c703282d3006851855097fb2574466816311f52fce0b18df097db2f9c76982df1ded2f9e17282e31d8d2f96009801b012e227a5f0c93f017623e25eec8bf017623321cec33d07390d861d183608c9b0ca4326832297ab028c5044bd186524f4c3654bc19782402a5d7c29b175d2f362d887e0978f17144844859881a21625e1c3eb10f221fc44087930f4a1fcc112823d0236105a5dec4d10ba92eee0d4856125c12ede206810504852ed61968412976340b49bf8658975b13a40e0854e9753007c00c88ae8e7f15845c944af895e12d43f088790e7d2e869ba801121a12e7e1f69281082d2e661f580bb265e53225cbc5ab172b1d8c6134b91876a081a5c7c4450a612e161f58c7721ad2e063c9902927f92df628d8d770a2d1e3e0f7878f08292cc634b90ba961f0cc49b449c5a04a402a4d5c3e70b6a507a4d1c7932052418c826873889ff024c10642f18b6605c427f42ed85da0bc41f1499385c60302024c0a7009200524b1d02d12bf0f141194959980637e24a2c077214921868038861240924de2538bfb1d9d24c62d585d0925721e443f87930f4a08f4005d06300161a8a487c749264924262dc88f789aa17aa00ac0152061232e00a9216916f0054a5548af802a5242454c0152645222e00a9434910700548a64863802a46da412c01524c91b8600a86e08f9b00548ba47c9802a511a3ddc01510491ed600a8c0c8d9700548eb4685802a44e2332c01521050f7600a83dc8cb300545f6464d802a33fa2c9c0150b2518f600a92968c6b00546514633802a3332316c01525fd183600a908a8be7005434245a3802a42322cfc015191d0bfe00a82fe8aab00548754543802a1832014c01500510f8685285470a8612421edc13926590a3e31e8f6c818701143dd40018002030c1478c9d18ca31b41c68709192d05ce2d68c56818701f4000828f193a1c541ed8173018642642aa40c3993a05cc147871501861c2435486af07c2198442390a900fa31ac63194e91919155663c845d18fd142e26e84518b624a6a1f0c63d0c7636121edc33518c500160028d1a851f11440b9859f193a00040b984510a161b4c03e8613051e32c41ed90991a8618fc8d28d4308ba01f4658826107c233e2147c50b0da601f4309846108e64264657828f1a7e125c6a586a91a9e18ec41f8847215209841708cf28a17095c2858d0f1f12345c2368def0c66341a285c2570aaa1184239846d0a16168c2f9862d1bde38ac7c1462d8c6618b469845f39aca360469b450b88da118412b85f31bde18d4319850b1b0518d62858d348be7005439a87331f0635446a7863321c5168e2aa846100fa18ec84c8f831aa232bc28a8c2d107e42ac86545559ae615542cfd0991f05155600a807d1962185c12b87350e6618cc28a860d186218e48d3445182e6000461e8f7d18ca31b42288eba89eb1fcc20dc3a308290a3e1ed8461051d0f6e68783571ae50cd6636835719250a3e6a883571a1105ce6448c9d02e61c7c3998c9d00020a3c389807d0e6a0f7c1e683db083618a431282f7066a33e45cb846f19dd0cd603e84f5066a1554658846f195515562aa82e11ade11bc698455596220d5c69b846f1ae513d603e8b991722243c5cf8bb688371ccc39a83db051e01f41ef83cd07aa1a9420d93d30d561d2c17b84f529122f3227acec519d5106e00a87330e6a13d21edc015113e199219acd0f1a0e11bc5cc428f80fa0f341ed828e82e732240008c9d00fa0f341ed8173051f1c4c1bd4173993a32240b9871f00da1c4c1e685910b3e0cd4314804708820a3c28d43358b46164435586b1094505ce64e8001066a1c1c0b943358e3e3272149c3a71aa90a3e0f891150b36025a0b9c0150b3e16642a7915d07aa091c1e6841b00fa1cd41ef87330d4a) (ReplayFast.packedGroup 6 0xf9c1f4895c9207265c476893b07ce355247bc66f0d69238e33e8c8691a7095c009801b04aa22ae3378c14844302ec11048a38ace24c2448c40329b5221e2d68cfa8e3b1fc43f38e92821b1c7408688e28e3b2f04485898880b34a4c02c46ef87721c0a1dbc5ad29950bc634b80f925590166377874b00b20bc492b84090816006c01281c511a60c160d38e9e85e30edc377874b0b5a0164205801b004a0bc43a187450e3a495c0e283f304ae0cf41828f75072e3aca182c21104ae095418483051eba3aa43f281a710e62334170873a8e3b1bbc3a583b70b5a495c46c83558ad65372178c6ef0e9621fc3d2835510fe1e9443c8211067a510c17846ef8e960edc2d680590812102c12b8255123e248c49083f7067a0aec37788690e761a5c3a288792886330c1708d048ddf21d43ee87451a0a0c2467444ada8860f3643c9244876f00143a590ff12a50d5692b90c311b10bc686192571199016602c83cd24a5016602c874b24a6027c1ff83fb0772495c49f80250026065412a88f9129223240b18e6505c2398a156c1050645016602b905d00b20ab417880130036498c04d42f187fe0fec1dc82570026096412a8021282e027c1db87130d56039c09b8ef71e0e3b4c7728f47064639041ab830712f10ab612b825505e20ee415642f187fe0f9444a88f9180a16d411280af09ae051a02cc05720ba0ffc1fd8013004a008408b80e705e201640ca835517c223e44a48bf311910d5617883ff0026008408b80e704ae095415682b106aa1ab46bd4059895a095c12a8058895b23e4888893e85e3045c009801b01320bc41ff80130042045c07383fb05560ede04f86ab04aa3804783809f1da62fb4389895d06ae3d1a1aac3ff07f6004c0128255076e407c7008e7117da2ff2178c3b9282d066e26e82f0821b23640b888be800b15e41aa8013004a001408685bb23024a540cd410d8af200143a690ff06aa12b408688c8895b1d342bb925e821b009400981950bfe182c377894d12922c9438e4005914615e41aa85ff0026006c012860b000a0ffc0ca810d0aee1bbc04b8441182212b40418bb2895b004c01080e7004a065446c8887117e2f74a0088e2821b15e43a6810d0b8a2f62086c01b06aa15e43a688a30026008400283ff01ce027c1dc8095095a2244086811c895b15e43a685b9246d00162bc874d11460d542ff80130036009430580970f5e15dc2b986ef033611040e58c11095a188490888910106001446c48a38bc615e2002c00507722322448c3551146221c61088908bc70ff434794a68af30d5461b8579114a4a542ebc8df130a17fc00980250c161bbc0cd8c09133d15e61aa8013004a15e42eb819b18fa0d542eb88f7186e221c60988aa8baf23dc2bc83ed186e0d542bb9295110e175c1d484150bc61fa445985c328bd23de2bc8c3706aa228c94a8013004a066c63e457986aa17fc00980250c16065447b86ef0af2307c481898902ca1d2473b4c1f983e05ac485c1631215307e73986dd183d2ece451888d1156058c38e48f7986e0d5494a88a3110e26ac44645d7802600941aa85d70aee066c2b98bb3114623dc4914bb38036180c84285ff0026110463e88ab012e05ac2698bb291ef1d242e288f68baf49e444887490bad23de2dd88f6986f17fc00983550f6215dc22080250336182c37781170036025c3a482551822020c7a988d8982309546d68d8f1b4e36dc27c8988981305ac38e457986aa3024471451d834243e21aacc2b0a3a09544a48c3711f21d242bc8c1d1dae3c2c1aa8c108af315f43a485b50c06006c79e9421129a15e42b6891b12a22f0c3a190850a4a3c9a61bcc2b0a3a1d242be85bb022e006c0108b8d123604340788e44986b1e4c814831d20923b22617c3a3184930ae1de8702983b0ef41dd894a8a3b14749469261114913fe1de84fe8a3b4a3428e477ba6ca104a28ecc2b112217142be877b0bfe004c00d8749244e02642208c1d0a391dee61588910b8a15f42ff860b077a1d2433792270ef5227e1de889e985b0ef404c4c2b985a4a344518c2f185530c61d08702913f024c44f4c2d985a4a34617c3a3114530b63f590290f261fa481283ed0afa09546168ec9251a228c6139049115622340c28cf5201530b61f6928d0fd640a43f49025114633b44598c2d111a16ec91b8717184e4c4c4554c2da0521e4c9ef88ab0b6e4ff2615c3f30829309697291f298471c0c4a44c21916622342da94d8983f26ac4854c1d8c06006c8514c19a0e6418a1cec6f90739305604b82b08bbf15742ef4c13984e411c47e4c1186ae4a42606d3830f21302646c88bf11be0d8636e8360978305940b5890297672ecc5e08e8708d63a0a5e0c45908be3a125d9cd931b22114c6ca499b8a523c7c79d852d1d2d231616f8bfc8e0719bca0b435b8eb62eca187c3f1283d0ace2a5854d0de2068487b414984ae095415988f8800b00140128013032e0654604830f20ba052468e8713282e2322187d10b11be22fc1f8820f067a00140128013032e065438188c5081a234c18781a1047e10543f487d50fba0e6418683031c910c3e469825506b6232418794ed26810c3e1f8820f067a09544cd8e81061e3d9443493e093371be41cb88e71cba05c4a0588e286b7095c12a8e7b1eae05c41ad88e31eee1c0438a8f79289e1be447348c591be)))) (q (q (ReplayFast.packedGroup 6 0x12747024037806236e401f80071e4a01c401b8f3100bb11a43d98f42806f00c46dc80371c0a018c0038f2522e23d3443587b72152216c24e8f48806f018c0188db9000e3c9490587a9026221ac8b88f4c806301747a180371e3200c40038f2500d2478c721405d806e11c478c403780ba001c79280371e860aac43590071e9a480472142ab80621edc8548287a3ea216c70284a11e9100de1438f3b08ea00dc7984287800e3c94327844f1d3a09961c587251e1101a6034885b1e9211c47a186ad027711ac79840fb8e4a3cea034c05d0f5204c443590071e9a3d0c23586a71e6100de0038f2523c6390c8aa8499023a381416f914304c9001e09d80071b7200c422f845908c63cc478c8f3b0932451c7028e75024a1c946dc8f0903be1a9c5dc8f4c800f04ec3248069000e3c6401f845308aa3cc479d803722423c2407d87b704c742a48f087191ea103ee1438c3307160c047218e9d00d6459c8684007827619240238629088213b41318117006e3cc422d8f3b224e451c7a88e75007603ec3d487ad02621ddc3e58c331c8604dc0358e0505be0304003878703a2026c1558f09074e0ce2131c13b0c52011c22084ed04c63cc422d8f3b21a2448489391471d3a3c247a88e750076052c0ea878684c704ec034849709323d2470282630f5204c443582658d4e3d3209dcf430c920974140846508ba115c2308db91e623c6479d80370276011c18991f500d61ea47218131186504ee7a18e0508ae126478c40378c9204ec09c8e051c860b7c01b8264896b12d425e8f310272390a5d4ce9d17070e2c784495f8e5600ac3984503848a090c2c5895e892b110424a848d0a06169a4ddc04523b5265e6138a98931f0be44c4d2f9094d25fe0b8850a92e34aa49a941d787d61fa43f590250f26402c0eb8222922b394c708484b89ae212a468c3e712290bb603e82ec866b0cd446843fb87f631c2308c611227925ae2348cce907f0e94a06463b8c7620fa4b3c5c7175924ce0088ba88c570a7c5f443dd87a20f72061c62b01851a263448d2a85cf0fbc173428387f24ff2127c24f050524862de8bda8f6b46843da491587464c12485c3f1209122de20188b691ff0f9c98346258c4a5102414c57b105123ee1da925a87bb0f7c1ee48d38586348a45fd34d180616922f1c74f231d11f606e9348812b22fc2f188bf04b2095447d94a72036101404a847d129623fc469447d84aa037417c409588fa025412a88e691ff307438148fb8d1e22fa479d2a50fd5239e1f58c2e8bfb10142fe48bf917e24fa462c25704b20c949b78322917f016401e896091330ecc002488d88ca45bc79347f7806e2e0c869460b80ce21ac1cb8f4c85d30e8c19e82e88beb0faca73447d88fa26122eec6db0dae17d223ec47d021a02544cb85dd07d610543f587f10fce16f45c0898f0af3157c5c9447d812a11f42bc898907d61af420a85dd8742308a2bcc57907460fac20a83eb04aa30d43f54579a84216bc1f5820f04aa0e8420a833d0f1a471c3f487dd05ba30944b3447d821a02544cb83611375043608685731216043212dd2e50f3d065e041847c821b103c2bc810d0742096c0cb8401007a0e9c464425b812a04341d0840f0af209540a485dd0da60dfc0ab90630f261fac858825b0c06182c37f45dd881e15e40a485b50c06182c67d86ff04b7103c2bc8401078a15f412b8259251a1d2444c872f0bda1a9c192414984b609541bd85dd06f1043604a810d081e15e41da840f0fee15e2086c40f0af202540868401081e22342bc410d812a04340a448b3a1263352446c3eb04b609542da895d21922e120a4c40f0af202541f588e712d616d46aa8b991266052445947f787d609542da895d24ba2e1226ac20f0fd21fac3ee879305b25322086c3eb021a105204ac8c5117e025426a89150bcf16b41f683a71781135645f8749178e23cc26a801d11fd135612b87f718e505262e28013004a095426a85b9178e179c39185770e2a52b204ac8c5111a0fb42078257012a0e840a4833311f623e498b8579122a16b438e8414829322fc44680130036025c0418da8812b025433788f8812b004c00d8149282e0252485c5c311db1d245ec48cda57e104a462cc2b11f1214e20a87f78fd2409443a89228c470e8c2ffc3ed20b21ce221dc67d294d04369ac87e8807b30ac12b80130036095401080c5007a2f9407383b3119a0094009819504aa3b5c77d8e77118a381a01ec0c504ae004c012825511da06542ff8ed71dd23bec73b8bfd021a00ec16f82e109da381c7a5849d09423ccc78d862308d600f421d8dbb1e161fdc155813702623d148038e448bff03144768025002606542ff890b124219bc429810d088239bc733846d1cd9214e301801b09ae16f4815908510a52486391871f282d242e3898717282d031606288ed87661c0a062c0c511a523363908c148f1f16b438e40c58f1e01642bc899711da0ea44b8890b12060cf4156892112fe105463380c48f1f242c2d6878f17c223345d9944910e61fcc618841497c316b45eec3a9178315ac6d24bb384aa036c46ccbe71bea0b846fb478f92162364337825704aa505c15883a1010215ac3c78b2582ae31f24bcc33d20dd25769d18414929b0fac9cb9392924708f49ed8744924325c4196897e923f068429842ad84ae096420682ac9217) (ReplayFast.packedGroup 6 0x6c08685bb027623240028749196648dc0e390851c0625420f0c93f1296524c1968895055a250a0efc77910a9074e201859a82770014961810c8273170c2b988ec82630b94767412b8b5a494461340fb867a1d6a061c3af000901be2e2806989a6386a031c5ad173d017e1f6829280bb16fc2d1902a80a71ae433a86ba807f19bc019c2b5008a0aba017c14b00c21d42003c0331e8600bc78c84571e4a014c30a87bd00663d0c0178f1908e236e422b8f25000e3b5477c917108da3cec01f853f1d3a182c773865d175d00fe0198f43005e3c642388db908ae45e4792400780ba3c240178f1900663d0c22b8f2508da3cec2388db9000e07dc74e838b007d001e0178f1900663d0c2348f3108ae3c942388db900e2186c7028ef900663d0c0178f1908e236e422b8f2522e23d3430a800680bb00cc7a1802f1e3211c46dc84691e62115c79291711e9a01c42368f3b0c2a080430d8ef91c0a487476a8007a3b2001c16f87ad1dce1f2c32e8bdf223e390a02dc30b048d014e0198f430c8200fa01bc1f7174100ce019805d1b7200bc78c80531e7611548aa8f24806701746dc8033006e3b9a029c05d1b72014c76a804500b63c94038864f2986026a02dc05d1b72014c76a8045005e3c642298f310d4e0f6c02d405d805e3c64237805d005e3c640198ee708b211bc7928f3b227603ea029c063006700bc78c805305460a741508db91daa3be4784803308b211bc7928f3b2276478c74e8e4303b24814131876e80b7017c7214053805e3c648e08db90276014c721806900b5014e8e08db9005e3c648f184591e4900be0378db900a63d0c017812b1dcd00be77c802f00a63d0c0378db90186150474e80071daa47ac5c140c380a63d0c0378db9006f0aa401b406f80a63d0c0618e9d00de479479240c3805e014c7a191471e76030c76a91eb1e12079404081a1041604c42a8852907163b9c14e8a60826300bc0298f4301863b548f58f0923ce0e2c77340c380a63d0c0378f2523ce018a037c02f00a63d0c8a384631e75014e037802f0a2a3d44029861300a214348f792851df23b547a482e106ae09843d690a90fa6211c2f88682806f00dc76a406f80a60e8432f802f0a2a1cb2029c02f1e1201bc76a91ef00a614341528f3b08f236e2037c06f1e11021684c854a80df01bc6dc80850e463d52042c4791e7501be017862b00c700dc77340538c6e0322017c02f1df100fe84c8ee68063211c31d402f80623c94042806f1daa014c0178e43007e3d0c03180c308ba3cc2061c3db02720a9414d90d103a5018e0188f25007e3d0c2308f3a806302140378ed5005e390c01f8f43192a325c0618f3100c618dc226865d1dce154c03580530062251404d853f054a2ea2061c6370aa601ac02983db02721234152809722f200c4103854709c214148ab408580de3b540178e43007e3d0c64a8c971b720214792847708f247bc7988f3b0a12123429c8944810b36e401f84651e8501be0178e43007e39d401d80071dce3d0c14390a9108e32ec0428f24805f00bc76a80071dce39d401d806f1e92216c8548847007e3d0c02d80858c2e18fc330406f805e3b5401f8f430c2e1284702811b01420b7c3fb405ba1323c92017c03f1e8639d402d8035005e38146dc806f1dce401c098884501863c9425b84991e61016e02d8db903be01be14d806f20fa02120efc05b1b7200fc7a18ee7200e1edc0988775108a030c79284b71e62125c24c8f491c0a046c0508992818700fc7a1863700a6325464b8553089a01c432a8f4d0186074c31d83e11e91074e7848ee701f70e2c74e40c380e20a948e1827b04fa43348c1855506d6493a02dc63700a600fc7a18e75192a325c02d81d303c23a7479d84771e62119424a8f250a76483a042d1351e4a195c02f405b90c23b9c84c84651e4900fe73a803f1c863be40428f2522aa36e4017811f23ce3b9c0038ed500a61ecc8f7807b09da3a740e9814b0716016c784876f054e1e148b193f6810b00fc721808500d23cc2042c03f171101ce3e9885c80d31a9c02fc4bd1e9900fe01f807300d601dc03a8e9d1b723c94773846304ca3cea01fc03f1e761c7c7aa403f8f663c9401f8ed500be118c6dc405f8aae014c154809b01864cb48f783b522aa3c9425a8f4d0d4a1bac395403f9cea00dc7738ef900d23cc424c91e31c0a3c9401f8f3b00be36e4151804707b5017e16f803b024a078402f8c8b010a3d443b790a9188e1c6c784403f85be00ec1ec8db9024a017c8dd82a11e1200fc3d54069806e3b9c0348f3b08ea36e4151915510820934792406987b236e48f3845f1e49017607d8f08807f07940ef8f3b228e39d201bc0071df100c62b88944800f001c79280311b7245547a1805d1c8648047a68309006e045c09b84351c0900de01b8f19006236e40038f25007e3cc48aa8f43008e01c412e82810626018e2398f3a80bb00c46dc80071e4a00dc78c91551e8600fc7988307200e182409187b91c0a1f2c250833705c23d2201fc0311b72001c79291551e86190430b803f1bda390a01fc0311b72001c79280371e324554023807104ba0a041ed81390c8a0aba01bc03f006e3cc201fc0071e4a00c46dc807100b900de01b8e43007e00c46dc80071e4a478c8b88f4300c614443d481310c163a7423691d51e75018e17082df1e92)) (q (ReplayFast.packedGroup 6 0x24d410885bb2302055c3228423085210bc2168809101e13f42ab87ae8a1319142848553084604e4215842d041e16cc1ec8803098212fc07486910d2e25f4204908f246519163a685528a13108c2d885530e9a13242dc85eb0b8a191428446418aa6108c214842f08561902322c5eb0b8a17b42ab8553084610a4217842b220219142988641a302055c27e880b10261902298c8f5118208442984645841e12d2284c4c90aa604e449a85090c8912d637c84b48c8b44044744553884604e42a9842f085626a42ad86f90c5714bc3b292c08c2b16c421145f3885e10b440345418b6213f2298c1a90a8112d6217842b0be5108e2a984231c1a2682211c4230e9a12d42e285e3244e243225ac615084610bc21584b5125e23d46788c07124a231c2b181ad073a1f6429844b5a4c2134c30a862b03521d342f685570aee12d440e87650df21f6c43d8747073a1a5c4c58c4f12f518ae3a692cf11c918563a68423027224444da85e30aee24d42f684c90a2a497c45a44238846498431544238c56083c09c8645136a239430a8423125e18840d085b50a8119163a68577244e171492f85b5041e04e4214842f085610b43228935118e224c04185630fc21ff4266847a8c8b04e4217842d0fc21e7c68f88b516fe2222315c5530c562682320c6f90a5d16de2db82ed8e920bb2315c5530c5624a409c85531352083c217842d0b6a1f8431fc79f19d918ae2bb862a8a13069c28446378e8a12e411e46358b764aea2a0c42f08561502316c0fd012a31f22fec10d005210fc28c45538c5a4a3431684d90c6a16e4969853b0c6e17f431f84ed0aa518fe29d84d90b724b4c31a85fd252a24ba2fec5fd0b6a141231ed4a925b608f231bc55724f118d694a85bb09b2036c63e87490c674b64484462d8b7201bc3d885730f62155c2be862d1112224c21188b48c5b1ec42be874909a6186c21588c7010613347ed91791bc118ae2e288ec8c37133428a46158c2a15a42b189b48c2b23942ad88e88c1b1fcc86b4543885e10b42a1460b885210bc61386dd21bd180e88e854d0dfa447a28ac0f10a2917f64888423118117ce1ec91f68aa723d42a988c68be3011c2ebc071012d108e25a842316fd168e217842d247248b22a9c92f085210bc2d9816518524e4a2a3c6f9000d150e91c92448a830f6440a85308a7716e40374515885610b481b823c8a2310bc21586f90a6d1426108842f085a16243d3900a8a0b0fb427dc211085e10b43f088790f3e1fac3a1900b071e105226ac4fb101112d6217842b035214c2246c5c724cd09ae135866b056d11665ea8a030b5a0ce458d444f849a092a1bcc33914e50bae699819108064f44175837888770424125435b85760fa41ad4435886a3f4c22c8fe0886b11c42328fc28867265c54a43e18672160472543db84ce4d021ecc42d085e1f821e1cc2710e21f9c451439380ee20f21c8c27f230e02b21b5ce2512290d4616e82d71a16089219cc4cf16610cde41a882c86271a3c83a430b87d242f2183c04f27ed0bfe19e92a285db15f45c642e58da2163493d42b3853626ea02ec6170cc10016002805c8093001402442ad800a2ec213fc00504fd0aae0028432802b001400a42a7800a232a151c005116d0a76002888a850f00144314265800a2092131c0050dc1098600287cc84b300143e44257800a1eea12ac0050f69093600286ca83cb001432c41e1800a18f20e3c0050c6907160028632829b0014316410d800a1832062c0050be5025600285a280b3001417f403d800a150a014c00500510096176827a804319f4981401b8d2e3492009d027082100160028021004a004c377825904aa17f43018257113e1c0c33783a107660ac401e88df130a0cf441f906f134e267c2e384e10ade11341594013800a095c009801b04aa30ac455403b8d5a0bda012c0050042095c12a87030cde0ac4040801b077a00940e286ef11320ecc1d080590076175c4c288df107e16fca0a81a7134e055c74f8717205500ee062803b12050166493893b018a00ee64384050875008602c8021000a0254168803c80430434002802111be00ec4d7890504aa11f44b0814d17ce15ac2d7876317890536482803b135e16bc46f86a302931e4c09dc82d0ad61742061c33d0785008648280130042229409d80c301cd04ee12a813b12c22364888413b84aa4d22086cc2b000900ee44c8702800b001408688f8800b0014809893e800b01644a5813b112a00ec1f684170fd209547638efb18ce00140098259004a05243ee82bb05b6250c77b840d0d422f420a4c13b112a095c02c894b00763b6477d8393070a001c3858eea827701644a5800504b20954156813b1286043447c85fd127e078415d93c118ce1fac814859b01b6100c46c83511291043610f80591296001412a85b5021a030c4a9893f03c24f0476380630fd60b94696413b84b209541f483eb127e17f447c403b86660252002c91b000a254c2d6803b1296016606180588077084412b825507da030c49f803b11f204ec7638ed9173e105c16d87e90fd61d6c8128391201504ee199832d112a250c46283c50b3500ee061893f07da103c12b803b065a250c42988c507420f140a48ec480770fb412a8ec719f6105c3ab94e709aa1af40eb803b029a1e1a061c2d101290016002894b0186210a002c91b0c06) (q (ReplayFast.packedGroup 6 0x24f448b82a7030a108c0018917085210ac06d88bb01e2145471b8e39099217c433d44fb8846000c48b82a7032226640c288ef014e155c27d84fd13851516211842b085a03a4126866b130113ee114818f015201240f2807709190a9e2118003122e16fc153885113610a9e2118003122e0614477819113320ea40c7817d0b7e151449e860b130213ec4e182a711760cc404180f3099a0c42305c4230006245c0c288ef031e05f4053824d081a4f9c2a985db8ac6270a2a9c5c7029a092a2a2c4230006245c0c288ef0322266481388fc8a8323cc47e44fb8006108c48b81911332061427e88ee800716b426580030a2224442e9882b10021984074887509f6000c217842d248a201c4808211267223d2288cbff0ba513ee00188c10ad6029a26ac0cf01c200a2263d005094907ae214842f0dba309c86e85008007029c0f58002872308c496483c7078a034c063865c8007157c001400998fa036c2e0944b02ea0e42001c5ad085e10b400189a9254e22d42639079085231bc24c80088007000c2b588b511d215945cd89b4800713542b580030aca26d2004c4cf18f5000e474842918de002400184ed19e242440c2896d17f6305c1998c5f0f0e221a26ac5ad085e10b4263c807069f20ac74c41eb83d616b4217842d069e08c49649313078a0f9436992f50e7221a443888070fce084406d8e9911250d3e0538565069d11ee0c190ef256609fc0df808704090d3e0f585ad085e10b41a789a117ee24bc108880707ab20ac1c7c4cb0ba50d3e2d683ed069e13ec497434fa5ea1b2c206898b12f60e8c156c69727a907ae053856b03d5095e31b85d28153171c27085bf042e09148168963029a0f5405441eb814e07ac44490130b364a9c46783c507ca100c47088db04ae231c2e388bd26fe40b446a862d07460cb43c088e484af16b4217842d0422201c3f4886912ae42c41db873b069e0b5c8b541eb8aae16b4217842d099e174c4158807193231ec358874b20062382053c5530c2a07ac2d6847b014e131c12b8621118d095e26385ad0b8e0e3c470840b055a4dfc472862b04ae236a1c7c42f085610b48ca885f0a62320463a838f0a7e30e2263c5ad085e10b48ca857519010a9e2e38659048a131c4b140a788f616b4217842d0c4213548ca92a70b5a174441887ff085210ac15380a728e6224a153c157054e10a42158c6f19021434a3988ac89ab135431585ad085210ac2e888310ffe225c4c384030b3651cc45344d589aa225c4d044d58b7e16b4310847b085210ac2e888310ffe225c49485c728e6229c06d84b512c511ee2d68429085611ec47484d5116a174441887ff28e51356953859b1352100c288899088f711ec49a91a1132218ac32489b488f716b431043ad89ae0502153c429085e16ac2ed893083d718542a98423138607ac15383ad127a498c4778211084610bc21690c3074a1e7c4cc8bcd276a26f21d6c3a1083d0a9e21189c303d626c4153893d074626641d386cb11dd0a9e21189c303d62f4c3f48423003a260421188d312e6008c45d86e1074e23ba0f5c42303d624f415389b112ae0fb43f487ef27aa40943ff823d01d2108c214842b01e212e445d84d701b60504040847a86bf0844217842d12ae2f343f542a7884607ac49e8211054e23bc60384d5075a15d478142a7884607ac49e835f137a0a9c0b5899901464a9c45d435fa1ea108c0f5893d02ae0a9c4de81910a8a2662153c211085e10b42d891d306bd07ae21185c7054e055c2a089b117ee102c15688ef048e26f40d0835f0f1607aa2a0c2a702ae171c21183ed082a1fa43f587ed10ea20342a4835f137a061447781eb034215bc90c912886bf10a42178540854f108c1af89bd0b62182c8cf8998814f171c214842b0bd2102c6de80a7048e0a9c0268f110a7e3c321afc5c708460d7c15689b086bf16fc211902b276a1b4c4cc83ed082a17fc19e82db8fd6160c3ad87cf20524cac1af873705b625ca377c049048d131e063814c87b30f6440184c68dc3108c5cd91a1137a18ac4cc46cb837a15d40c18b908ceb13a40e0817b22fd185621189170b5a108c48b8553122210bc21686750d961b8430a88f48dc3223c483842b085a171c205902d117a03a433589008d9719d44838423122e154c4888429085e10ac21691950ba2084441888f50ffe2fdca3988c08ceb108c48b862111ea154c488842f085a217c8ca85310cea0e9c4604675837a0e3c61c466b8d2e491440284c68cc310ac21684c08cbb49cc32c82610485140e32c85028aa71be42a944d5884626f426a8998872308cc1e286590486258c0dd839104c1196608080fd005119260c282312896192232bc3330ead193e199914f2781192696483c7019e49cc1308029078a15ec322d33f04851906206824d048518ae2d8860a89ab10a4217842d0b621b7426a4621885e10b430ac2112329154e217842b0c5514c61f68da48a230f9c1d48da48a1302548a044fd8df206b428883a5067a49fa1c8c597072112d6080862c855b0ffc20582ac8847108c27e8509041e16cc2ad84b48a1313f4322855308461854310855b0a1208dc93085308a13154c21688f50a12302c5e3881901d2223c3b393208c4316e430a84fd0846156c32045098aa6108c217842b11ea156c48f862089fb108c09c8509122216c409c85530bc6) (ReplayFast.packedGroup 6 0x1d6c3eb944487b719bc1ed872e8beb058c0d3913287b316ec176432587b227e41928a330bea27a4037c5bb00dd17d62fa860b145518ae1d38c248c4315f4476461b874e4f52305c325146616e41ec89f909a6182c4eb857d21e1182e1928a3307b227e42e2860b145e18562bb88ec8c170e9c4a645f5864a28cc1ec89f9085316e4269887682a3054421445a38c82033c130442b87d249141969016864b10ac5099013064910ae2c48a1d07ee168c5158a070cde132c21545f38b5a05cc01090b8885716b419285d3200620dc2ab87f31b4a31cc1d1842a8b4737ec192442b944a46844eb442980f2072a192c429142627a419285ad0b121d2c50e8a2b071e20b42d188368853132c19285ad13d210a421545f1838e0ca22d1c79320521fcc8349063207e435c200835914490c962d1868f13d2162450e83d913f2103416185ad099642ec2e98691105a1a243598325205241a4972866f0cc600ac334903f078e100417792f917961b4c99d86d08b47284c4f485ad0b1228742d18a2b0bb7132c214c3f5217a174c4168793205210a22d1cc4f144a495c4f485ad13ae4c043c9882d293a17422c4c5ad0a871a5c26590ba8a2b0cb4901442da812510a1ecc3d9003a2872211c21108590f66211851514260f646fd8a2b140e150c51283f7042219bc14992a907460cf44eb8c27082a214c1de8a2f0fd21fac140857b0fba1f3c4688c830a8b1bc4369872c8a870f645038c4f1456100c1fb823707660a4c95489d72586060c519826f0b8223c411a86d318a20f3c1eb8345038e25ba28ac42311a60f664f4851514560fac2a18a1305860f64512854520d20c741e290d7213a1fa22a2c7eb0835150e4f485b50a2a28ac1f582110a0a409443a92a927562f141a887dc87b30f64503451593d210241fc93f114264a74282c5b50f2221a4214cce31789108e21484230a2a289451585050e9228ca28aca251456141451983e7082e1fa443a8745204a08f425c84d31e6514161f384170fd221d43a29025047a12e485f45018e9e2e72211cdfb0852289445889e907e2108c51584170fd2409443a900b047a1d0c3a280610c86000c1f884170fd61e4c2da8cfb173e1a8c831867101424fec2ee4423884628cc3a78efa884710a451289e909f628ac2fa8887285a0d64211923c89f71d2c77d4429885213ec51992c313ae313c02f8a2a89f7313c51590bf21621fa4217d02510ea18da214c9e90852284c2178c4f145510be2da83f504224f045cf87e906a210b6812887527561f72215c74b145510a62008c4f14560faca198416884712e44df43d988020b0c133905517f232a21afc5bd055610fc71842a789ce00f2115c0e925ed08a613392a083d71d2ca0340a781260502001c0a7000616bc217842d25fa076e416838e81c31bf437d803c814f000c2da84230006083c217842d0fc621fc3a280a70d2e2602053c42301c224f4216842f0006083c40387e90f22029c4d883eb044a105405781db1332028c45d810509ae050a0edc423014e0e8c4d840e18846029c28289b0814f108c053842301c2270c00185b50006083c2d140e18846076c001820f085e10b42da858901c21e9c861893c83b7108c00188bb0b6a076a0f2c43f0329076e211842d085e000c10788070f22028c96f899912e60fc411280af0626150c4c040e18846000c107842b085a17a445e80e913021a5c1ec40a7a4c623ba001c42d085e108c00180e1127a08440ed89bd014e270c5e6863e814f000c21180a703b626f40f588ef03ca038449e82290e9626c20f5c4230006076c4de85b101c224f4108842f085a07ac4cc9283184d07ae2118003122e029c2ab847b014622ea0f2c423000607ac47784230006076c4de85b101c224f410880a70aae10bc21681e5179a21a443c925713620fb461387390e86266436986f1076a1caa0f5c0030846038449e81db137a029c0f58999045248ec4d84229885a10bc1088bcd0f3e402c0ee835e83d716c4214842f02d61b74280880b03cb08442f940e18846000c48b80e122f6108c001891701c2076c4de80a702ae07941e283d10466162c2c782291332060c0bd818d11de0a9c2ae823f138602b40a641e582ae108c001822b1362076c4de891701c216c40f589990806060c0bd818d046623bc2c5902d03ca196445d422b8006108c48b80e103b626f42058dbd10a2162c8168247029e055c2d884230006245c0f58999031a1512070c4230006076c4de8917014e03840ab822b09f626c42d884fd13861574477904503d6266227ec40b0b8e1bbc2f444fb8846000c27d88ef0006108c48b81e501b622ea27dc4230006245c070822b02ae076c4de8429085e41144cc85b10dba14043b582e8854f151412242298b6207aa070c4230006076c4de8917014e155c2d885c101c2033c8078cb3078e0f144cc81eb02d623bc130910705b50796211800303b626f40518c131331076e2118003122e076c0f284230006245c0ed8229127a029c2ab82a711de08c41e383c5259249cc16dd44b019e13541308644854f000c21180a7014626642ed84230006245c2df81db230226c41d483f320561b4c19e85ff05b631ca114c1db0006108c48b861b03cb31f445d41db8006108c48b80a70856061447782a709f608a402481e500ee01ac74a81db1b5d13ee211800309f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ada10ac6190dbe215c10a435d81061d0219fc68305b31f4c16c402f81064cca001c003005d0cde00185dc862f000c495400b8006002a127c003049d0c46001875885cf000c3af42d98006207a15ec00310450a46001883a842b000c41040c380061d4a037c0030eb9012e3aa809c803702e4192801b150a012c28084291486294c68f879f0f261a8c66a80af062629b2025c01b150a02e453b83250852294c077806f148608f43cf879319aa012c536406f8bc6294c10880ef0d2e404c53683f705760cbc81a87bf062e1f143d283950471006e037821501721d3c06184d3055210a4192801b189e0a443c890251a3e489457042918b6a313466a8b4482330e4c35c40c38172006c21483250b6a012c06180f1047a1e7c3c98c4d19aa2f8c8318b45169e055c37586150aee16548ab404b89a610a43a785b90095030e57b8aed0c5a03cc041877c809704441fe868f0d6e1aec0e4864b0cde1a742248291013a19e4804807f02320bdc07180d1009647bc8c18028803702e4192874f0852134c54d801b189e2b1c1f982a9156a347c3d280f10422020c2668b8702b60b5406142a9989e10241fe868f05860c4ca0793f90d75006e19284291536134c2dc8abf21821e8c3bf87670552006c55a42a98d1e020c26682a8842b01bc10a80b8855303cc34b812f098602bc24084a8842b0c945668215160a00745af82a927922d2a154c5b50d1e4e0c3c88c4d0d462dac05791ca850b103410c868f08020b0c65691cb1ace32dc07181c720962f4210ac4d3159a171419287490f6218542ab8b7517c6059404187910f2a21d42a481e9034249142668b5f1d123784206843b228904b60d38165226501be05c832500de04b490880af0a020444809821515ee2bb431680f305760c5c3e287690509085607881c90427069c716415b847a4834097412d80de02e458283251a3e1e9443f84d3099a04b43a240e58d1e0394944414985521aea096c691064a1d24487809d01063782037c06f01730c9419b8149151a2de40518b7305ce02e44d58ad481732de40518b7307520fb44698b53066610643f4887527aa1d0c3498695099a028c5b983a907da2704109858302b61a040418003066610643f7877f0fd20c4409680eb01da02e416e87dd0d8a0cfc94c415b8006028c5b983a9066610643f590290f820fb44e090d5057a085436b86db1046020c00183c107520ccc20c87ef0efe1fac3e78311025a03b405c82d90eba056c1ae42138006028c5b983a9066610643f5902907da27042a094cb0d021b5c411833d0106000c19984190fde1dfc3f48311025a03ac07680b905ba1d7410987dc860b16d462642e782920cdc5bc8b67064a2a3426680a316e60ea419880f301060c4210ad029289243542c182e682930cdc1828325029216b410a8a8507da182c53b84cf1d3220dc3f986610c6e29b2330c591083629fa10ac2150cc20c923b1c3a9164d08560a48337060a0c9437082150e07234c5a54591858610142068219195a359c9c681c706522f4408481070b22412a10ac5ad07ee3a6441690290e761a0433f8739105621d426782150e062dac36b8b2d0006269433790bb0e861a5441d8847051f0a3c77a47038b5a0fdc74c882d20521ce436984cf0e062cb23a8c24d27cd085600185ad07ee3a6441690290e721b4c39d86810cfe20bc2a487cf1056133c4d282e105ae2cb43818b6b0dae42ec1d2833d0d2a1f741ae8823042608540b3875d035615aca5847038b5a0ecc9378933049a4f9c4578d87216d1b8637783248cbb03949a4463786660c2a2c8c591054514f683d8e9882930cdc1928149150a290c2d68b9914da182c53b8e99105a20dc83487f30802435c18e8a7e82930cdc19286370dc214f433081491d324c0432e882c8a7b0b4437787030b5a382c1fc8cfb136642c4a7380630ace1fa40f1861910ea4f5489e853d0e851c0e2d68331163e26ac5ac826725ca21e43f5882d0e86435c2e888a30de20e842ab8b630df719bc85946ef8b5a0ce45af41498b5a0522370c661159918de31b92eb169619864a38e988c6f16b4566863f15690cde19b874b0c6e027a32dd0690c5720b474c43378c560c1419286610cb64bac74c833714d9198631583051c9a0c942678c4f0b5a174c41687930cc24ba49808835168919ae6c386b28cc316b42e9882d2052313c56383f30e7619f43a590bb0d221acc3378aa88c570c14192862b07c229da32dce4d148518ae192861f1c9a13442d685d3105a1e4c1f08abf26022d62195c65b06550f8626783e0860b0c143158a8d161a017c5bc465da62a2daa039d13d00e61b7a315c325060a18ac322c4cf086316b4218462b960a294c3228ae10b5a18ac8098a9a8c570fb41878aff04ce18aa322c5ad15da18fe19984cf0615182e3c78d2e8237046c094879c89f70ccca374305864a0c1427d860b1bf62b52305cb0d151a028c5b9816323f644ca27dc32516ce2c340518b7307e6182c6b1401b865e006a182c645064a18fc18284fb1bf6290a27dc5ad27e229b466a8d8d09f5191619286450c7d1926834882c8c8b1d2c9348b9d14a62a6c576856b25d918fe31f8645003a29da322c63f060b1d2c0e483048c7f1d2c04f83b915c1182e5868211151a07248fd83a5067a182c755863787722cd2316caed065e2bda305c79f0f42) (ReplayFast.packedGroup 6 0x42ec34887bf23351e2ea14878a8f7716b43dd87b50e3e1f069a890ba8f771ed43dd92f7084e180c007859d0b1a1a3c801949509451efe34783d1078a19bc33487a71ad91ef618e882c8f771e2c2b2856b14fa0e8c62590028c0706f42e386028f73110480447b78b5a1d1485c856513ce506451147b589a23cca3d6d0031a5e1eae3378aa08f532bec58183c3149d1e9e0719413131d1e3e78e8f2b08ae119478780471b611e2e2688f288f0f043428d47858f0a1e1c22b8d028f0f3c842388dae8f0b3c3478984651b591df679a8f1f08ca36ca36fc6df01a200a20ffc1ff13ce27540b18a228ef30e8c500477781f24b8a3bac2fb05f2013c2aa476f84ce406a3b6c33128ee2c741e18b188ed317443b48da48ed731cc1d189d08ed32f4c41547598b5a155c2ba85d1106e1fcc416902907da4d4ca2484150da619f43aa87588ebf21a44388257a04a21d43f382568ebb12e42e94759874e272a3a9ca29184e28823a0c58d239d1b7e36f80288e071a74359448d8ade1232377c58913fd0d9e03e836687034b744b589751f7d0bd617a83d707021722227c40d089d10d621a8d288cef19dc344426389c2098c07086e1887a3fe236fc55520cd163e2c780ac84d30b0c1344679a13248048364269880a09a220dc3e7083506e60df81b88cc30f8457a4181819a0602221c4430aa1196e01685d28c5b159c79e4621874e369230ac33128a90ce619c8b5c8c0f0f449bf85548b9f171c206902d048e070412644fb87461b742ff44f589c216f441441b9837200a2261c1b902ea081a195d37b030643bc95980cd005206fc160c575172105761d28978804f1014013406f82ba01ba0a8c1510645096e2d787608303037c014411b906e0f9c27a41138582044c192811b0302498412d832b0afa1d2433783bd05de1b1c39886e9038e134c35c432b962a0ccc59642ef8cde0ef4363873106561cba12dc4fb0c59060608d811324c2060408d8113064a15f43a483c12026130c1ca8ae11a3e1e7c12d906909a61a3c177843729bd0e5626983948a8316d45e1874289872a6c55480f10cde0ef4a1342db8512022ca1e42998cde0ef4a0e42558cfa1db20c0c3250582044c08d8181077a15f43a4866f0e5e1b1c14c865303c2134c12a429989a6243a0c0cb2d06622c7a08dc4c305820c940c0854105320b6c1998ab515da046c5a94299830215041608113064a173c14c860715aa2c340518b730c17347c3cf90250fd219e2303c5ad0ec22a6c57084cf1d3220b4814906911e21004305857b0cde400a2e7c3250c0e2de45af8acd160a16b40778d63165a1e7c812882b0f26044426786a30b9e02bc08e866f22f238fc2308e388c0f0cc455f8b6715ee046e2da811b0c0d15060c082c1064a150414c833315da19145a9454191a6185221dc82b24ea20da14cc54116f106061608113064a060421d829905b60ccc55a8b5312d216d431042d98c320b6216dcb7916964bac5664299881a0b6c32d8ad5166a028c5b9941928421d145bd869120da42dc8448281020e043447f88e703420a6c14c94048cb7196c33046c59d3218364168837063a183232dc65b0b5a0fb416884cf1d3220ac416883710ea40a43f988f12892186420a831d131a42ec3a186f50d2a1a4c16c4679863a435a32dc4010cb519862d683ed15523a64416883720521fcc4789449082a1b4c33e83a30eaa2b1a21dc4fb087618b659e8331169510ee21d8331157e2d9c58f85b51d2620b441b92e50fe6099c86b831d16b106061608113064a18540c0833305b70b6c5bc4181822618540c083250e062d4c4b485ad0c43133c749882b105a21d481488f12892186485d87430d2a1a4c35f82d88303103416184050302016c320824d04c2433c816405b836e05d402d461585820c9427d86150662404c59e4615864a0b0427d901316950e7e1cf887a8b470fc411242c1858237fc08943c18b8a18820c4c189040d0b0619283c10c2a0b042d18b0c8c37453c85845a381462dcc1f68d451a3d0b0630a83c10c36044c19289c107da0c0405190b116e61fa43f588750f2640a43a28c270d2a1a4c5bd85a315aa083c2da8b990d46418c81f80b106a60cdc16087dc8b4708c496483c724e6512c2d1461b8c2a0f049b48b668c2b0f042f18324830310140c042d985b244f2305caff0dba2c222f1c3ed0f1e105a20fc3bb083d0f060899263078117761ff83bb21d10f065bc83c102260c9416d85418c8a2c1216dc5ad081a133c749882d205215045a592e929962b3436991a116d6309c5ba857b030a4b2488d84e505b515068148793081a234c3478285159a4b948348b6b20c640fc17783c72842055c3698b750af637e49399157087a10fc12684e3038e4222280c79317d5130e931811288771bbc5bc43c18226498c3708b78872b1a3c12ac7492739044e1ca83250172006c1f68b0f14ee044c52990190f221fa420a8255004629b212ac68f11a6290c35183a3015e472c53f4113843217141e08a6d06664f043f587ef0f2640a43bf8cd514860954124885914fe03a40838c271512044c28443c18b8a404c521828514fe508430a8a88872b0e5400d80b908760f04192833309a61d2419284cd1f350f061f683c0887714ec05c44198106133409743c185262bb21cac3950d22006c1f6861a872b02e4269868f0e92)) (q (ReplayFast.packedGroup 6 0x448c600410fa1021c7c383865127ba1542070c47908da3732007d01305ea043c00785ad13ca012e1fc85bd0996174c5c0882c801f043c02582f5001e100434785bd193a08fc070812320b61264270856f231908fe11f810f8096003c6a686e105ea404c08789e5143228a41aed24506730fe434f410f8d1e003c2d6804b05ea03842e3810f0aea0de424f835c821f003c02582f50b5a172c19c810f076a0f6c22c410f8c5a0de2070c1110df63912025c10f001e32b402584e11a9a1bac2b785068097043c00782f5009628a480989e50b5a1004834882d01a315942e8404b801e043c142868f196e0b0c2d391cb195a35340e3868912de00f41e986630d6a110424d848f01a2012c29c878481a30bd4087800f195a35340e38689099e038434791cb01a20b0c80d85a70ede0b4430881b9290e43342a84611a8521842160c5c7037a113a087c759001e13d43ac82f5001e15d40878a19003a0b044fa469f90f21a7c43f410f801e16b43ac857505ea1db43d4810f0f151ea626885d5274a20aa3b6c56506711d66007876d0b960bd434786eb0eb11db617a876d0b5a2864a4f88d68f17044437d8e3c8eeb228c83d8be28edb1a3c00785cb05ea0b44a1484d10c221c543acc75508b118463088f288df703c40798af28ddf13243ce46e1995a071c34786890d66198c01e45a78802413a17ac2f5001e32b480985a70b5a35340e3868f050a1a248e5803d015e198c8cd84c90ba620b43c994a9005a276a24fd34b0ede0f4493542f585ea169c3ac800e809715d438a804a85eb169c007849f076a0bd41ed86ee85eb003c24f85a705820ed487782f502221b7c0df820b01161bba160c68f076a43bc20081bd25ee0b04a288187005203443ba449f801e169c34786ef0766099c98b866f2826127c15b467987661bea33bcf35088f3c4422b8f1e821f447427381bd0aa21d0434783b5021e1cac39786e90cc61ecc01e800d0d1211043539008821f06f42a88741223a0bd4273868f21de19dc2fb844708821b7c08780d1267519de1da911f0cee43141e7909685eb100413880e3030e0bd233bc68f007a428c344800d0d521ee2091cefb193632b435b8f330d321a6c091868506423912335c6ed0dc101ee270854b00f644a2283c1c70d1e3fe434491cb007a126433186b4847f003c2e382190ade1bac27091570b7a3fe441380010a0e19dc11f45a78b4e16bc749882d106e1fcc1f5800f08021054330c3a10a031a3c280465b8da61d522d3c00f2026169c32d84010d1e0b0c17b82670b5a1d84547465b8b5a3a4c3b0865b1525169e0079013050a133c2d68e93106e1fcc1f085a68cb720dc3f98d2e8b4f1eb46398575147500ae08d8e92801f404c00785ad005628844f284cb0ba620b43c993df14520fc42de8b808057132c01540a58cee0672015d013001e00ac2d685d31056409480588370fe620b43c9841b0342278c1f5900d082a055c05283a103aa081c4e8402ba026003c2d3802b04c716b413140a58ade15d40ff402b841e16b44f985d3105a1e4ca54900d02ae16b42e9882d20524d4ca2486d30c3200ac9e28035114216b41688a2309e21b548ca8483014a03043db87730d2a030a015c5c70aae15942b58a2313a206f4895802b2005169e2d689e304c7046c2e9400f899e098c809800f0cb616f42d687610ba620b481487930ade0a0c2d3465b8b5a174c416876120521e4c54b85bd0505169e801866f151d10ce2d785ab1595098e26790130b5a003c2d385570aea196c13185d5105a40a43c985ad217626cc348876106621a3c2d6843329524034057812505f247bc33082c320b60f14194906d0cf237a46dd86b10f09198657881631495196e799871f0b5a1f022d3d0130b5a003c16885a70d1e196c33085650f9119863b08b028cb716b43e485d3105a20dc3f985650cb60fb457e8a990c0f0c7420a45a78b5a3ca42d38d870d1e1e9c161919b0cde1efc9fb896f05f1169e2d685650ec21982131c7610f5108fe244814d033b15bc0ce944e801f003c270856f0b8e086411f840d205a19e42a585bd0cee067211fc56f09c2171c10c80010b7a19dc2d384891a920f141e8819d289e053421f80e3289a14620cec56f0dfa098a007c4cf0f161a3c2e385ad033a15d411f86070aae1754418877f0aea1a3c000800f06f2020c85d8dbb0d224ca404e423f8aea1a3c2e3823f0c0f0b0c20685cf205a504c0718679013a0be48f787850cc61a9c821423f8aae1754418877f0aea16b4347800121761a4400789b30d6619bc3b6400f8d1e171c10c871f0f6a03a4a1b800f0c0e08fc12383c505ee0bec8f780af091e126c0978539054f02043c2423f801e171c29f823f21a249ac3c291ef05f106762d6878b0d1e1f14153866b202616b43e285d3105621d4347819d09d21eec06880e3005206f43a186f10aa201dc97b42a78cd2198c01586a7223a1a24153419d837a171c88e854d0dfa1c2c90d90a3033a08223e2c78b0d1e404c16887c528521f2679e86119e6e1ac43548f351e72184442780308f8b16b43e28f3d1d2615ac2b28837148229f43f983a321ad1f1635890028f774cf417c47b58b8e091481681c103860f141e8902f0dbd1e2e80987bb0f1615d40cc87b51cd61c543918f2f1e020d645b48ac302ca29ea3c5c7c50f764bd43c547c58b5a) (q (ReplayFast.packedGroup 6 0x1be426894b880e715d42f194750cde133c80140638b5a0fb43ab855907da105c67d806300e61fa206fc3b50af61bac47d872b0e620d149ca407390ea01ca066c183256632cc06f80cd0b16098412291d1040501ce30c94e50e8a1bcc039465d8dd64f12310c2670cb9043e1f685ad0c4100ee01d85e7139e043c1f6882b106e21d43f9922d082e1af4a38410f9d32273a01dc03b1112222c1d0876b1126221c4d986d30aae043c4474893866246d23b5c5ad0d7a48b437c88791102539481487f306621dac4e5488f939a295c697866f0fd24e94396410f87420fb42e5858f065a0aec3f48875245a1d0c05c86f1071a0e24396872b0fba043c662488b87da16b42e58c87082a17fc33e87e90fe21b4c43a87e70e8a48b42e9869101721af42648d4d0d6a19a4331866f007a477c35b83d707921c848c94889a6ca31ca43bc5bd0d3d21ae2b58bbc8077172c43b83a714e2274469787e910ea48b4435803b017121de1f684150fd21fc443a87e70b5a49147498a1690d710ac533486389ae0374347898908f9218637c8a8c90bb135c0a2485589ae036c0a147cf867a0fbc3f588550f9e50c242dc5bf20560c549f3800490b3135c06d92cc90af16d40eb878d2806471a2fec5bd0bf91e0e205874b08420f243c148558fd21fac3ee902927c9214e26b946890a308443a28d3b10f20b5c3ad42918d261a54148484f8cfa4bea117c157045d02a625a80a886f303841bc4467878e0552070c46701c211ba233c46708e611d46e848479bbe37f42308dd486f3373c6ee414f829e439217cc00d032909c617c82fb04e20f441628261048e090c2ca810104a60de2420d2f721de1962143c2610b1a162c1238245079e040432c828702a90c6615d869701f21d6c88c831890330fbc15d8818907b4afc86b45199136146241dc32d164112a615584a8906b0cf459448258e864db443d4823a49621f213ccbfb04f212aa254c4a7095210fc244802890430e9c41c481f8c064bda40ec3d7068a193240cc6972469205e19e83a328a520560bb8202901f06f42ba820a8df74e9437d480b810e00a2404c0930279094e0bb81870051094612882530fb920161fc83f71471052e3a6814a90070aec19692f08ffb19a40e347e399061f922a7c5c70a9d1eb63d68cec8d1b19a434686ba8fbf0fe44d1476b87da1cec39c84150cfa1b4c3aa876a8fb75184a7847c98f9211223ecc27f04651f36a0c924486b70cb41d1833d06b51f2e99b87428cc34f5433088788437086c328446f9f8e3fa42378dde8f93251432ac65521320c9a3e2c3f301f5052e2b985ec8017052c00547c18742255a3dfc5ad28911e2e91681ad0f151eee2e88173105a1e4c67147b9859200a23acc5ad0eb11ede13282348f6b06b437c90508f671b7496847ad8f4a21fc9e546218ac218823d4c3d707920df225fc6c3097d1e2e37c88168f0704149e38bb68edb158446b47598ac21a1a1a8c1d707da4aa421183511789075e3f48505278107561f585af03ae17446d281d525c118b641b87f30c591c9e1f483e714191c0e13682b68c230e9c30846fd8d364f3237dc875204a402c49181a126610a361468326862b063c0be81dd81fe040c01441d787d60c540eb84150f2207744e24315a01a0fac0eb81e30829093e127831485e70bcc35a46ed8ad6292a370c6f1266918c63468d5884eb1bb40c9827485eb15ac17a406580ca152a0eac1d512390dce33785f2832f13440cb42a98e960aa2012c6310049075e2d781d686cf0dcc1b346cf88024a3a013c3b1004d1b262ac893085d70f5c175455d8aba383a35ec00f022500ee08b803a8d3f0fe45c0468987d625721b8c55906e1196e1fc86bc873b06b41ce4651881a2f4212ac3b304ce0952298c5ad0a6117ce1f685f28c5b0e9c86b46118ace36922f7c67d0cb5169e20085008b1f0cb49e044bf8fbe0af206ac6970e8e12fc37880d48a9f0534123454d87d22ed2054c5bf0b8e02a406989628a07171c33a850301a6031c32c814d0489140e2e38675031a140c0a686590a9908b65be8246831b100c0c6822c8a9b40b41e8858f12c5122e6a686e900790b3624582cc8a730fcc0e6450787f2089224fc70b0e4615421edc2af056a011404b400f801e127c1ed9268893f003c28383db007643fc24f450787b6501c00744e78a0220b224fc9ff003a27b224dc5ad29b911662c5912c86f30f5c0aa855484fb0bec35a82c71d1508fe2ea8783025d065e2b581968247466415a40c989c2010c04f80968087011c0218518813f01b4038926680cb457c2a6403b801e0f6c934803b0aea15bc1ed80c9001e027c1d783b9013a0de40cc80650106365a01dc00f07b600ec04f40e3803e0044a1b85528077003c1dd83b9075e0f6c1fe809d01c619a4331870f047e1084091811107a24fdc01d867a847f0ff410c85c7081608fc22c854e81c70ee41d783fd01c61bf4393868f0bde43b2071c68f0d661a742fc82c705f60bdc071827c891f03cc81a4459a3ca152a03ac07500d60ad21edc74b001d067e3cf90250f2640a4415819e86931b241a4872c87a7420414b855080a71ae4029869c8193003c3a5809f001e1d2c1dc92690d1e4cac691865d01920b1c8f585f70e050de652d8a5f299e2e5a08fcfa31bca047c72a42f58aca29d211fc4e70d9e4c2401e4123801a) (ReplayFast.packedGroup 6 0x16b49758e93157620b441890290efe0edc39d86d30cfa08fc07480b5048908fe9758abb276a2d742b3802f899e020c01782e3047d02d633a93b50b8249bc0e1814d09aa122458d906709560ecc8f791dc80b30cfc02c80b5114e0164931824e8677021c080885c849f016405a8021168202d4010833f0bd22dac0048ac307ea0aec10784d70d2e1d1443c875b067621ec3b286f9049e2c8c5b488990af622922f4c1bd0aea4bdc08083d31ba62c8a210c4d710c611f4152927680b30cfc02c840b016a1d2c886907f08422c9c551924510fe1f9c39f8a5a8843135c205842107ca41fc2e385e9048e4dfc07e81c1029a0aac0a38047094e19f455185af20ca491202cc0b5004229ec02c9013158616bc34b90b90ac22dac8098ac3248a1dd443c887716d1016619f80b5004201622e6c4b502fa090c9ba813e80b3135c53d92450b9a21e443f8b6b20521f9c39f8ac30b3631f406d85c1078a0f942d6873b0cfa4a244258963048e014402c45cda48a1a5c43c879320522d0426b8a7b039a16b41db873b0da619f42e68ac32722532485c906316d202bc2ab815724f917362cd8c7d109602a463483c500a2153a240c481181d14be222947289fb0ad401990d0895f532c81f8aae86e30abc0199466867f008405a833f095e0ee41b844af816a0084885833e89531c349fa857e86e30f84500433f87c22882113c8a9279d02d601080b5044e4e6c19f4341a3321ad219fc4a9068209c41da8287248a21ec3b2887920521be41278b2b178a0cfc81f424f8b5e083c26e8559049e0dc2254c341248a21e48148bc5207e19f4369827101a60ed4596889b11310d0606380d3159a1a5c9e5887920520ed413885ad018e2ac41fb83b7154a1cec19fc6d3113219f444d424f895e14ba113c61f016a0084113824f022616bc922887f0fce0c1e265855f0b99093e1da821f001e15d41f08a0f248a21e48148bc5076e19f43698a0309ea4d0c97a92f7296e443c8f7933b0c05089e30f91a1044d02d601080b5049e187c44a81d3147d093e01080b50c3e093c51f89d320264bcc534424f8c3e089c12793b50b5a0f84514856711ad093e089856107c233c451484dd0f15089e1f089e4817b17048c084fd046502d60108307067e187c1fc85af248a21e481487390da61cec33e80b514d21d5452e40b587f216bc922887920521ce439d887f0fce21f43e1879311021a5c10782bb0fca132c360867f05761864369867d07f216bc2e6855709522a0c27b8227017a02d41718341049d12a626b85bd02a6209c52e84a90cb24b5a19fc5af11250c1e01083e10d2e0c1c30f89d2860f16bc44742d98b5e174441690292172083c1fc81730e72314c16c403b8c320cfa010c021114218445ac803b060e002455c88a7113e2cda308c021114200ec18381bd0aea4bdc08083d31ba62c62183c8a1004200ec538879b1572103c80981cd166e31f406d84d70c222d642b081730be6236433783068c232284010803b0b5a103c80981cd015218445ab479b807622840108a7109ae22dc3cd85f30cde2c6245bc77516ae22c62de869f105a15ac5c948a1807622840048021114e22c4557832d05761a5c81980e9116b226455148b1804200ec45088a709ae4d9c1968b11115b024c9508899287a4b3433788aba3320bca453c4d701ba4b3443148a5820203f4939810d06be1962450c88b004200ec450842b248a21fc44087e70fe6229c20788a5202607349ae48a5958e15844db48a1914210ac922887f0fce229445188a7947a404c53348a5958a404c5a148a181520fb434b93d5074e28f2444c0dd0d1e529423e45e78f2640a444440218b1200ec01080d30bce074c55f922d10f61d940e98271050e48bc55e45e781a6179a06fc40101bd179e1da83eb0b5e09c426b82870bce2e4c4168793044a40340578157259a050c0a380fd0202023401488a904c24f3c0aa83c51afd179e2f385591676227e916866190ea075a2f3c56516c5008601d81d30b1200842f38a3a8c6315ac29840218b1200ec31884d707d61e6c5c98661004220aa3cdc56b0abe29da0a9d18302fe054c8ab46618b5e4362318c03b0b12135c3308b930c62055c32e82f48cc30fac415882d004320dc43a90290fe60082318c3eb201a1e443c9879b10ea1fac4398021882a0e9c52c87bf0e8a19bc01042e584ce11f2138c0dd08021a3c13842c781ba0fac200924f0c620f5c16382e50d2219843a242e581ba135c3478d5f2336198c383871305ca00f244dc0fd0202094c1bf889b055604dc0db82029133135ca354287876a16949a6857b207a024c60140d38aea2102063d0452566034c0638286908321040c388989137135c96693e2913321040de808d040922562d688938d2e223e2b590b8911716bc2a141e38b5e42e49ea874503c65312444cce30f7d03362d78b9880e70ce4916403b8076162403980cd166e1af4031888920262ae2444ca170d7a16b43b5d22d0df221e4a5c8793025252a2066c589007601cc2d6863f142d01ce03983b5019a100435e88890ed62782444c0730e561af2443c87924591dae916850110f101ce0398a0b0ed6044c916887503ae46844f0476b8b5a282c20785750d96278410781d710ea13d43a2874314361bc432d911d2162136c58988070cde12c4801407380e6044c395c5ad0de7)))) (q (q (ReplayFast.packedGroup 6 0x53e1a5809f029e19d429f46a588b240b2167c9fd140a277416789ca829f053c29fc1130b5a172c01c8686829f0d2c04f840d1a9a053c33486630d4a0f74821414f8696027c20685c7048e173c142814f0e4602743b894cf1b663ca43578f370a7e3f54601804d11b1053e04e834b013e171c124840d048e173c1428771299e1e3c29f8c03029e17241bf90430e2a42843be453f8f0a14fc6d98f3508e23c423c7c6a9261a1e3a447c71906fd222620693c70485049e02281268aa7041420693a7038607042a986b785561ada381c08f0e05220e2fd919307ae0d146638328844f100c083810904ca089a313c3d70792189a413c3d707922f5a313c62723251f9626583808f7309b498e466582a23f9c1be436986d219923cdc7b923e10a3634d828c8eef0f5c8ff415187ae05423b8c5cb099e42ba3b6c4890aa51bbe0848107081a086415b82b5063609b444146b78592419a1d5c4e1075519d6206867524de09349f385528bf717ec66845efa6ee29422f4d48b06fd09562ca8193087e147a04fd293001e4ddc2f48021013e003c01385ef14a21bac2af83ed0b5a26dc3ab882d065a40a45238a4904aa51222f7c3ed0b5a1b242ac882d0eae40a4196944926a6291c2f78a48813f009c2f48021149e003c2af809e8cbb4e7c00545e9801e17a401346118b5a2eea2f4c5ad0ed9178e6768a4e8b534a9c089458fa3be00f2007d293001d1406337873089cf1adc35c835d8cc6031218cc1570cb901968408064858b0fe4308419f87f2067a091c1230d71093e108924510f221f443f87c30f4a0c62007c027003a003a0d9c01d004d027e2d68776801f009c010800f02262c1412785ad07da132c85e400f8042009c00786eb0ade209c0a9809f0b7a4ed40d993650589027e20086bd0d1e493c06e855509ae4a2404f8146858b163c9228a910d3e21e20d9d3b509ea293c54b82c50ad606ca172c5650ad629420c1c56515d5003e010802705ca060c00784d726ca22242c7924515220ce4575400f801e51f49b4418383a6060a104c4d71111060e93785c108060b942d6800f28fa42c43f487f110ea1f9c1ae90ef076a15d40c18235019e13540dc820900e248649c2435d8ba23a4ca4242e585ca2c0a17ad499094d0b9616282e506ba2a5a172c2f5149e255445142c587c227d2127c32d15c20b9457641b389ae06c4200924f01ba0b140a19255028d06c657484d707f216b42e884cb105a1e4c814873b19c63bc205ac5af0b562a62013c0270b52093c2738ab90a0200845788977016a074426b88630cde466c34893890e8a06cc0d88339062d16a6010802715e2191450b4501804e093c05a88a70d79139e1278021004e2bc405a8c1b01b2167c2d4813d028e03a4377424f804e093c5aa92630169093e010802715e22cdc1278ab9067f16b41a8424f804e02d41278a1710b22c62127c5ad0042009c3b08af0804f02d49318021016a0cfc127802708f62eac3c583b50a024ddc2738abe8a03100428088790f3e1fac2d2d00b177e255a273cbab09ea2af223dd3770d790d5621d80d0804f008405a833f049e009c57a934d04ce2b62013c3b5004e2eac549856506a9009e1f683b513e21af42ac85e306aa05cca3f8a930cfa1dc4013424f95e6093c5ae84f51c65093e23d8bab15760ce43a284010b5a0ed4280879f105a093a23dc00f1c650d5620084e7136d0cfe05a833f269a15ec2d28c030cf217a42bd85a5269a300c2d686790de213d4089855f10bd0cfe19f80b506aa1e6c23d878b26ee2d8a23dc5ad0aea11ec3c58b3b06a22af23cdc0b5067e0d543cd8b3b0d82286a3cdc3550f17159408746c18666178a1dbc66f2605043e1f6810e86ab16b41aa86c116ba4d342bd85a51806024c98781a109ea0edc97046c1a33a2ce410885ad0d822d7c2ac86c909ba42e4971882b0ebb12ec40346c186aa15d423d8abb0aca18462d681730ba220ac41684230f260b7435143558b5a1d8450c433f804202d45798ae506aa0cfc57a934d0af6169460186790bd3374c049915f261d0cfe01085ad016a0cfc2498af6867f0fb42ba847b1526083c19c865b03ae1d0c86b93c107120cfa1aacaf313e251e42f1433f8fba0b5c16a8bf485eb15d423d400b80c2002c11142c78b5e16ac55e40b5816a29c40108af10b5a0b1c5dd8b58858f02d41638a710b5a0bd49538ab90eea2d5c2de813a85eb02d42d6802115e21d8450b42c7804202d45788b5500be29c205ad2930169093e3ae823c816b008405a8a73049e28ec2d78a4b04b6273c163835114c9093e01080b514e6093c67882f4849f0fb4525810f887626da05ac021021e02d209dc69f027502d605a8af315261bb41d38424816b02d4087c5ad06a902d6579810f18e62bdc3f887e7276a228c57a4059899e2862010c02100b202d4127833f24c6034c5af80c7157616bc34380d3076f157c5af424f8042016405a824f067f498c5aa424f8c3e468450c8abb0b5e4bac59c86f30d7902d605a824f09ae1d2c2658f32849f02d402c802116aa29cc127875916bd093e0e98abb0b5e1dd40258b5c847f132c2e980b98d3e20b205ac059016a187c53880b9157208fc3ac8b58847f016450b800f25d62cda05cc05914e20ffc05e8759022502d602c802116aa29cc2e580b50eb202e205aca1914e6003c59c919d0b8e) (ReplayFast.packedGroup 6 0x5fe40a8640815b4d0c1da840d036e07cc12687a9015a40b208ec025029e0ed437486e3023a1c640e280970189053e012840d25ea044c1da85ad06d208341058177030e06ec126879a823b1bac374840d04321c4c04b82b700fa0b3a056c5f10b2a5302022c37f008a09ec8df85fb0e59018e3798a04804b005401284010696027c161924e802b005401286bd0072018c67885ad092617ba031c039004a0d2c04f801505a21af42008c4f015a4ddc2d689c9146a1dac03140ad8bc628fc834879e807300941a5809f05861004927802d8eb21af2012c025005a02b400a834b013e313c678814f0b5a054401c855f023905462af8a52829f009400a834b013e313c0568cf10b7a00b42ab84e10b5a053c0a8880501ad054611f8a3e829f16b451a81238fbe076a08eca4306a229b2056c34b013e313c016942907da02b4087c5ad01af10ec1c740ad805a0054172402d804a16b41a5809f189e005405680d70ba220b481492e3105642e40168a6907ee108c3b084b90e760b5c16e89d309ae036c70840d79492293c1fb89b302e60ccc33e90b91392291c34884d711ed02b62d680ad021e29a41628a3e815b20145248a4f146a01fe3dd89b2804b15ac24d8025015a16b42e888370fe631cc03f40cb89ae0dca03fc015233e055c2e8882f0a920d2c04f885f00f20204065803701b6135c03f81408197020c4fa40ad804a16b42e8882d0f26005444b8ae9152e4bbc0d889f480ff040c1324079a78607ba01cd377150900de16480ff0912032c05640338b8231a415140258696313c04f40158696027c1428014802f16b41b440158696027c01985bd189e1bac2068219002a0e841d98037022e041467884eb09ae17a401280392306092c3cd85950b320a3403c851b002e19ac1b2836d07ba4fd438783750942050443384cb0a5101e639187110e4a1aec37280c48073086420686eb0766041427585e909ae00949e39483043a217200bc5bd1ff2401400b84a2806f005401985bd0696027c375840d043200dc01c824d230613940bf81530482147c3918725000210f424a84910d7500e62de843f032641dc28f82731afd00de1a5809f081a090c1a5809f00661bac00a83b3006e0f7c089840d278e0b248d6803900f2064491f948280f3039c08e8759139500e61a5809f00661bac00a83b3006e0f7c8d687c9081a4f1c164821906021c8c39280390322520c60184348073039c77d8e451e8a193470386091dad00de2de843f032641dc01c40158696027c01986eb002a0e0c1ef8037020a1f2403c918307b60224144807e80f3041433786eb081a054406b832300f2072c0bf837f0536217206bc6eb07920df410e8226806f0d2c04f80330dd600541c183df0cde16f410c80d7020e042412688af230613940bf8153048209bc28f803709fa000424a8097029e048a06bc34b013e1034121834b013e00cc375801507060f7c337840d205a165406b815322ae4dd4113c8330569035e1a5809f081a00cc3758151205a1654337803709fa336c06b80790652071ca178dbb111a3d1200ac34b013e00cc2de86eb081a005408282270496165412a866b06ee477419481c7068a4fd426586f10b5a52e212ac34b013e172c0198015020a10343758275044e460c3cd828d0496165426b84eb0f92095434592b1018a20741bf91dd285e12a42869169086909562cb845920424d3a113c34b013e00cc00a840d0dd6041427584d702a24f1c1e4862723ba0d0c1be888318063ff49ba87e4802f138c06240158b7a1bac2068015032249bc175822706fe4f1c601853e802b16f4375840d06de00548c1824704aa190200ac5bd081a09cc00b848b01ce0f5c1e491dd279e4ec4601801521ce12aa1b7c56f0756173a1b1d355105900962de836306de00946018bf10a3d19361b1836f004a25622f4c5bd087e064c139853fa7d6147a294c5290abe39447f48fef04be388c05086130fed14a65308b2d155215ac21243db8d6e00a213ac5bd087e064c13a882707b6147c271864c89d715bc1d585528917222412684e502fe17a21efc6eb081a08642e3856f02a60004126876d181d0f6e21f8193273237e21bac70b0e790da62ab8686824f2ebc0a040d787920f5c1be882705920f7c20682b50dde0a24a2b8028812f0a2c33382b480731034139824280670d2c04f840d0b9600cc08284d7007219bc1d986fd0e06154c2bf80970e621cb42fd86ff08820d1406b88c30d421a9206bc70303a60f241be90c7176d025e37486e307ba071c46140398066074c26b834b013e0414142840d0072035c04b916907ae0f2409391c3176d035e06b809b1d1e52349c740d789ae035c0a1431b88be3f7204bc6e90dc61c5c38d81c70d7100e61a5809f0066041442e40338696027c01c83b30b960da401981130afe1f2418d87b9012e0064036864086370ecc33786e90dc6071c85b83db012e0a2c13980470dfe14a433b4033876619bc20685c71a9a173c81680330f720c7c18d828b091603148ef436980720ecc33782b7056a47bc84c8784859f1b8c1ba8368829f0a143848715029e093418f84eb018a1ad20a7c40d048640b400b86650396039c1e484eb0c9a4a2201cc2cf029e172c01c857f1e790b3e0a7834b013e0a146278675013a3bec6dd94cf0ee217544168793059e020c7ea833314b9)) (q (ReplayFast.packedGroup 6 0x203c9c283bd093e1c3c5898fa51b8611947ca412b80e6064c08984dd0ab2016c010812b0406055c228420380b6512c2e0917b201e033c1e28261048635ac0358203077a1dc202dd44b00b606dc3a8826080b71034320824702ea016c2ca8466832700240394191865a02361f3822680e7064c5fb819100e6023410685af001e03340158b42811b064c5fb808d032201cc0078a11144628a40c1c3f5041e0cf40c14193832201cc0c985af25d63a4c5ff8b4e841b4bac5a44193832601cc046820c832702340c9811283e30f8459d4193832201cc0078193019a09945a1419380e60234007826514450646039808d1566279c0c88bf71596008c3f487f110ea20043f387430de2092c0de89e7081a431407484cf1d2617542c08557088613020c8c07315a2023439589e680e702340c88193284201cc0078bf71442072e9758b4080e7003c0e5807325d62d120e5c0730649064e0c8820f0b5602340c9802127be1e443c98875105a1b2408987430ba2174c3a286f10aae447426d84b1100d064e0c8808d0a1e044ca1081bd0b56003c0e58b99099e52e4378857512ce064c58841cb8b56003c2b28575037a109442f87790de2259c0c9d30b058106460c98191004216ac04681cb04822fdc0f88b9484eb49149168abe839716ac4f289e10d2e2fdc0f890b88327064401083e7081e16ac0468193293609da0c9c9df085627820c8c08d084e044c2d58427011a07c434341838746215a046c18302a60644931820f0042072c046819316b9023601083a325ea0f3c0de92f70b5e2e1421281570aae4adc046820483970084107827516ba072c5a44275841e09945a7835b16c509969169015083506460c18153157a2acc21592631595060e0a9818328420082046c08d0cb1060e93181530b56099413a81830a862aea0c1d2f7020206f40a980210b5615d41e98dd303222ab40c1827a8323054c01085ab03220cb413dc6dd19f509d65668abf08562ad2132c153004209564a086c884974bcc55e424195624bcc55d423b865a089e1d18838841b498c514420b899e278a0f8c5590225073e2ac850a8327064c1e641cb90322dd20d7c3a30a99064626b8021157a309c434887503220cec55082ab2599067e2ac812a83271fec5a44191a45a1d0c55f86f109d20f2a0c1c32d153d054e0568bb7020a06ec0db815280c71ea4031417f8ad6157c542415385560eb200bc39f2459003e2d6834b002e003c030cbff060d002e2d681d7138a4094108823d04a2002a00bc02500c222fc2bd86eb076a062c00b84f505b6081c0a981ce80c300948d0806082ef0fd42d7876882df16bc21d814f885e174a030c0170b5a01840a78aeb15220ce43a287430c86060c54883390e8a0fe42e88173105a19c4814811d0daa0b620a7c0610b5a00940a78ab3255e2ac41f68354829f01842d6834b004a07441fc814f00fe155c0b7896503221bc41da855f169e353495487390e761b4c33e81930e5905be030814f0672067c32d85a4829f00949578b490672067c3a1892320161bc40d08ced035e2d2a065c66d19b502861fc8793205243ec111407f87f208442e892e325c220b43c9902918a6088c112800b0e721cec0b780a10c3213c40018bcd109a120c3414061829e005c012806102ee01fc4ed92af152e032c547407f80fe00941fa817700c216b400b84d7076a05cc2e8867d105a1e4c81494c92976047405781570da60bd203fc3f502ee01840a785ad002e313c03f89f482ef01842d6802504221744415882d204a40a40bf83f70e764abc0bb85d1105621d4812885f2016048449186f103422b340d7d099270905fe03082c482ef1d5c29881772015018600b806102fe01842ab814f002e00942b289f7255e135c58181d710ea0ed43a286910abe2c246a684e7035e06c62659002835f1aac389819280c3313c03085ad07ee159406b8aca832719bc33486630c4e071c2c74061829e01820c3c2db254209b40144061989e16b42b2818706a2313c1a58025076a0fd42ab81d1133a135c2af8b7500c21e7c3c99029299252ec81f8bc5015e055c369867d05e901860c886f1201608f40d08061035e154418b90991245064611d92490cba1d0a0c3c351145105de16b8386829f19140bb814f002e4bac0bfc565153105de00b8183029f005c0a78a91189e237454b414f989e4bb41fc80170b5a2ba42e8885f217205cc41686710c8640a416c86bf26a5047681f94cb152101161998a9e802f005c0228025176e06ec0db810505562022022c025002e02b41da8bb7037606dc2068105008a08340c3879a808b009400b80ad076a2edc206810503e64f1c1e48044815b2edc0dd81b7020a103404680930f3501169e387770279005e2068025076a02b400b814f040e06dc022809104c20934164806384de0c8c2f8829b0dc60dfa022c025015a053c00b840d25ea044c1da88bf0b5a011408e8f3d0ab2018a0a7c177030e05fa08ec025081a4bd40898017015a1c4c08e814f02ee05fe0f88640829f009420692f502260ed405680170e261ba4903811d0dc6071c10385c9036e194208ec04722f2157c33b4017804a103497a8017022502b6012840d076a08640a780ad041a082c0c3826105920d9c94f40ad829e00941da811d268605fc22580ad1b763c9c33784651e8902b60f9826f0159) (q (ReplayFast.packedGroup 6 0x3c393843a80e701cc327807307d20044005807f0226028498986d30b5a25c2050c5750f1606c4502407fa6ee01ce00886c100c2003c05a89f28023002c5cd807300c2166c1e48c7d02ea512c06d800f09ae216400880e903ba01fc56e80a1003a2d72050cc2727e621a203fc1b315f501ce005859b079231f40ba944b01b62e6c2e0806100e616b403f80e903ba1e742648147010e4a1c08a407fa0ce00a4043813c80e7002c5cd8061001e16b40398ae709f62baa039c0610016166c1e48c7d02ea512c06d84d710b2004407481dd10062b62008d067101604fa005c00b0022053c0f9807e801700440a7807f014201cc005814f00fe02842de84d70b5e03a407f8103021a08f4971879f0aae1e4c28380af207610fc01484e50fbd028603f800f0022053c00580e90a7216bc107800f047a4b8c3cf90250f2640a428380a127be2d24a0493b30e7502860508b6880ff0044030814f0b5e003c57d8ae900fe0fc426b84cb0ba620b43c9902929921cec48580af0cfa24da0a7c06100222a5c00580e9099616b43ce40d18126516a008c00b01d203440a7823d204a075c068814f001603a411e90250fd2096c008800f083628320a7c01101a216bc03081cb13de1c740a781cb81a216bc0e580610022003c20d802313e50046068800b002203a42d782748023004406881db00c2222c57241db80c2034400881db0483132c0f8401181a2002c2d78011029e072e3f887e7071d053e030800f023b106c57340118022018420d87eb0f26403481483eb0b5e083c18e82790239013e2d785e6802301840078adb0206135c0078dd30cde4a8418f86b50be6519c2ab824b0022013c1af40d180160344074823d204a1fa4007814f08362aba0a7c23d204a1fa49e083e9082a1e7c814821124920e243ad82d70f7d01ae00781ca80170184035800b029e01fc0f9c25b00c201fc2d7800f1442043c9ef82631451060e26581778b5e09020a7c9e50c8a2a5a005c06100d609dc2d7800b029e096c0078a0d099607ca0a7c00f15ce00ac4f7400b84ee060c035817703a2053c27683eb0b5e132c2e9907b001505de007814f02ed07c62d781f082ef096c511856502ed060e13b92eb00c209dc035800f030627ca13cc35310ad09de030806b04ee277c3228a9084ef01ac13b864f00d609dc13c89e70af627740d8c66f036109e600789e307d24aa4613427780c21b044ed407f95d24bac4fa40738b5e16f400e84cb0242174c05c8b5e80d701ac03f807304c716bc2de857b099609062e9879d217620b425d87df09b64bf2090c55f024101ce007807309ae16b42658aa5048242ea03fc06100e62a5c2d7806115d2003c57d84d70996174c41687932052532448580af00fd053e2d7814e83e3174c41688370fe61e4ca54900d041e07c2120c6910481097e1f585af0abe15e43de8da483b7003c573842b004d043e3c9882d0ba610bc3c84073801e01cc29c810e80e7135c06885af00e605be3c981da81a301840078a95016b132c131407f9d9e050404991aa80d701ac03f8433016a03440b7800f04be2d7407c827589961e7212fc4d70abe2dd426585d3217620ac34886fb04830904053416f8aca034603f8433001e1744416879301a22da456585a3015e135c0538b2a81a301fc21985d1105a1e4c00780d127be2d04a6480af001e135c053885300fe2d0403584cb04bd034621985d1105a40a40078c27158502d6030800f152e2beca108b0280ff02d4068827502de003c5a181d10b5e159403f414f83ae18340a7416f87d6106c0b787e884eb0cfc068411ba04a046a115c66f27dd034600780d1155e2acc5e4902510ea08f455985ab04564fa42e9422b801e250455740d18b5a03441c7411b8fd2106a068c11b001e2b140689025045503462d5882b01a108ae2d58211001e08f411585d10ba612e4259874510f240a45e684ef095d08ae1f4843a816b01ac1158061016a092c08d838e84970184007856515f908ae26b8061016a092c03080b5001e2b9c54a83e90ba220b43c99029299202bc0a0873b012646ac6718f6080d7155c007806b0866135c2e8882d0f2640a413a822b184e2b2a13acac3168234e4a64406b80d6046c2ab89b68497046c2e8406b8aae135c035800f11690906950866f05e501ae2d785d1105a1e4c035422b9a72168a039c5af00d734e4a54406180d6018403981930225089e39a8487226d083619e83a321f1080e19e83a30a3907ce1f885af141e174c4168d27106d07c61f7830b069a10520d7c247048616540848107021a17f41028207002230b20bcc64102f2081a0c9c571032504ae922820f10f221d4216407382560024007806b00aa0084030857b0326498c0398ab50f9a2d2a039c33d00e6083c256407384ea2b340398880825701ac2bd819300c2003c2d6805500122afc59e92630bb62d7a030c5ad00c101562de82fd176e041405680370256165c0dd81b704c207cc155843f00aa202413c419389c2207a0c8c20f103104ae17e8bb7006e16540dd81b70bf901ce3f981ae80d70644039812b00d6107c10184cf03e216b431b419180e604ac010806b0326284450d92450d2e21f43e1841f14520cb40c891130456044a101cb5d25e62d22095c05b00e501ae0c980730b82016c09592f725ea50dc1e2823309aa01ac03b81bd17ee) (ReplayFast.packedGroup 6 0x16bc0b7930080b301640138021024202a61d4863080b3068c09085c103a21624013802116be09ec2e380a909c216b402c8a190ba615bc415882f019221d42a480650ad6020c3a183a51b7e0e5c0f641a38242009c41f802080630a4401841218b12009c0108121001629dc0d180bd147616bca10804b14e9068e090800b0b12009c0108a7303e628ec0d1824114c9068e2c48121001608d40f98a73034604840058589004e00840f98a3b284229d20f9c5890242002c5398a77004e008411a80a918fa29d40ab81f2846b1624090800b14e608d435e84cf28e242fa005c00b04a61af2090c589013e048412a92631476067c4e74255804e3934090c027013e16240108263024228ec4e785af04b63a4a090c12104c6009c04f802104aa097c36285890af6133c13b425f8b12009c010825f13c109de3d5900284ab098c04f8589157628640cfc5af0de504861318027013e162401082c7024209540cf860d1d25098e01385230b120084146827704c50a3604f8589004e0084132819f80b2067c5ae42358b1208d44e741218b12009c010809f13c2048450d427d905a20dc3c987f3260223f41e18aca8347009c010809f0b5a096c2e984c90696086406e868f10c64a2485a8cb7090e19bc35a86910d3a50b43298279148502d605480b4814314f498040278346094c0508589004e292c13e8a930b5e4c043c9882d0dda174213ec0a10b12068c1298a4b004e4a9c57983a90dda14c212bc09f14a502860d1801d004e16b4050827d0346007415185ad01422eec013828d157e0aa455d88fd0fd2095c3f842a989ae15bc3a5856b09963fca146c1a3003a0a8c05080db0552135c270802707e616b42b7856b02e6174433e828d10550aa60d192a7003a16b40508bbb004e0fcc5ee8b5e854716b4050802707860fcc0878c4d157a4a9c1498b5c8143094c1518a3b014216f404f8a77030715bc0c142a384a616b495380d714e502862d7802704a6028453a428da5122fba0d1c5890346009c1468a4b07862bd41f985ad13e21bb44358083105a20dc81487f30e7223f43698af30e960a8c089856f1bca257c1dc809c854720fc525428d80161af45ff81a30b123a644f8427d821e4c020d1c27d003a0aa4322828d004e13b4108889d139e282c15185ad07e615ac0b992e325c2217c85c867f0d02068c32184bb097e4652154c01d051a1af432282a38c22273a146c47b001509f62d6876104fa00740138a1b2842278213ec645049600740138a1b0786273a13dc02714e60f0c5ae4255804e095455e4279981e15bc2438e8d0f8d09de848800a84b3274c1e18a288497404c00542358d7a002a00ac01513a1073e400922b0b0e4c820e2c0f102b506ce2b783b90cde1cc439786c70dce09640e24191a22e484c11a415183724ae4014413fa4865342095d0a5241e01dc12141218ab225fa04fc759013d02d62cd83c518fa036c2e6409f84a602d42d6812b004a027c0a481211499027e129812b26ee027a095c12b07e604fc05a81490a46094c0a8825309ae02d4154814914924a9c51a874b0b5a148c0b98b93105a1e4c3e48ce3088a3e520a4d10d0f0504ae09f8253004a02d4953874b0292064451a8a4b025629220c8c0b5254e094c0128277039d02d61298025016a06cc0c8810b0495064612981908367094c01280b50366092e9bb8a4c8367094c05a802514f628f40d98127113e299a0d9c253016a06460d9809e816b02d41298265149e04fe2d68120824f041420684d712260b0c06e847d0d36049c19140b589ae02d409f810b820a215205ac253004a135c2918191020a0bf45db81450286162c2cb81a1008203741258279021616bc05a8886832309ec13e8253051a28fc0c88a72851b09ec13e8253048210ac51d427d84a629a451c87cd14c909ee12984d701ba1a3c94485a1048e068413c825b0af1073e886878314b2295c0c88a36827f166c1e28c7d02ae404c06d852304a6073c13d8243043a04fa13dc0e9096a29ac541880314e909e61068a3e84ef037434784212365052626b80dd0d1e11f44318149028d098e53b826514e5096e4158875248a20dc3f9882d07e629cc3038a3a849729b41068a68813f027c0108a4c814f1a3c06e84d70496374c3378341014d094e00582530802493c1eb88fb0411094e453800a8363007c0d840f7897603dc07a880705ce14ac36184de83630ec412986ce83171a3c23e81b10412037426b91c9216a21240c5857b2979035e1f680d684971a3c23e81b101ba472a0f9cc270dba21bc3e882e8802f1be400b41db8b620bfa0e5c3e729a900ce678803281c3155c07041b190c6214a0bac5b10f6502f61ff80bc829f009c5ad403983a200e204fc34b013d047682d827c822b0dac76740b587ea1e4c81494c917ce1cea024d2cd009251aa03fc3f100fd028608793de80ff16ac0b8801080c30184039ce1305c637aa030cf710bc23e7a005d263001500461b185d0801701cc008800b141e0d3c039806100162ba40089019141d002e0058073001e0184008807f1d3201fc41590251a3e20b4814882b10ea2bec2d68c2729962c0c3699313245a2c1203fc9f50b5a1d7c2d6875329961b4c9898121022501ce0398e9900fd01ce415902500fe01cc0308d1f001e20dc3f9811c80ff0044039806113de01fc2d6838e80ff))))) (q (q (q (ReplayFast.packedGroup 6 0x157c35e942101424bac535404b80fe004400f9421017a044c2b585af0096275205ec523293901fe00f801107e601fc2af81130ad600042d68557005615942688a410ba619142de84e1105a28d481482190b8e1ce460786d3090e2df40ce407f8022007c015856b138d007e008855f00150046010801f002201fc10785af07e21744415882d0f264c049ef833d21721f7434882b9118602f203fc01f01ae16b403f40d78b5a007c129801101ae0e940738021081a1d640718105274e00ac1f985d1105a09f481485bd09c215bc11a873881cf00ac2988a9681c700ac2988acc81af00ac51f83a30a61004600f849b002101fe85c869107e605cc33e84d71c9d00460088253005600842d685d121724b8c1f9882b08761a440748423147e0ae49184011842216bc1f8807f002217440b6815f015220aa05ec5af0ba220b4814879304a629442de828304ad02a643a9025047a402c3a2874304a203da01cc2530056008451a809f117a290a00fc039003e16bc2e8882b105a21d491688770225007e01c80a9005616b41f981730ba219f4416882f2052152439c86d301c61af408984e10b7a15bc8158ff902ae2fec0288195003e039c05e80d7074a03ae04181ee81af00ac03089de817b00ac0308a388153038c005405980b20082037c18902f100e62d685d1105621d4037922d007101be01585ad0ba220dc3f9882b10ea106c91690b900161a440378b9707e605cc33e874b26522a9a037c02b04fa28fa02cc3fd0c922e4a01cc6bd001600ac2d785d1105a1e4c98094d127be07fc9768a6a805700ac2b580a9005615ac03792a700b200ac01c85ad0042174441590250216050457d406f805615ac03780a9912e00aa037c02b0ad601bc06b80a9005600844698073081a016401c8167022602f45a084cf0baa20b441890290efe07342d694cb02e61b4c01780e9274e070c002406f81520164015803900de159c7268b6880df035c054802b0042234c02c803902ce044c05e898316d22d040e685ad1146133c0b9882d106220bc340867f20521dfc2a494cb0daa42ec42f8695057a020c017807901da03ac0b4806e81af02a402c802b0072393451040a980b200ac01c802111a602a406b8ae70ad6047c46e8afa823f008401588d30072016406b8ae707ee16b41ff8409029a02a40e881730ba220c43bf8167022600bc074874b21e615bc04e811e82cf1d64015414d8152008401588d300b200e40a680d715fa2b9c2d5856707d2195a0a6c0210056016401c80d715f610241ff90f315b5035e32280a9804200ac4698059007227cc0548a210e4e0a4a054c02b0072016401088d3141a10242d683f7253a0f5202cc059015200aa039c10727cd016601585c10072008402c840907fe234c1f980d7029a01cc2d480bd0e9643cc2b781910ad605cc7b98fa305c22b5a0a6c0d700560f0c02c802107fe10243ac85a9017a43cc56f40d78b5a1d84010802b00b216b45dd85a907fe4a9c20480d721e615bc37d882b0ee2174a06bc5ad03a25284a6e4059805615ac02c40b381ae113a039c83f00550166015802111a6016405983f302e616b42e8882d20521ce436986db022e00e407181130ade13842678f3d1e523fe435486b117f6126479c8f3500e6183c31d40e38b5a1a1a059c3f30b5a174441690290e7220bc2a488310efe05cc08b83c3004226745a4867f25ce2c0c20684cf107e044c2e383a521761a5419b8083296207bc0d281ab02ce1fe405982e680b300ac2b580210056234c1f985ad007217440b9882b0cfa409402c80e301b6027c085884b17f605045828ae90ade01820a0d0c30055038e02c83f30b5a174441690290e721b4c0b9867d004200ac46985c10072283c41f81130ade138428b84cb17f6018424c8f2880b30fcc0b9867d0b5a174441580210056234c1e1803903a209645a480db09ae042c4258b0317f610bc08a402b804201641258025005616b40718a7b11a618fc53340e380b2133c125802b004a01642188e4d149900ae02c80e30b5a00aa090c2650225038e02c84cf07e616b41258059022e00842e9882d20521ce461386d317fe044c32280e308120ffc05e90f3148d038e2e082171506293c81585c7000205f40c78c0f089e12240a640d7849a4f9c0a640598b5a008402c825301c6035c09085c1004a036c26b810b149a294c0d186d30dba2944815885b062a05040448a468347042c3118a4c81af16b406b812181c6016406d92a704a6008454285ad117a293c090856f09961e742e990bb09ae03a44158691097a050437d8327053e42645e98fac824316b4129802514f60484541416f81120502071c09f00b30084125805908120ffc0718325017a27242d6816f0ade43cc37d83d482df16b400a89d502431d7c61340e380b2092c9bb8e4d1391016612589d300b20c94071856f0996400c33789ca81c716b400a84fb13a9016612589d304ca0052013d377001500860138021024205bc050816f022e07cc0138059081604840e8858900420d2c2d683c307e63a6455e882d0b7a40a439c86d303462afc2b780e309c240ac0f28ff882df0484013802102de07cc02c81210b12009c01089e1013e0f0c55f82a9157908d63698b7c83e7009c02c812100424a9c05e883f022501660908027004202a402c81210b12009c0108abb02df) (ReplayFast.packedGroup 6 0xd8405ec00b166502e604992a11ba619bc051c51323de1e12025c00b251a2b4c2d8804a80ab002c9468b2909ae22b2025c00b07da2b5456986dd0041009e946804b004e002c1f6807f166a002c051818b00aa2c82051c00b0476062c58b407f80162ca2013d28d00fe012c0138265013f002c59a402780162dcc580818b004e2d1a03fc00b1556012e2bd84d7007100be005802f16e50126074823c807313fc02480d0804f083c2da81d7204a21d4805823d0e861d14295875c8037002c0119013002a044c013801b10d221d49228a1f084e002c5138a310dba0e8c04f4023802a044c2ba80270072008a013c57500fd008e005802320262d3400a8113004e109c9798b60804f028c011c015022615d401c8015022615d4809802325ee4bd42139437078a013c2e0823309aa514401383a10de2012a050c58d0c05008e8098015022615d4011807f830a4c4c11892c918c20f1c02680cf014205440dc807100fe1c149c240a380162ddc5838b6d1a3e22143cf402d8016028a011c00b00462bbc5808b0b06665152011c00b005a347c81287e90046028e5a38c2716a10286a25820522f6033c0dc409f8016289c5168727142a27ec00d8a31042221bc4398781067a1f443f1407f830a4b242b884c3040e06fc26a40778016427a035c37901c201ac237846b1f9501ae23b94ae809f013c005905e80b7002c571405980162cba027c00b145a28541968a1e80970fb446640398b8618d2013c1bf00ee4e1200dc00b0036289a00ad1a11bfe002c013801500b600be9bb8b00804f00542ee800b004e0fcc00a802f00b6234c01c8aef07460ccc41c4039902e009a017c00b004e005419e83a300b6514c4fd402da03221a2015c3f3082620442c187ce804f002c00a8a2d00b62c1c0da80f1047a007e3d187a10ece1d9437c8584802b37fc0058015003e053c50f80258016028a00fd1a1003d00869b58738803f002c00a8a2720264bcc5a34015802a0f64005801f143e00845b0808d245a0ccc43c8b3f205242446138b648043107c00a401f803e0084198808c8043002c00f83f30df208ec9d48a1510d2424400d401f8016005420f8a2d0df2404c5a6832f0576123a00dcc27146100566ff800b00364ddc57c801507e6424457782bb001627ec19881cb01e6073c3f4401b80164ddc00a89fb00162c2c30a8af8802b37fc931800b160e28b40058b6101de08441f99013169a0aec07d879f0479004626b80dd0d1e16840a187a701fa153a007c40d0486091c08381090b2a162c3c3400b80420044007828500220094005800f0042100400a9069110d005600a8011004a00ac12985ad00161bcc4ed40158022009c012401180420054016814900420054016801b09ae007c2d7801107f200e4025804f15ce15ac26585d102e6206c416867d0da61e4c490802f0d45013e00f804f009616f40c1404b803e00e43ba83f90b5e083c008804b15f9013e00f80390eea0fe400a809f0b5e083c008804b15fd00be5fd8130805b0054010802f117a007c016877507f20054010802f024e041426b809f00222dac5a28b6f03c6075c348887511861d0c1eb82cb0de24fd402786630dfa1ad43b188e2809f031401e86690d6900b600a8021005e027c1298011005900be00a809f003e094c008802f00721dd402781d511622bf2027c01f002200e43ba83f90b5e083c57d804b821e088c0b081590ad602a45d14039803e0054008825309ae16bc526810f0d4602bc0a180e904e900be57f8a7f03aa2daa016c8bd14fd007e00a8021002200ac04f8ac7003e22f454a401f802200ac00a8253147a15ac0158011002a094c24d8a3c803703741894015805e00549758039081e007c027801b005e012c3ba8015005a00445a185bd017221aa027c02f00961dd400a83f90b5e00b4008802b0ac21cfc9768173105a20c45a1867d0f2640a43ff82230d4612bc0ab80af0da637e421c852e809700bc00a802d003e00449758a66802b00bc2d78039081e007c00880150eea288c2de80a10276006a017c02d0072007c008802b13c628f455785ad07ee012c2e9882d106240a43bf87ff0e7619f43a590bb0ad600bc34884bd0d66197c0cb404b802200ac105402d80721af4016855f00b100e600f8011009616bc05e804f00fe00e4035404f817a012c2d7801f002200545108a0d0eea288c2de804f047e044a027c5610e7e26cc027882c817b012c35e819f0d7a028600f80110eb20052035c01100d501fe53d80cd14cd012e008802b13c62b0c2d6802d0c7e2aba016c02b0022007c0168a3c807318b4749401f803e002c01c882b0af100e69ac800a803f004401585ad0416144400540118022007c01c804b0ad6155c2de85af00fe1384091407f8aae16f404f83f10b5e094c01084cb0ba605dc416883714a60c743f98149082a05fa025c01f004200e4a1085af04a6004403f80a12602043c02540a1803e00e4a1084d70b5e094c1048a6b0996174c0f8882d15061e4c814874b0b462f141718f9a80ff027c129856b1511012e45e82e4807300442b58011003e0fcc2d682530aae00ac010809f148600e439c8c270da629042de84e120563fe45be84cb00a2174c2a9882b146a409443a89230dc21d0a01cc86910e21f9c2e9842f0071007e008801f00fe012c2af8113014216f434f862a8143)) (q (ReplayFast.packedGroup 6 0x7ac0a6813107f2095411d83a7035f26ac344894d27aa1f2c3c686bf0ce21bdc10a40178306053400b8131059e08ec1d389ab0c8e1e340cf82e30025005e054824924c608ec0a6801705020cdc18f819f067a4f5c1198427035e080e1018324863f0c7c09d4329a5ea044a18fc31f0d9a0c9437c922d10f611143b28329245e068411985370b7a136c4144337802e498c11d814d03060e343308742802f02a41249263047605340c1801701ce04ec18f889f06490ca620682470c821654a40431f881a15d487781bd274e4c2c1264017815209240a685b503060fd42138017064a067c37c922d067a0e6c43d4017881a109c1928021002e1b4c0d0813b048e090c9a1859529020932124c14d03060fd410782cf04a6060c15d823b009e491443c88810eb61fcc2098389070a1a5c078c8230e8d02a6078814d037e16d4124825324c608ec054831f06a2060a18fc2c30d1e1dbc09d40a984760fe42da820f033e5084073864721ae2e143f4803502be02a2124c01d037d03c60df814d02620fe41678293047503b6078805a80670fb41fb81788027009411d8131074e0fb40198013037d00ce012823b02620e9c1f688390826044c3f487eb0b8e21d43c9924504a60924098823b006605340769063063208ca18ec31d03220fac0ac431d87ce0fc40b0431b81e203cc1204317839a06440b0915304150c560c8833303450c36079811e80ef01dc02c427f8d224c92080c5c702024d5a050c0a1034504f613f813c8617058c05d8e6522e637da0d7c57b081a06ba183c20b05cf4d149ef42e58b8208ec2de82dd804a0baa134c655089908ae11582e505ba0b9c6eb421b881a1014134821b03c10bfe00a86cb02250bf60c8815d04150b1e11f82c7040d0bd6a07807e85e7053c198819085db05940ca425b84b604ea175c19102c2508410542e988020d14371837a85cf0b9422e8de285cb08ac16e847308b6376216ec47708ea0c6a16cc11f00be0902115c8471bfa11e42318fd883533c0471a84b71dfd052e0a5838112d6372a0ccc647028103e607c82390d2e48220b3c3ed264d052e1c0814b08d6114c6ec414b9ba2117c7e040f790d221c481290110c79035e0d181791356095a050c0d70142007c07b87b10aae15cc2bb8aed12fe2baa07bc74901ee15dc3d740f7803e058c1a581d10332052c0d383a51cae072496a80f6829730349ef40f79422020c90f40d78a76028600f80a101ae43fc0b440d782f226ac00f40a18e9626ac0bc401f814228e40b3801f152217143a480f68143052c0b3801f1522035c97b80a105d9035e55a801f1522059c06b922d10f240a461385b71565052e0b3814b02ce15cc06b81a91566157455a41a98aee059a0a5c57d147103de91381d101ae0d2c07b8ab281af059c3a480d71562059c1f6801f152217149138ab303522ad42b9814b003e2a449228aad084e28e42b48f3c829716c443c888120521fcc9a9814b26ba28e20d4c5b1245a008443d87650f6a052c51c40d7955e007c54881670e9a0fea00fc01f0e92059a00fc16701ae28e42be801f15624a344ef83ed1a3e40943d287e910fe255c20b83a1008a08ac3a1414b82ce15f436986dd155e0ed44af40f78332508a06bc1d102ce1d240b38a3901ae2ad42b68ab301ee277c11b80f10ae6277c51c80830ad236cc3ed8e3c81af158c06b8f3c81ef059c26c85ed01ee035c55a40f7a5aa059a06bc16703522dfc3d087650aee035c559401f82ce052c11b801f24c228e200fca91156a06a407b81670e9e15dc92f89df262203c400f40f782ce03dc2148a9081ef2acc16e80f705b22ab207bca3902ce1d3c0b385b9246e2ad40d480f724990b76930816685b32acc51c814b156a313c2ae8aae8297052c26981668297052c0b342d789a61aea167c74b21fe04ea165c30d04710b1e0ae814e858b08fc9798256858304c441f819e857b0ff45e742a9837e0094a1081ce854718a431786ba8523037434792ca80bb185c1968d4100b90a360da805a8017002c43042838016509213ec00b106909ee005883a84ef002c8fd427580164dc2131c00b28b1097e005935a84b7002c69e42598016295212bc00b14dd095600588b884a7002c50f424b80162cfa120c00b15f108fe0058a788477002c5164235801626e2119c00b146108c60058b0a8447002c545420b80162dda103c00b16c907fe0058b5283e7002c58641f180162b520f2c00b16f1078e005893883ab002c54e41cf80162c020e6c00b160d06fe00589fa8373002c54341ab801626b20d2c00b1329068e0058b46833f002c513419780162a020cac00b16e106460058b6c8317002c475418980162a320c2c00b1489060e0058a1482ff002c577417980162d320bbc00b16a105ce0058a6282db002c590416980162c5a0b3c00b156d05860058ace82b3002c564415180162b4a0a6c00b13d505060058aaa8277002c504413180162762093c00b1581048e0058b66823f002c5b0410f8b76411401140fb838e0f7419440f78f421d9406b40ef8e661cd401e40ed87d645849c940e7801628b41d18a2681c70f148d840e180e2421206bc4dd0ab62e3a067d1551dfd0336005804b16f202e458382f116c102e6005804b16f2054c0058b61114e002c5b68acf041e20645a6405580161be45a9404b804e0154946804b0172) (q (ReplayFast.packedGroup 6 0x151c1de866f084e10342fd8701066a0494985806f025605562208114824b041c1de840d04320984a2e909b007d0316213811700821034089801524c615ec0958125018a09d412481f90e2208040038d990a5a36ba062c117084e044c00a857b081a04ac0929263008219bc1de8249099a11146d78f1d03ee07f40488243048e190474a859502aa0f1c1a3824b0b16165c06284ab20b6449c8f783151e460d5c76640c58d1e0dc414580c48497127488782c307160bdc14d8ede8493111477f4125a4c6045c020812504920ef411d424984ea04c211dc0810cde0adc8f782a682770eec1da802302760e8411983bb04161d242be85ed09a6082a119c0bd154e1d2432380af09a63852006c00d088108c68bc8945028908763cf90250b4e1fa43e040a18142095a106c08302e503be34c80ee83f7043c581910d15bd043e118810f14a20fb410e813910422c22087c40f03f627dc118810f041a2a6210ec1fb043a27da106c1fb13ee083410ec333043a2baa0fdc233046208ec42181fb160508ee119823b075e2c0a11dc23303f724b40e98a9903f606bc528423384621d2457e8233160608c42dc84d9251a29444d58a9901b618cc63e4233a1fe2b7a10ec231072a2b7a106c5b507da08c410689f71732105c5cf8aeb0fd21fac33e84d310ea1e4c35180af248a129c57a874523961a44972890f25f10836118820d125a06ba106d28d14a107ee946823081e31a5c37c80f083eb491410341ed835a158c0f6413b809608043d84115822a3c8479a84551e250456223846108da3c32030c11500c2116c09d41e9961e053a04ccd1f03a9012e1d083b5077601fc13e80590096006c0a0809927ae02f4270812081330eec02c83b50096006c0a0827d00fe07d410081fb07424f5c05e85bd22ae010c382809900e24e144cd811280970eec02c83b504fa01fc0fa8201074207a40a0804b27ae02f427090d7107a1fac3788741037d07a60fd8c7c827f0fc409f40f3a14203ca063c0c705fd006e207801a816b2e6c05a410f822e043a011c1170045077631490da83870fdc42841bf8b6a1f7a077c0ef0d0906ee8538a5c8033006417c41b383aa0aa411841b1839a06440dc85f502c105761f6815d052608c207dc3a701f5067e17e81b8833309ec0b4418d85b208fa0c4d1ef0295060e0a592010d71025e0ee8326807b103c8d0801f007a060c0bf403d877a024c20780330b6a062406580970cde0b6c9bb92a90e0607fca248d4d21de19f40e3803d059a00a20c4c01d0495060e049806304960ef44079245019a07fc43d82870eca48bc0bb41719b6a054e159837e829318bc86d40f38a26456c191409b81e6026c012814903d6073a079c02501e6068a0a4c09b1a3e1e7c3d2879310fe00940a48cd50345052601286a3015e0c4c09ed245029d026e012809b032103ce01280f3039e017c0c8874b21fe01fa079c02519aa1e4c3f582d101e60c54858819081e702ec0128cd50f2e1dfc08b874b027a158c2b48113032a1064079807f0366053a09ec40b0176009466a87970efe1d2c3ca85490106087c0e88117027a044c20c80e901e601fc9d3814f034206cc0b881e8827b33543c88813035a1be429a413b89e604ec70482e11c3d04ee16f82e31ed504c60cc8058821706e43238184820b06c40b940fb8746065a05cd3d502c102b6151844080c705240a980ad117a04145db827310ba087403140ad815a2edc0d088bd245203ea056c8bd176e48a408280ad036e06ec09e80b881f7042c03680fb032e06e4106818881f716d404a830f013706940d74095832220fc0f2406d82b2058410681f080c70414206806d07661bf413780fb0dc6018a036cbb700da02b404d4041804a003e1678183001e02548d0800f012a33c4119823b07da04c40098293009e06fc09d866f076601042e793bf064901060c6826d00820ada0c1c095001e060c1958248830708ec1f68095001e04c40098293037e164412d80950c42003a04ac0952026003a04ac00f059e08ec00d809505820c9204ac2cf001e08ec00d8131033e02546098232812b0b3c11d8183033e003c00d813107520f9c2708253034210543f49025201606fc0e181c100e600a404a843f0ade421a129c00f059e08ec0cf801b02620ea41f384150fd221d43a186f128160b3c11d819f001e006c09883e7052606fa0c1c18304a60b3c11d819f001e006c09883a905074d942a6425588061eda124c00f002a0c92112c5bd0b6a0fe43c990290fbe08945e2859d109d09062da8350842b0efc6d542038d1e0b5a0d7c3a707da06ba013c1930722009a0f0c58d0bc9066e03f8141033602f20d8c059075201fa0b8c1b1030a065c0b8822283630a0c1768158829b47bca66407b80f645ba073c545207d02a69228240802f0fc460c400f8152005c0f5814d002e085411d83eb0b6a003c1d080e7027619bc14c931704ce0ba492c81b10aaa1dbc33e81e10e760a2c1248868801f05340548215047616d41f5820f04aa067c19e93d7046615ec0078253248a21e443d888120521d6c3eb87f326a6072c369825b06060ef43379346801f16d41f5840d001e1b4c0108328801f15ec2138203001d09560a680a9002e0a1411d85b507d6094c9228879110240a43f99353178a104c369867d0eaa096a124c875248a094a10ac0170152) (ReplayFast.packedGroup 6 0x1f620a8ce4d00b1007e00f801081e306b407841419b5a11a46da413b9cd639bc23b8d8e825304ec094846b08d2372209dcfa71b8e11c47da41279b56049c78041299b8a11dc7d4412788d63bf2090c46b1e25042675f846b1d7103e61f6877a81a31c9444740c5a636105a05cc0c51b6102667588ead08e63aba036cce10211017602d801d02d9009e0cc8058803f058c04d4011803e0684090816100ee0fb400881d50526061401381f10aea03440a0401f8022075400f80f9024d007e090816100ee0fb400881d50526061403680a7003d009e090816100ee0fb400881d505260614036801f05e2029c093401180ee018c09386970242058492281410172026443c902900da007c02e8159184e05440138185107e00440f8405d8cde0d2c13383b3262e4eb415b91970c723eec02e8f62817301dc036801f024205841d383a3030a08a40ac409980ee018c093924511021fcc0a0812102c20fb4036801f0396104c0ac83a704ce4a840c240778242003c012831d02b201b400f8161161e049c03b83a3083607c43e580b90fd21fac3788691204a40a404c8c27081a171c0a8906d0ade0a0489481a111fd03c62b194b080db04840b0806d01e207541f48293030a15d4094800f09ae00e40a041399ba604ae84c822a80db03c40ea81f1036a04a4007812102c20fa4168829300da1be4916818510f60a1c3b2815109ba156c29940f18252003c090816100c6049c15d832d02560e9c1d18185028205646e980d3050203c40f8412b82420584094800f00c60a0c093412982420584199802502b2072c3f49025013200940ac812102c20ccc1d1802b0da61e040a885bd02b204840b0833325e604a409381f1081a171c0c9856f09c208b2094c121011a0582092c21110f221ec43f875b0fae1e9416583988243442c1dc81408237003c199817f00be095a07dc0fb009e06e208cc09b02b1042678e8f0f08ae3caa083d10d02e503b63f487eb10ea1e4c81487430e8a1bd43218693007740fc5e28cd5007502fe1e2913e8157016402f805a813b0efc775406981da016c09981a727b1015e2068ba70586101410d905a809f03ec1d28190808b041c04e804f022e011410680410429011604e84d30cf60114900874902720462022ce0d022e04e4089809d017e2c4c269867b0e920424034810701de027433d87330e9219f402b81171626041c02783bf068a1b8c08d86b9029602ac19084a11ace0db444883e5008a2cac52e85df154901161998233008a177c52b411b8e4a1c3c0f086d080d3027426981170cf61d2435d853b28c201a422c8e0d292902fe04e84d30cf6041c02780bf077e1d2409c8203072603ba05fc749017d03be77f8f0108be36aa05fc4d312b61a44101864b013a19ec027811702721a34089811b010602fc5c580ee817f045c09c81130ac6020c04e84d30cf6041c05f81ad1b361c946d040ef864203ba08dca5d28ee0a143d68a46820f013c083811b14b9042627387fd021101a62dc8068817f04e429d80be820f013c0868107022e0ccc198811b14b2295c09c828502264ddc523411b820e027404187491b7504360dd83a703760e94591410983061ae415181c6813b045c027809c820f039c12f404f81ce013c3d840e7a4c600fe08b81070226039c01f93770399041e08380e7822e0104011831d009e00fc073810902360262084c03f009e045c0208023063a039c2da860b00b6078c33783bd0746188c9ea878d1e0a186436b803081cf045c02081cf02b201fc2a0866f077a4aa40734107807e045c0208023039a05840c88307022e01040118161007e07341728d1f0d3e1e7a027d263009d03ce2508182809f15f402740c59e5611c478740a3856a028c15b4091856a0adc045c5130311013e0458091009e0ef4a1e85750af609ac33782990a26110411d8918811700fc08b80910082008c0278315077a50f42ba857b0a26044c11d808b1b5502462be81170082008c2ab85750af6044c04880bd0dba01fa048c1170082066a027c57d009e045c10081f7007e02442ba81128123045c0208275051a3a42045c3a3062d013e08b85750226022c85284450afa045c020820103ee07f401f8e691d2a3bfc2ba811301223c340278f268123449c7918359036a073a027c041040207f42bd87151cd23bfc791835909f2065201fc3c124c602441988697022e00fc0279013061a0584062811303260b72062d3cb10f221f43c987670d4604a422284c4812300fc08b804f004a0bcc80981272842081c08f8193024100fe6ff803e80ef09940ac406f881a06f486285752616180c274824c807f045c2068427018a498c089803f00ee0b0c03788890212041c1d0926300ee045c0208023063a024407991770a8d03ce836869127aa0162048c04b0742045c0208023040a043409d827d02824f5c03f406f884e498c01f8077022e010408980c5084e103416180f324c609d477f8f030a4e1494748800722ee41b403786a708b63c02037cf0308c23c1201fc1170082498c01180c5081a086433782db077a01bc81682430b3206840db8125080e0c541a483e30592098401f809105020a7447f82ea824b0b6c14c86de80df0ef43378427022e044c062840d020e0494161829901e60984037899b0bf60552092d263022e010401184270226031420382ef062a)))) (q (q (ReplayFast.packedGroup 6 0x6400880210b6a2e641078025063a19bc08b8015007e15ec1de8417173e33ec3f487eb0c321b4c43a87d504a21e4c39686a30de202dc0588023027a1e4c831820f02be1f1446887f50ce6019c34187d30621008e3c986a30162418c30c820f060205841a992c50eb500660108025022e005400d85bf0026017c0918019039e23f41f98b0f27aa1fbc348877f04ca044c2b784e1202605fc08d8083099a3bac6d48ef1026604d415280430bae01a200cc1170042009400d8019022e0084012801b002d0086012811705ca064401081cd0046004c68f879f0f260c14008804f0055008e0108191007e0ef40118011039a347c9f6879e8043045c00a80410326010401180110b6a083c1de8117002a15ec0c883f303560b943378113245a008443c86d30dae1e4c81487c50e5a2f1433981bf09c600ec31c86fe8083005c0c84019804a004c00c81188057020c0e684cd034e07149d780af045d00660c883ed001203ec08b801500264d743f48875245a044c2e3856f09c202a49228691029e1f2c37890b712ce152c00c818100ad00662b7866f0b7e085c08b80770192187200bc02b0f12005c00881171c9a00542df80090cde03ec10c801301e2044c2e3856f09c20064064815720564cac03b804080571f5400b80111c9a03ec009839d00561fb447e81171c9a00543ea8013073a044c270856f0b8e16fc004866f04321334064806511a601cc03b804105620a24002407789c201f45fd8c0f0a324012032c4e1100221d4032811f0562035403e84808057045c7268015022613842b785c707e616fc004866f0fa200ac0ab851b0da650c412e80c900830adc1588705010900ae2a481171c9a00540898013003315bc2df82190106079c0d0819d289e089c24640178026045c107821f0136058c1fc85b5060a0cf41d28017027e1e443cb879527ae1dfc2a4802b0032035c3ee82d306150066369801301360e940b1811708161d2c00c84c9010604140f381ef022606842ab93a700ee03a409780bb02d1006626687d50da6004c04d83a502c6087c10c8117011a010405d8177073a16f408985c701d640ac27080c9098e00645be8083174a12448de848c811b045c8b98e6a8083045c70b8df30772006429080831b1100ae009809b060a1e542a483a502c6086408b802b002a16f4041810503ce044c0d085c709c20292015c01301360c142da83a5067a058c09f825d0f220fe410782bd057248aa009c1070082096408b81b9002a16f40a882570666004c0cb80fb0056023445986d30226004481585c702fa063c05982c482a3010412c81b9022e062c0c18025030a065c076841a8083041c08b81b90082065c8a7841a8247074402741058106158c0f740eb8aae03aa014c289005101de1dc8500809b01340a3406997da1ab424b80691dde3c843048ecc80d312f478a84571e7d007e93184d70082003c1088d1f0f3e1e4c00f807705720f443e282f4803f135c00781071a3e1e7c3c980830082132400f81a3060a07141d29415002202bc0ab8dbc803f0fdc26b800f020e020c020821109921e4c00f83ff00d21d6c838832f04fa041420490f2820b0cf40a74069820e135c00783f70f26007c1ff8083046e132415c806905aa1d2c919831b02b501a626b800f010608dc2648b8701d20c6c91884090d5210741dc806880ef1a3c1fe8d2305f647f403b40c3852605fa054d3d50321029e34b811e80f3069c0e6401f8022007c110406f82d210ac0b64055a02e1d0a01ec5b3248a21e481493532892186444087f30f260fac107842b20c61a8c20b803509e21f8424184850d06077c4c9402f882a1fa443a81f5129a491411f402da34200b41da91a10022169c13880a710f202a2016c011005a00bc0eb8875245a00c406990ef015200dc0c3805a806307cc031842b024500be0bf806301a60cec02a800702d20a5c6e9402d848200f40b44015801e0054020802f005a06540d28191032e046400480fb07da16c420a85ff0cde1fac3f787ed0db21b5481487ff0a9251249ea867d00621f2c34886b50992020c2b4807909f211fa016c015008200bc037810507e603ec0078151046a088c4d588fd00221fac004902927aa1f2c32186930dea19bc469802d066600ac36d80c3108a0a3a0a8c5b109f5041620d9365058d01be020819f005f010400a800f0046039c008810502c20544105833d27ae09d4017806f02250546007804101ce008c008815102c306940c880ed216104160078041020a0104007802305ba0546020800f004600440738361216208d4076410583d20642017c55b12fd0056020800f002a044c01781b30022041410581951356088c073861a820b00442d98105032204640cb80e70aea33ec0b384f71de504161738010805f00bc0c8820b0dba0fcc0078023037205ac0e680fb21860cf4a1f402f801e008c0a84015805e0054082815182a2073c02f819682a305440fd8c1304b1054602f82230b621b74809811b19f504160c8820b039a06e45bf879f101a05d2017c523020a0994017410580820c5a025c0930095002629d8009013b074c02040098a763934004810502c2404c0a8809c8307003c72681b911a62c3c11f41618a7600240b08e4d077d0586726853b001e011400481051dd5002672680090046003a0a8c063033205420acc5bf2206) (q (ReplayFast.packedGroup 6 0x1c8c01183ed08261fac81487e910ea40940038013001e03e43a2818d0d220c9c35a80ff020619f439d8bc50b62004401280050446430c0874025800e09dc0e480988047001c0dc81cd0362067c00f80950b7e138428b902b00a205f415f80070026003c9228745031a1a4404b40218742006401080230371008600c83b300360e840038013001e00940e681b10322067c00f83f3067a008443f81250f4a063411c80e9017e31540ac4029a04a21d49f48238804b0064011c3ed08261fa443a802184fe1d1200fc00700f1006e00c829f0542006c391812a80373e947cd84771b8500660b980070155005e00381b904b2090412b4015825615ec0454009856a1c0c0144007802a187c00c80090036001a004c0170af6002200dc61f0029001e00b84ed001200541a58013001e135c375801b0e12001c00f8f2f1e56184c432401f802e002400d8723002a1bac009800f09ae018c00f8021210201b4790850d08be05c2010c00900361c8c7828709000e0e34771401f803e002400d8723002a005c375856f0026003c26b806308ee117401082b522f2002400d87230e12001c77f838d1dbd0086840806d1b5e14340a9401f8012006c391825f003d006e00b8013001e135c03186bb00363bec34780268037004c00784d70d72005437580090ade018c1d986050e51005e00480150026003c00d80170022140c063857e80370054949801980121c9438f866f0032097c78540198026003c004870d000e19bc00a80d30df2027a00bc013001e005494984d7002e034c118801b00da079400c84410df217ec003401b8026003c00a82370059005e009800f00c600549498017037208fc01e8222802f005c00a929300360e9c105401b802a4a4c00b8be30f2221d41d38020802f0024009800f07f2087c00a92930aae135c00b80af02161a8c3c888750036253c0b28131010204ec1d98127019644c200dc013001e018c0fa40178026003c004857f0202005426b814301fa005c1d987031e023c142a788a908d20f140a68efc802f005494980590026003c1fc8063005d002600a80170c3e002200cc0470099005e00b83b50029002600b801900360084009800f0012004400b83a107f2008a010c013001e018c922811e8037004c00780170032002400883f90742135c43c88810f261fcc831841503720594112820a80330ecc00a4017802a004c00784d700c6005c00d8703003242041158089263e42542fb867902a9006600d80170026003c00a901d055e0ad41338093004200ac01280150026003c26b81e5037248b49df88790416074c00c402b8026003c0198063002a140c008820f004a047c0bc80a70576491443c887d10ea1d6c3e1850528210096009800f00c60e9c11f842b04ad008600d8013001e005c15a8093002a0abc133901d0042140c0088013001e00cc03184d7004a047c0dc924510f21e4c1128be304150096009800f0047135c0318415005e08943f540218026003c00a901d046e006c00b82af04ce00840ff803103c90086009800f002a407400d8017055e099c01982b50126020437c922d0f9621ec0dc854903d9006e00d801f8026003c004801107f2005480e806302da0ab402c401b8026003c00a901d04be210404f8013001e002400883f9002a40740318059245a1be443c80550b4e009a00bc013001e018c00a901d0cde00249108011041e0fe400b825f1082027c00d855b1de63b840b6830906060e1487e93ca8037004c0078015203a018c04f825f00361c1c2a3401b9df6009c06f80bc802f006c00b8f028037004c00784d71e01005e22d8475019e36aa00ac0150026003c33784d70036005c0a28147056a22ac15b40178036004c007801702020054886866f09ae024c04780fb1e0a3c04239846908ba3c0c77e8eff0ade4a148de401b8026003c00b81010b8e135c00d824502860704155401b8026003c00a80170036023c07e81370a9e0f142cd801e803719bc26b8145028e006c079939c80370514385872312ce01ac00d8658802f004c0078015221a19bc26b8017004603ec0104023802e004c0078015221a19bc0318093019a0e4405140219e0a3c0423b845d1b5645e477f4017802e004c0078015221a19bc26b83a1077a08c4036801b088202d400885b5003e02bc08591c70129007e009800f002216d41078015221a0c741de83a109ae018c0a382a508fa028446c878d023e064415d87990371006e047804c8033089400840178026003c00a866f09ae018c2fb85f9002e18948844017802a17dc009800f0cde135c03180170e46014a00bc013001e00542fc85f70cde135c03180170c5e442200bc11501c201aa00ac0150026218c00740158026003c031801500de016200ad26300fe004c0078009002216d41fc820f00c605a40b6817305761e62009c015004207ac01280190036039c0098119002e008200dc015003e498c00d4021802a498c00f805b004a0064009811900224d14182401fa21a005200dc0190026009408c8011022e0c2c0b44019802a393400c831b022e0444931910d0026006c00f867b26f2084a00dc015221a393402d40199bf6005600c801500b1006600a804507da009413a8411022e0084008801b00120062010c7e907da083c12880ec8033004c05580158042009400c8011002a004c4d58118802b) (ReplayFast.packedGroup 5 0x10543f48145204a012200bc0090006004c00784d7000a0fb420a87e9204a08f4074814504d206a2004c00700b6004c00780150001000e0008013001e000c00b80930006002400bc00700b5000e1088013001e135c00283ed0002005c00d82d1003200442da8167018a105c3f487eb204a09443c9823d295203d401a80030ee6030200dc013001e0014000801d0126006a00ec0050012006e0b4851502d90026009800f0012000200bc0010026003c00b8027002b024c004c0150aea002200bc013001e000400b88a6803303642cf8146802f00040038013001e08a402e4005800a004c007800100b2005626b80930cde374c00a92a08013135c3378138800b0004009800f09ae15d401c80588003001c00581cd00024ddc0f240018032002c0dc801f000e073400089c510d1000600b800b000a00043378013001e135c425829101b6170433e80330036129439b85b10b3a1b4c2ec820a800319bc009800f09ae005c0008007001607340dc800501b6007401981790036093c2d8818d041600242b7819117f6209437880210cfa1cdc369885b0512008a010c6b5251201ec030401d81b619bc26b8217080a1a3c10488d32336039408e82788037001c0e68013001e00cc0bc873b049e19f40c686b500121a440c8833d0385005e00581b9003e001c0e68011036204b489983190415002e00c8013002e002c00784d707da027407d83b727a9005e0058013001e135c00380110036096400b801d08fa472406e818d086e038c0a3829b26e5006e00883ed0526001c0f181ae8017004c00784d707da001c33e800b0022098c2da8bc510d203dc12881af04b1002601b85c101b6344c12a83b302f60224004400b8d1e004c00784d7000e002c12c82570a2a036c2e0818d003200dc00d8255020605ba00dc013001e03ec0cb801b04462c940ed401b8026003c01b80db09ae006a005c68f07da0014003800b00420cb416c4021813a004c00780370032036c26b83ed000e0a4c0e7815d00373154284400b800e030a002c013001e135c00c8013001e00141f683f300660fe40c885930021001600c866f0036001c00281b9039a002c434802110fe1e9486140218e8a1d0c91686910de2079435a867d0e761cdc2d886d30042082a005c1b9003e001c0e680291de1001600c80130cde006c003800f00160a4c0f18821035e0e9c0f980111f16104c07c87e90fd6063443a90290e8a1a4425c86b51c9219f403a80ff0e761cdc2d886d3000a07ea005c0190cde105c3f487eb10ea40a43a287430d221bc400586b50cfa1cec39b85b10da6088c010c56f0e59006e00c83a10036008439087170766))) (q (ReplayFast.packedGroup 4 0x1b2004c00500261c7c00094d30e1a1c64005802122160024007859508b219bc1ae91af021a006c7804013804200940a5844b0026008c0008021004a052c28982b5001200840128019017213344e5401980020084012910b0012001c00c801f004e297452f80030d761ae41f685b10cfa1a4469d40278046004a012c021000245e40364023825207640a08db080430014006800723de442c004802103ba451c068866f021a03ba010c003001a008402380148043000c00380ac803f112c03640138026042423884771d6d007605c84770241005600f8015003a117c6f3401f9fea3f6c2328de0803b117400a401b9dfa114c77f401989ae024200bc86d0d7100360008007214a11242fb800c802b3f8423b8dda8027367c6ce84691b4500062b98000802317b4000400f8bd60002005c5b9000100262be8000800f15dc000400589a60002001c749000300049498013001e4a9c931800302e60044001800700b617d403f40038006103c009800f002a002a001d10d0009000600b80090006004c00784d70002006411e80e928d605140a18275010e09a4057801d0f221a8c00d401d90ea10bc49182950c010066009800f0002005400b8005000209d400c801ba342004200cd02503ae08740b440178012004c00784d7000a0fb400080170096) (q (ReplayFast.packedGroup 1 0x140088001000e001400487250e46002c0078071002d002e00487250016001e00280090e4a00340038723002a052435d400f817200740a0400b800a) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35195 : (runProg 6 (evenMask 217) (s35195,get4 s35195 0) p35195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h27 h36 h39 h62 h63 h64 h80 h88 h91 h100 h102 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s35195 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R Z7829 u64 64),(R u1 Z3 1)⟩,⟨Z611,(R Z4786 u20 20),Z611,Z611⟩,⟨(R u93 Z1531 93),Z6140,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z141,Z3886,Z141,Z141⟩,⟨Z936,Z4986,Z936,Z936⟩,⟨Z1871,(R (R Z6321 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u62 Z2752 62),Z7246,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z331,Z4135,Z331,Z331⟩,⟨Z1148,Z5242,Z1148,Z1148⟩,⟨Z2161,(R Z6478 u88 88),Z2161,Z2161⟩,⟨(R u124 Z3079 124),(R (R Z7436 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z496,Z4403,Z496,Z496⟩,⟨Z1358,Z5956,Z1358,Z1358⟩,⟨(R u45 Z2299 45),Z6680,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3397,Z7605,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z692 u16 16),Z4827,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6184,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),(R Z7008 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3997,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1024,(R Z5074 u20 20),Z1024,Z1024⟩,⟨(R u102 Z1969 102),Z6352,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u120 Z2868 120),Z7307,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z360,Z4198,Z360,Z360⟩,⟨Z1194,(R Z5335 u20 20),Z1194,Z1194⟩,⟨Z2188,Z6536,Z2188,Z2188⟩,⟨(R u124 Z3096 124),(R (R Z7455 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z512,Z4527,Z512,Z512⟩,⟨Z1413,Z5996,Z1413,Z1413⟩,⟨(R u109 Z2324 109),Z6772,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3463,(R Z7669 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z768,Z4914,Z768,Z768⟩,⟨(R Z1762 u100 100),Z6240,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2579 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z270 u38 38),Z4051,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1065,Z5110,Z1065,Z1065⟩,⟨(R (R u39 Z1999 39) u47 47),Z6396,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u49 Z2902 49),(R Z7376 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4256 u20 20),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 (R u27 Z1266 27) 29),Z5432,(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨Z2229,Z6574,Z2229,Z2229⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z7476 u16 16) u80 80),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z551,Z4673,Z551,Z551⟩,⟨(R u29 Z1477 29),Z6046,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z6817 u64 64),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3528,Z7735,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z905 u20 20),(R Z4946 u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u36 Z1826 36),(R (R Z6294 u16 16) u80 80),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7186,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u102 Z291 102),Z4079,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1108,(R Z5202 u20 20),Z1108,Z1108⟩,⟨(R u109 Z2110 109),Z6432,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2975 124),(R (R Z7416 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z470,Z4326,Z470,Z470⟩,⟨Z1330,Z5537,Z1330,Z1330⟩,⟨Z2249,Z6616,Z2249,Z2249⟩,⟨Z3328,(R Z7505 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z580,Z4754,Z580,Z580⟩,⟨(R u93 Z1498 93),Z6084,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2475,(R Z6862 u64 64),Z2475,Z2475⟩,⟨Z3594,(R Z7786 u64 64),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3706,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z615,(R Z4794 u20 20),Z615,Z615⟩,⟨(R u93 Z1581 93),Z6148,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2518 113),Z6950,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z173,Z3975,Z173,Z173⟩,⟨Z968,Z5036,Z968,Z968⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z6328 u16 16) u80 80),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u102 Z2770 102),(R Z7271 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z343,Z4148,Z343,Z343⟩,⟨Z1155,Z5292,Z1155,Z1155⟩,⟨Z2173,Z6500,Z2173,Z2173⟩,⟨(R u124 Z3084 124),(R (R Z7442 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z500,Z4442,Z500,Z500⟩,⟨(R u27 Z1364 27),Z5968,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6723,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3432,(R Z7629 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z714,Z4852,Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6196,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),Z7017,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4008,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1031,(R Z5082 u20 20),Z1031,Z1031⟩,⟨(R u102 Z1974 102),Z6362,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u120 Z2874 120),(R Z7331 u64 64),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z369,Z4211,Z369,Z369⟩,⟨(R Z1198 u88 88),(R Z5347 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2199,Z6544,Z2199,Z2199⟩,⟨(R u124 Z3100 124),(R (R Z7461 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z519,Z4531,Z519,Z519⟩,⟨Z1425,Z6004,Z1425,Z1425⟩,⟨Z2329,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2329,Z2329⟩,⟨Z3488,Z7691,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z774 u80 80),Z4922,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6256,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2591 49),(R Z7107 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z276,(R Z4058 u20 20),Z276,Z276⟩,⟨(R u93 Z1082 93),Z5122,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2030,Z6406,Z2030,Z2030⟩,⟨(R u113 Z2928 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z406,(R Z4262 u20 20),Z406,Z406⟩,⟨(R Z1304 u91 91),Z5457,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2235,Z6582,Z2235,Z2235⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7481 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R Z561 u91 91),Z4734,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1486 93),(R Z6054 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6833,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3546,(R Z7747 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z921,Z4955,Z921,Z921⟩,⟨(R u36 Z1830 36),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7193 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z300,Z4099,Z300,Z300⟩,⟨Z1119,Z5211,Z1119,Z1119⟩,⟨(R u109 Z2122 109),(R Z6445 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2987 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z474,Z4345,Z474,Z474⟩,⟨Z1342,Z5601,Z1342,Z1342⟩,⟨(R u36 Z2257 36),Z6624,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3337,(R Z7530 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z587 u16 16),Z4762,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1502 29),Z6108,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2484 u80 80),(R Z6877 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3614,Z7797,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4806,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1627 u16 16) u31 31),Z6164,(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨(R u49 Z2523 49),(R Z6974 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z181,Z3982,Z181,Z181⟩,⟨(R Z984 u91 91),Z5058,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u102 Z1956 102),(R (R Z6336 u16 16) u80 80),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2787,(R (R Z7296 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z350 u103 103),Z4167,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1164,(R Z5314 u20 20),Z1164,Z1164⟩,⟨Z2179,Z6512,Z2179,Z2179⟩,⟨(R u124 Z3088 124),(R (R Z7446 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z504,Z4447,Z504,Z504⟩,⟨(R u27 Z1374 27),Z5976,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u109 Z2316 109),Z6754,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3451,(R Z7653 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z720 u80 80),Z4884,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6208,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z249,Z4025,Z249,Z249⟩,⟨(R Z1038 u88 88),Z5091,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u39 Z1980 39),Z6376,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2883 120),(R Z7337 u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4228,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1209,(R Z5397 u20 20),Z1209,Z1209⟩,⟨(R Z2211 u47 47),Z6552,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u124 Z3104 124),(R (R Z7466 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z525,Z4535,Z525,Z525⟩,⟨Z1453,Z6012,Z1453,Z1453⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6785 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3495,(R Z7704 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4930,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1817 u103 103),Z6266,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2605 113),Z7145,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u102 Z283 102),Z4064,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1095,Z5172,Z1095,Z1095⟩,⟨(R u36 Z2048 36),Z6414,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2942,(R (R Z7405 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z446 65),(R Z4290 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1316,Z5489,Z1316,Z1316⟩,⟨Z2239,Z6592,Z2239,Z2239⟩,⟨Z3317,(R (R Z7486 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z565,Z4738,Z565,Z565⟩,⟨(R u93 Z1490 93),Z6068,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6842,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3566,(R Z7753 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z926,Z4966,Z926,Z926⟩,⟨(R u36 Z1834 36),(R (R Z6310 u16 16) u80 80),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2682 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u39 Z309 39),Z4104,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1139,Z5222,Z1139,Z1139⟩,⟨Z2146,(R Z6458 u88 88),Z2146,Z2146⟩,⟨Z2999,(R (R (R Z7426 u16 16) u80 80) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z478,Z4350,Z478,Z478⟩,⟨Z1348,Z5633,Z1348,Z1348⟩,⟨Z2272,Z6640,Z2272,Z2272⟩,⟨Z3357,Z7547,Z3357,Z3357⟩⟩,⟨⟨Z593,Z4770,Z593,Z593⟩,⟨(R u29 Z1506 29),Z6120,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2495 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3618,Z7801,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4815,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z6176 u16 16) u80 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2527 49),Z6992,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3990,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1017,Z5066,Z1017,Z1017⟩,⟨(R u102 Z1963 102),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u120 Z2817 120),(R (R Z7301 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z354,Z4172,Z354,Z354⟩,⟨(R Z1174 u31 31),(R Z5327 u20 20),(R Z1174 u31 31),(R Z1174 u31 31)⟩,⟨Z2184,Z6526,Z2184,Z2184⟩,⟨(R u124 Z3092 124),(R (R Z7451 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z508,Z4451,Z508,Z508⟩,⟨(R (R u27 Z1381 27) u31 31),Z5988,(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨(R u109 Z2320 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3456,(R Z7662 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z746 u16 16) u47 47),Z4906,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1712,(R (R Z6233 u16 16) u80 80),Z1712,Z1712⟩,⟨Z2575,(R (R Z7073 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z259,Z4029,Z259,Z259⟩,⟨Z1042,Z5102,Z1042,Z1042⟩,⟨(R u39 Z1987 39),Z6384,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7356,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z386,Z4233,Z386,Z386⟩,⟨(R (R Z1227 u20 20) u56 56),Z5420,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2217,Z6564,Z2217,Z2217⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7470 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z542,Z4653,Z542,Z542⟩,⟨(R u124 Z1457 124),Z6022,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6791 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3501,Z7714,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4938 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u36 Z1822 36),Z6276,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2615 113),Z7174,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z287,Z4070,Z287,Z287⟩,⟨Z1101,(R Z5194 u20 20),Z1101,Z1101⟩,⟨(R u120 Z2076 120),Z6424,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u62 Z2963 62),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z460,Z4315,Z460,Z460⟩,⟨Z1323,Z5515,Z1323,Z1323⟩,⟨Z2243,Z6606,Z2243,Z2243⟩,⟨Z3321,Z7498,Z3321,Z3321⟩⟩,⟨⟨Z573,Z4746,Z573,Z573⟩,⟨(R u93 Z1494 93),Z6076,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2467,Z6850,Z2467,Z2467⟩,⟨Z3578,Z7770,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z931,Z4974,Z931,Z931⟩,⟨(R u36 Z1838 36),(R (R Z6316 u16 16) u80 80),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2720 113),Z7202,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4126 u20 20),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1144 u88 88),Z5230,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2156,(R Z6468 u88 88),Z2156,Z2156⟩,⟨(R u63 (R u27 Z3018 27) 63),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u63 (R u27 Z3018 27) 63),(R u63 (R u27 Z3018 27) 63)⟩⟩,⟨⟨Z489,Z4370,Z489,Z489⟩,⟨Z1354,Z5738,Z1354,Z1354⟩,⟨Z2281,Z6656,Z2281,Z2281⟩,⟨Z3380,Z7586,Z3380,Z3380⟩⟩,⟨⟨Z601,Z4778,Z601,Z601⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6132,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2507 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3637,(R Z7816 u64 64),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3682,(R Z7831 u64 64),(R u1 Z7 1)⟩,⟨(R Z612 u80 80),(R Z4788 u20 20),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1532 93),Z6142,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2514 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u36 Z159 36),(R Z3910 u20 20),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u27 Z953 27),Z5005,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6322 u16 16) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R Z2757 u38 38) u56 56),Z7248,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z332,Z4138,Z332,Z332⟩,⟨Z1149,Z5261,Z1149,Z1149⟩,⟨Z2164,(R Z6480 u88 88),Z2164,Z2164⟩,⟨(R u124 Z3080 124),(R (R Z7437 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z497,Z4425,Z497,Z497⟩,⟨Z1359,Z5958,Z1359,Z1359⟩,⟨(R u45 Z2301 45),Z6692,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3399,(R Z7611 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z694 u16 16),Z4831,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6190,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),Z7009,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3998,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1025,(R Z5075 u20 20),Z1025,Z1025⟩,⟨(R u102 Z1971 102),(R Z6354 u88 88),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u120 Z2869 120),Z7317,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z363,Z4202,Z363,Z363⟩,⟨(R Z1195 u88 88),(R Z5341 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2189,Z6538,Z2189,Z2189⟩,⟨(R u124 Z3097 124),(R (R Z7458 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z513,Z4528,Z513,Z513⟩,⟨(R u27 Z1414 27),Z5998,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2325 109),Z6773,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3464,(R (R Z7672 u64 64) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z771 u80 80),Z4915,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1765,Z6244,Z1765,Z1765⟩,⟨(R u49 Z2586 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z272 u38 38),Z4052,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u93 Z1070 93),Z5116,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6397 u64 64),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u49 Z2907 49),(R Z7382 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4258 u20 20),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1286 93),Z5436,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2230,Z6576,Z2230,Z2230⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R Z7477 u16 16) u80 80),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z556,Z4675,Z556,Z556⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z6048,(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u109 Z2409 109),(R (R Z6828 u64 64) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3540,(R Z7740 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z906 u20 20),(R Z4947 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u36 Z1827 36),(R (R Z6296 u16 16) u80 80),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z7188 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u102 Z292 102),Z4094,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1111,(R Z5203 u20 20),Z1111,Z1111⟩,⟨(R u109 Z2115 109),Z6434,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2976 124),(R (R Z7417 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z471,Z4328,Z471,Z471⟩,⟨Z1335,Z5566,Z1335,Z1335⟩,⟨(R u36 Z2251 36),Z6618,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3331,Z7518,Z3331,Z3331⟩⟩,⟨⟨Z581,Z4755,Z581,Z581⟩,⟨(R u93 Z1499 93),Z6086,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2478,Z6863,Z2478,Z2478⟩,⟨Z3595,(R Z7790 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z616 u80 80),Z4799,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1582 93),Z6150,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2519 113),Z6951,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z175,Z3976,Z175,Z175⟩,⟨Z969,Z5037,Z969,Z969⟩,⟨(R u109 Z1917 109),(R (R Z6330 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 (R u102 Z2772 102) 120),(R Z7277 u64 64),(R u120 (R u102 Z2772 102) 120),(R u120 (R u102 Z2772 102) 120)⟩⟩,⟨⟨Z347,Z4162,Z347,Z347⟩,⟨Z1158,Z5293,Z1158,Z1158⟩,⟨Z2176,Z6502,Z2176,Z2176⟩,⟨(R u124 Z3085 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z501,Z4443,Z501,Z501⟩,⟨(R u27 Z1368 27),(R (R Z5970 u16 16) u80 80),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u109 Z2313 109),(R Z6730 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3433,(R Z7635 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨Z715,Z4853,Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6198,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),(R Z7021 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4022,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1035,(R Z5083 u20 20),Z1035,Z1035⟩,⟨(R u102 Z1975 102),Z6364,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u120 Z2877 120),(R Z7332 u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z372,Z4212,Z372,Z372⟩,⟨(R Z1199 u88 88),(R Z5366 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2205,Z6546,Z2205,Z2205⟩,⟨(R u124 Z3101 124),(R (R Z7462 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u27 Z520 27),Z4532,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1450,Z6006,Z1450,Z1450⟩,⟨(R u45 Z2330 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3489,(R Z7696 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z776,Z4923,Z776,Z776⟩,⟨(R (R Z1813 u100 100) u103 103),Z6260,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2602 113),(R Z7111 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4060 u20 20),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u93 Z1083 93),Z5141,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 (R u36 Z2035 36) 39),Z6408,(R u39 (R u36 Z2035 36) 39),(R u39 (R u36 Z2035 36) 39)⟩,⟨(R u113 Z2933 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4270 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,Z5458,Z1307,Z1307⟩,⟨Z2236,Z6584,Z2236,Z2236⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R Z562 u91 91),(R Z4735 u20 20),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1487 93),Z6062,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,Z6839,Z2435,Z2435⟩,⟨Z3547,Z7748,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z922,Z4959,Z922,Z922⟩,⟨(R u36 Z1831 36),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u120 Z2667 120),(R (R Z7194 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u39 Z304 39),Z4101,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1127,Z5215,Z1127,Z1127⟩,⟨(R u109 Z2128 109),(R Z6452 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2988 124),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z475,Z4346,Z475,Z475⟩,⟨Z1344,Z5602,Z1344,Z1344⟩,⟨(R u36 Z2260 36),Z6630,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3339,Z7534,Z3339,Z3339⟩⟩,⟨⟨(R Z588 u16 16),Z4763,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2485 u80 80),(R Z6880 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3615,Z7798,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4807,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1628 u31 31) u64 64),Z6170,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩,⟨(R u49 Z2524 49),(R Z6975 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z184,Z3983,Z184,Z184⟩,⟨Z985,Z5059,Z985,Z985⟩,⟨(R u102 Z1957 102),(R (R Z6340 u16 16) u80 80),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 (R u39 Z2801 39) 63),(R (R Z7297 u16 16) u80 80),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R Z351 u103 103),Z4168,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1167,(R Z5316 u20 20),Z1167,Z1167⟩,⟨Z2180,Z6520,Z2180,Z2180⟩,⟨(R u124 Z3089 124),(R (R Z7447 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z505,Z4448,Z505,Z505⟩,⟨(R u27 Z1375 27),Z5978,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u109 Z2317 109),Z6755,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3452,(R Z7655 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z721 u80 80),Z4889,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6210,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z250,Z4026,Z250,Z250⟩,⟨Z1039,Z5095,Z1039,Z1039⟩,⟨(R u39 Z1981 39),Z6378,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7342 u64 64) u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z378 u16 16),Z4230,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1215,(R Z5398 u20 20),Z1215,Z1215⟩,⟨(R Z2212 u47 47),Z6554,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z530,Z4536,Z530,Z530⟩,⟨(R u124 Z1454 124),Z6014,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2336 45),(R (R Z6786 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3496,Z7705,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3814,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4931,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u36 Z1819 36),Z6268,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2612 113),Z7154,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z284,Z4066,Z284,Z284⟩,⟨Z1096,Z5173,Z1096,Z1096⟩,⟨(R u120 (R u102 Z2070 102) 120),Z6416,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨Z2946,(R (R Z7406 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z447 65),(R Z4294 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1317,Z5494,Z1317,Z1317⟩,⟨Z2240,Z6596,Z2240,Z2240⟩,⟨Z3318,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z567,Z4740,Z567,Z567⟩,⟨(R u93 Z1491 93),Z6070,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6847 u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3570,(R Z7758 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z927,Z4968,Z927,Z927⟩,⟨(R u36 Z1835 36),(R (R Z6312 u16 16) u80 80),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u49 Z2688 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u39 Z310 39),Z4122,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1140,Z5224,Z1140,Z1140⟩,⟨Z2150,(R Z6460 u88 88),Z2150,Z2150⟩,⟨(R u63 Z3011 63),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z483,Z4351,Z483,Z483⟩,⟨Z1350,Z5638,Z1350,Z1350⟩,⟨(R u124 Z2274 124),Z6644,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3372,(R Z7551 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z595,Z4771,Z595,Z595⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z6122 u88 88),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2497 49),Z6909,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3619,(R Z7802 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4819,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6178,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),Z6994,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z191 u100 100),Z3991,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1018,Z5067,Z1018,Z1018⟩,⟨(R u102 Z1965 102),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u120 Z2820 120),(R (R Z7304 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z356,(R Z4190 u20 20),Z356,Z356⟩,⟨Z1186,(R Z5329 u20 20),Z1186,Z1186⟩,⟨Z2185,Z6528,Z2185,Z2185⟩,⟨(R u124 Z3093 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z509,Z4452,Z509,Z509⟩,⟨(R (R u27 Z1382 27) u31 31),Z5990,(R (R u27 Z1382 27) u31 31),(R (R u27 Z1382 27) u31 31)⟩,⟨(R u109 Z2321 109),Z6768,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3458,(R (R Z7666 u64 64) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4907,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R Z1737 u38 38),(R (R Z6234 u16 16) u80 80),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2576 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z261,Z4031,Z261,Z261⟩,⟨(R u29 Z1044 29),Z5104,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1993 39),Z6386,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z7361 u64 64),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z392,Z4234,Z392,Z392⟩,⟨Z1254,Z5424,Z1254,Z1254⟩,⟨Z2220,(R Z6566 u64 64),Z2220,Z2220⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7472 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z543,Z4654,Z543,Z543⟩,⟨(R u124 Z1458 124),Z6024,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2359 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3505,Z7719,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3843,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4939 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u36 Z1823 36),Z6280,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2616 113),Z7175,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u102 Z288 102),Z4071,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1102,(R Z5195 u20 20),Z1102,Z1102⟩,⟨Z2083,Z6426,Z2083,Z2083⟩,⟨(R u62 Z2964 62),(R (R Z7412 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z462,Z4316,Z462,Z462⟩,⟨Z1327,Z5516,Z1327,Z1327⟩,⟨(R u36 Z2244 36),Z6608,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3323,Z7499,Z3323,Z3323⟩⟩,⟨⟨Z574,Z4751,Z574,Z574⟩,⟨(R u93 Z1495 93),Z6078,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2469,(R Z6855 u64 64),Z2469,Z2469⟩,⟨Z3579,(R Z7775 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z932,Z4980,Z932,Z932⟩,⟨(R u36 Z1840 36),(R (R Z6317 u16 16) u80 80),(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨Z2731,Z7216,Z2731,Z2731⟩⟩,⟨⟨Z321,Z4130,Z321,Z321⟩,⟨(R Z1145 u88 88),Z5236,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2157,(R Z6470 u88 88),Z2157,Z2157⟩,⟨(R u124 Z3028 124),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z491,Z4395,Z491,Z491⟩,⟨Z1355,Z5838,Z1355,Z1355⟩,⟨(R u124 Z2284 124),Z6658,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3382,Z7590,Z3382,Z3382⟩⟩,⟨⟨Z605,Z4779,Z605,Z605⟩,⟨(R u93 Z1527 93),Z6134,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3639,Z7818,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R Z7847 u64 64),(R u1 Z8 1)⟩,⟨(R Z613 u80 80),(R Z4792 u20 20),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1534 93),Z6144,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2515 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3954,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u27 Z954 27),Z5006,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z6324 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u120 (R u102 Z2763 102) 120),Z7249,(R u120 (R u102 Z2763 102) 120),(R u120 (R u102 Z2763 102) 120)⟩⟩,⟨⟨Z334,Z4146,Z334,Z334⟩,⟨Z1152,Z5262,Z1152,Z1152⟩,⟨Z2170,(R (R Z6489 u64 64) u88 88),Z2170,Z2170⟩,⟨(R u124 Z3082 124),(R (R Z7438 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z498,Z4426,Z498,Z498⟩,⟨(R u27 Z1362 27),Z5960,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2306 45),Z6696,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3413,Z7614,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z695 u16 16),Z4832,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6192,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),Z7011,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4006,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1029,(R Z5077 u20 20),Z1029,Z1029⟩,⟨(R u102 Z1972 102),Z6358,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u120 Z2871 120),Z7318,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z365,Z4203,Z365,Z365⟩,⟨(R Z1196 u88 88),(R Z5345 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2197,Z6540,Z2197,Z2197⟩,⟨(R u124 Z3098 124),(R (R Z7459 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u27 Z515 27),Z4529,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1416 27),Z6000,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2326 109),(R Z6778 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3465,(R (R Z7677 u64 64) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z772 u80 80),Z4916,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u39 (R u36 Z1770 36) 39),Z6250,(R u39 (R u36 Z1770 36) 39),(R u39 (R u36 Z1770 36) 39)⟩,⟨(R u49 Z2587 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z273 u38 38),Z4054,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u93 Z1076 93),Z5120,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z6401 u88 88),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u49 Z2908 49),(R Z7394 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4259 u20 20),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1287 93),Z5437,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2232,Z6578,Z2232,Z2232⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z559 u91 91),Z4676,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1484 93),Z6050,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2412 109),Z6829,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3542,Z7741,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z907 u20 20),Z4952,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u36 Z1828 36),(R (R Z6300 u16 16) u80 80),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u120 Z2661 120),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u102 Z293 102),Z4095,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1114,Z5208,Z1114,Z1114⟩,⟨(R u109 Z2116 109),Z6436,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2982,(R (R Z7418 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z472,Z4341,Z472,Z472⟩,⟨Z1336,Z5567,Z1336,Z1336⟩,⟨(R u36 Z2253 36),Z6620,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3333,Z7520,Z3333,Z3333⟩⟩,⟨⟨Z585,Z4757,Z585,Z585⟩,⟨Z1500,Z6088,Z1500,Z1500⟩,⟨Z2482,(R Z6868 u64 64),Z2482,Z2482⟩,⟨Z3596,(R Z7793 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z617 u80 80),Z4800,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1593 93),Z6154,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),Z6952,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z178,Z3978,Z178,Z178⟩,⟨Z981,Z5042,Z981,Z981⟩,⟨(R u102 Z1951 102),(R (R Z6332 u16 16) u80 80),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u120 Z2773 120),(R Z7291 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z348 u103 103),Z4163,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1160,Z5298,Z1160,Z1160⟩,⟨Z2177,Z6504,Z2177,Z2177⟩,⟨(R u124 Z3086 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z502,Z4445,Z502,Z502⟩,⟨(R u27 Z1369 27),(R (R Z5972 u16 16) u80 80),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u109 Z2314 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3434,(R Z7645 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z718 u80 80),Z4854,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6200,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z244,Z4023,Z244,Z244⟩,⟨(R Z1036 u88 88),Z5088,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u102 Z1976 102),Z6366,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u120 Z2878 120),(R Z7335 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z374 u16 16),Z4225,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1203,(R Z5367 u20 20),Z1203,Z1203⟩,⟨Z2209,Z6548,Z2209,Z2209⟩,⟨(R u124 Z3102 124),(R (R Z7464 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u27 Z522 27),Z4533,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1451,Z6008,Z1451,Z1451⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6783 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3491,Z7697,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4924,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6262,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2603 113),Z7130,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z281,Z4062,Z281,Z281⟩,⟨(R u93 Z1088 93),Z5142,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 (R u36 Z2037 36) 39),Z6410,(R u39 (R u36 Z2037 36) 39),(R u39 (R u36 Z2037 36) 39)⟩,⟨(R u113 Z2934 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4286 u20 20),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1310,Z5459,Z1310,Z1310⟩,⟨Z2237,Z6586,Z2237,Z2237⟩,⟨(R u124 Z3309 124),(R (R Z7484 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z563 u91 91),Z4736,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1488 93),Z6064,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6840,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3550,Z7749,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z923,Z4960,Z923,Z923⟩,⟨(R u36 Z1832 36),(R (R Z6308 u16 16) u80 80),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u124 Z2669 124),(R (R Z7195 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u39 Z307 39),Z4102,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1128,Z5216,Z1128,Z1128⟩,⟨Z2136,(R Z6454 u88 88),Z2136,Z2136⟩,⟨Z2992,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z476,Z4347,Z476,Z476⟩,⟨Z1345,Z5603,Z1345,Z1345⟩,⟨Z2269,Z6632,Z2269,Z2269⟩,⟨Z3351,(R Z7538 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z590 u16 16),(R Z4768 u20 20),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6114,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2486 u80 80),(R Z6882 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3616,Z7799,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4808,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z6172,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z6981 u64 64) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z188,(R Z3986 u20 20),Z188,Z188⟩,⟨(R Z986 u91 91),Z5060,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u102 Z1961 102),(R (R Z6342 u16 16) u80 80),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u63 (R u39 Z2804 39) 63),(R (R Z7298 u16 16) u80 80),(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R Z352 u103 103),Z4170,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1170 u31 31),(R Z5321 u20 20),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z2182,Z6522,Z2182,Z2182⟩,⟨(R u124 Z3090 124),(R (R Z7449 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z506,Z4449,Z506,Z506⟩,⟨(R u27 Z1376 27),Z5980,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u109 Z2318 109),Z6756,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3454,(R (R Z7659 u64 64) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z722,Z4904,Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6224,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z255,Z4027,Z255,Z255⟩,⟨(R Z1040 u88 88),Z5096,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u39 Z1983 39),Z6380,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7351,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4231,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5403 u20 20),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R Z2214 u47 47),Z6556,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7468 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u27 Z531 27),Z4651,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u124 Z1455 124),Z6016,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6787 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3498,Z7706,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z87,Z3817,Z87,Z87⟩,⟨(R u113 (R u65 Z866 65) 113),Z4932,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u36 Z1820 36),Z6270,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2613 113),(R Z7157 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z285,Z4067,Z285,Z285⟩,⟨Z1098,Z5178,Z1098,Z1098⟩,⟨(R u102 Z2071 102),Z6418,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u62 Z2952 62),(R (R Z7409 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z455,(R Z4296 u20 20),Z455,Z455⟩,⟨Z1321,Z5510,Z1321,Z1321⟩,⟨Z2241,Z6602,Z2241,Z2241⟩,⟨Z3319,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z568,Z4744,Z568,Z568⟩,⟨(R u93 Z1492 93),Z6072,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6848,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3572,(R Z7762 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z929,Z4972,Z929,Z929⟩,⟨(R u36 Z1836 36),(R (R Z6313 u16 16) u80 80),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2708 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u39 Z315 39),Z4123,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R Z1142 u88 88),Z5228,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2151,(R Z6462 u88 88),Z2151,Z2151⟩,⟨(R u63 (R u27 Z3012 27) 63),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u63 (R u27 Z3012 27) 63),(R u63 (R u27 Z3012 27) 63)⟩⟩,⟨⟨Z486,Z4352,Z486,Z486⟩,⟨Z1351,Z5732,Z1351,Z1351⟩,⟨(R u124 Z2278 124),Z6648,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3373,(R (R Z7577 u64 64) u88 88),Z3373,Z3373⟩⟩,⟨⟨Z599,Z4773,Z599,Z599⟩,⟨(R u29 Z1508 29),Z6128,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2505 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3620,(R Z7807 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4820,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1654 u88 88),Z6180,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2529 49),Z7002,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z192 u100 100),Z3993,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1019,Z5068,Z1019,Z1019⟩,⟨(R u102 Z1966 102),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7305 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z357,(R Z4192 u20 20),Z357,Z357⟩,⟨Z1190,(R Z5333 u20 20),Z1190,Z1190⟩,⟨Z2186,(R Z6532 u64 64),Z2186,Z2186⟩,⟨(R u124 Z3094 124),(R (R Z7453 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z510,Z4525,Z510,Z510⟩,⟨(R (R u27 Z1383 27) u31 31),Z5992,(R (R u27 Z1383 27) u31 31),(R (R u27 Z1383 27) u31 31)⟩,⟨(R u109 Z2322 109),Z6769,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3460,(R Z7667 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4908,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u102 Z1755 102),(R (R Z6236 u16 16) u80 80),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2577 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z264,Z4032,Z264,Z264⟩,⟨(R u29 Z1050 29),Z5108,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u39 Z1996 39),Z6388,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2893,(R Z7369 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4235,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5425,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2223,Z6570,Z2223,Z2223⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z545,Z4655,Z545,Z545⟩,⟨(R u124 Z1459 124),Z6030,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6805 u64 64),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3506,(R Z7722 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3845,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z883,(R Z4941 u20 20),Z883,Z883⟩,⟨(R u36 Z1824 36),Z6288,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2617 113),Z7177,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u102 Z289 102),Z4072,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1105,(R Z5197 u20 20),Z1105,Z1105⟩,⟨(R u45 Z2084 45),Z6428,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 Z2965 62),(R (R Z7413 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z463,Z4318,Z463,Z463⟩,⟨Z1328,Z5535,Z1328,Z1328⟩,⟨Z2246,Z6612,Z2246,Z2246⟩,⟨Z3325,(R Z7500 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z575,(R Z4752 u20 20),Z575,Z575⟩,⟨(R u93 Z1496 93),Z6080,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2472,Z6856,Z2472,Z2472⟩,⟨Z3589,Z7776,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z933,Z4984,Z933,Z933⟩,⟨(R u36 Z1843 36),(R (R Z6318 u16 16) u80 80),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2734,Z7224,Z2734,Z2734⟩⟩,⟨⟨Z328,Z4132,Z328,Z328⟩,⟨Z1146,Z5240,Z1146,Z1146⟩,⟨Z2158,(R Z6472 u88 88),Z2158,Z2158⟩,⟨(R u124 Z3033 124),(R (R Z7434 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z492,Z4399,Z492,Z492⟩,⟨Z1356,Z5918,Z1356,Z1356⟩,⟨(R u124 Z2287 124),Z6660,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3393,(R Z7596 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z606,(R Z4784 u20 20),Z606,Z606⟩,⟨(R u93 Z1528 93),Z6136,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2509 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3653,(R Z7826 u64 64),Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3704,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z614 u80 80),(R Z4793 u20 20),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1552 u126 126),Z6146,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2516 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z172,Z3974,Z172,Z172⟩,⟨(R Z959 u20 20),Z5007,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z6326 u16 16) u80 80),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u120 Z2764 120),Z7257,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z340,Z4147,Z340,Z340⟩,⟨Z1154,Z5263,Z1154,Z1154⟩,⟨Z2171,Z6496,Z2171,Z2171⟩,⟨(R u124 Z3083 124),(R (R Z7439 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z499,Z4427,Z499,Z499⟩,⟨(R u27 Z1363 27),Z5966,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u45 Z2310 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3417,(R Z7617 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z696,Z4833,Z696,Z696⟩,⟨Z1659,Z6194,Z1659,Z1659⟩,⟨(R u113 Z2550 113),(R Z7015 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4007,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1030,(R Z5081 u20 20),Z1030,Z1030⟩,⟨(R u102 Z1973 102),Z6360,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u120 Z2872 120),Z7325,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z366,Z4210,Z366,Z366⟩,⟨(R Z1197 u88 88),(R Z5346 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2198,Z6542,Z2198,Z2198⟩,⟨(R u124 Z3099 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u27 Z518 27),Z4530,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1419 27),Z6002,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2328 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3467,Z7689,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z773 u80 80),(R Z4921 u20 20),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1811,Z6254,Z1811,Z1811⟩,⟨(R u49 Z2588 49),(R Z7106 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z275,Z4055,Z275,Z275⟩,⟨(R u93 Z1077 93),Z5121,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z6402 u88 88),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u113 Z2921 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4260 u20 20),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1299 93),Z5438,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2233,Z6580,Z2233,Z2233⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R (R Z7480 u16 16) u80 80),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨Z560,Z4733,Z560,Z560⟩,⟨(R u93 Z1485 93),Z6052,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2421 109),Z6831,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3545,Z7742,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z920,Z4953,Z920,Z920⟩,⟨(R u36 Z1829 36),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u124 Z2663 124),(R (R Z7192 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z294,Z4098,Z294,Z294⟩,⟨Z1117,Z5209,Z1117,Z1117⟩,⟨(R u109 Z2121 109),Z6444,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2986 124),(R (R Z7421 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z473,Z4342,Z473,Z473⟩,⟨Z1341,Z5572,Z1341,Z1341⟩,⟨Z2255,Z6622,Z2255,Z2255⟩,⟨Z3335,Z7524,Z3335,Z3335⟩⟩,⟨⟨(R Z586 u16 16),Z4761,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1501 29),Z6096,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2483 u80 80),(R Z6873 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3613,(R Z7795 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4802,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1606,Z6156,Z1606,Z1606⟩,⟨Z2522,(R Z6973 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z179,Z3979,Z179,Z179⟩,⟨(R Z983 u91 91),(R Z5057 u20 20),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u102 Z1954 102),(R (R Z6334 u16 16) u80 80),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u120 (R u102 Z2776 102) 120),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4164,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1161,(R Z5313 u20 20),Z1161,Z1161⟩,⟨Z2178,Z6508,Z2178,Z2178⟩,⟨(R u124 Z3087 124),(R (R Z7445 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z503,Z4446,Z503,Z503⟩,⟨(R u27 Z1370 27),Z5974,(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨(R u109 Z2315 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3437,(R (R Z7651 u64 64) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z719 u80 80),Z4883,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6202,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),(R Z7067 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,Z4024,Z247,Z247⟩,⟨(R Z1037 u88 88),Z5089,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u39 Z1978 39),Z6368,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2880 120),(R Z7336 u88 88),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4227,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1204,(R Z5368 u20 20),Z1204,Z1204⟩,⟨(R Z2210 u47 47),Z6550,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 Z3103 124),(R (R Z7465 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u27 Z524 27),Z4534,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u124 Z1452 124),Z6010,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2333 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3493,Z7699,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4926,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1815 u100 100),Z6264,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2604 113),(R Z7144 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4063,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1091,Z5143,Z1091,Z1091⟩,⟨(R u39 Z2039 39),Z6412,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2939 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4288 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1311,Z5488,Z1311,Z1311⟩,⟨Z2238,Z6588,Z2238,Z2238⟩,⟨(R u120 Z3310 120),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z564 u91 91),Z4737,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1489 93),Z6066,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6841,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3564,Z7750,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z924,Z4961,Z924,Z924⟩,⟨(R u36 Z1833 36),(R (R Z6309 u16 16) u80 80),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R Z7196 u16 16) u80 80),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z308,Z4103,Z308,Z308⟩,⟨Z1138,Z5217,Z1138,Z1138⟩,⟨Z2139,(R Z6456 u88 88),Z2139,Z2139⟩,⟨(R Z2997 u126 126),(R (R (R Z7425 u16 16) u80 80) u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z477,Z4349,Z477,Z477⟩,⟨Z1347,Z5632,Z1347,Z1347⟩,⟨(R u124 Z2271 124),Z6636,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3352,Z7546,Z3352,Z3352⟩⟩,⟨⟨(R Z591 u16 16),Z4769,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1505 29),Z6118,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2487 u80 80),(R (R Z6886 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3617,Z7800,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4813,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z6173 u16 16) u80 80),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2526 49),Z6984,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z189 u100 100),(R Z3988 u20 20),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z988 u91 91),Z5062,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u102 Z1962 102),(R (R Z6344 u16 16) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u63 (R u39 Z2807 39) 63),(R (R Z7300 u16 16) u80 80),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z353,Z4171,Z353,Z353⟩,⟨(R Z1172 u31 31),(R Z5322 u20 20),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2183,Z6524,Z2183,Z2183⟩,⟨(R u124 Z3091 124),(R (R Z7450 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z507,Z4450,Z507,Z507⟩,⟨(R u27 Z1380 27),(R Z5984 u88 88),(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R u109 Z2319 109),(R Z6763 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3455,(R Z7660 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z724,(R Z4905 u20 20),Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6228,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z258,Z4028,Z258,Z258⟩,⟨(R Z1041 u88 88),Z5097,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u39 Z1984 39),Z6382,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z7354,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z380,Z4232,Z380,Z380⟩,⟨(R (R Z1224 u20 20) u56 56),Z5418,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R Z2215 u47 47),Z6560,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7469 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z539,Z4652,Z539,Z539⟩,⟨Z1456,Z6020,Z1456,Z1456⟩,⟨(R u109 Z2356 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3500,(R Z7711 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4937 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u36 Z1821 36),Z6272,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2614 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u102 Z286 102),Z4068,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1099,(R Z5193 u20 20),Z1099,Z1099⟩,⟨(R u120 (R u102 Z2072 102) 120),Z6420,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨(R u62 Z2953 62),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z459,Z4314,Z459,Z459⟩,⟨Z1322,Z5514,Z1322,Z1322⟩,⟨Z2242,Z6604,Z2242,Z2242⟩,⟨Z3320,Z7490,Z3320,Z3320⟩⟩,⟨⟨Z569,Z4745,Z569,Z569⟩,⟨(R u93 Z1493 93),Z6074,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2466,Z6849,Z2466,Z2466⟩,⟨Z3575,Z7769,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z930,Z4973,Z930,Z930⟩,⟨(R u36 Z1837 36),(R (R Z6314 u16 16) u80 80),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2719 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u39 Z318 39),Z4124,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R Z1143 u88 88),Z5229,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2152,(R Z6464 u88 88),Z2152,Z2152⟩,⟨(R u63 (R u27 Z3017 27) 63),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u63 (R u27 Z3017 27) 63),(R u63 (R u27 Z3017 27) 63)⟩⟩,⟨⟨Z488,Z4369,Z488,Z488⟩,⟨Z1353,Z5733,Z1353,Z1353⟩,⟨(R u124 Z2280 124),Z6654,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3375,Z7585,Z3375,Z3375⟩⟩,⟨⟨Z600,Z4777,Z600,Z600⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6130,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2506 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3632,(R Z7814 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z671,Z4821,Z671,Z671⟩,⟨(R Z1655 u80 80),Z6182,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2530 49),Z7004,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z193 u100 100),Z3994,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1023,(R Z5073 u20 20),Z1023,Z1023⟩,⟨(R u102 Z1967 102),Z6350,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u120 Z2867 120),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z359,Z4194,Z359,Z359⟩,⟨Z1193,(R Z5334 u20 20),Z1193,Z1193⟩,⟨Z2187,Z6534,Z2187,Z2187⟩,⟨(R u124 Z3095 124),(R (R Z7454 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z511,Z4526,Z511,Z511⟩,⟨(R (R u27 Z1385 27) u31 31),Z5994,(R (R u27 Z1385 27) u31 31),(R (R u27 Z1385 27) u31 31)⟩,⟨(R u109 Z2323 109),Z6771,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3462,(R Z7668 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3771,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z767,Z4910,Z767,Z767⟩,⟨(R u102 Z1756 102),Z6238,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2578 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z268,Z4050,Z268,Z268⟩,⟨(R u29 Z1057 29),Z5109,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6392,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u49 Z2895 49),Z7371,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4254 u20 20),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1260 29),Z5426,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2224,Z6572,Z2224,Z2224⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7475 u16 16) u80 80),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z547,Z4656,Z547,Z547⟩,⟨(R Z1460 u91 91),(R (R Z6042 u16 16) u80 80),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2362 109),Z6811,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3525,Z7733,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z904 u20 20),(R Z4945 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u36 Z1825 36),(R (R Z6293 u16 16) u80 80),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2628,Z7185,Z2628,Z2628⟩⟩,⟨⟨Z290,Z4078,Z290,Z290⟩,⟨Z1107,(R Z5201 u20 20),Z1107,Z1107⟩,⟨Z2107,Z6430,Z2107,Z2107⟩,⟨(R Z2970 u60 60),(R (R Z7414 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z465,Z4320,Z465,Z465⟩,⟨Z1329,Z5536,Z1329,Z1329⟩,⟨(R u36 Z2247 36),Z6614,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3327,(R Z7503 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z579,Z4753,Z579,Z579⟩,⟨(R u93 Z1497 93),Z6082,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2473,Z6857,Z2473,Z2473⟩,⟨Z3591,(R Z7781 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z139,Z3885,Z139,Z139⟩,⟨Z934,Z4985,Z934,Z934⟩,⟨(R u36 Z1844 36),(R (R Z6320 u16 16) u80 80),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u62 Z2743 62),Z7225,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z329,Z4134,Z329,Z329⟩,⟨(R Z1147 u88 88),Z5241,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2159,(R Z6474 u88 88),Z2159,Z2159⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z7435 u16 16) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z495,Z4402,Z495,Z495⟩,⟨Z1357,Z5954,Z1357,Z1357⟩,⟨(R Z2290 u100 100),Z6662,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3395,(R Z7604 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z607,(R Z4785 u20 20),Z607,Z607⟩,⟨(R u93 Z1529 93),Z6138,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2510 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3656,Z7828,Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35195 ok35195)
