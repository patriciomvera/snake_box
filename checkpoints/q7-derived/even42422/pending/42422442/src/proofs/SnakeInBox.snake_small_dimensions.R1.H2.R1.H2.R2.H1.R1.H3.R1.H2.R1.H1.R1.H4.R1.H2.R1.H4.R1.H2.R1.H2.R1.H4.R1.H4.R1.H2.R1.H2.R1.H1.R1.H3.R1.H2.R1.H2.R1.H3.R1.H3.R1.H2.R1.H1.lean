import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s27570 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13087506460) (lf 9003074047650059616292) (lf 90117)) (node (lf 7046897701) (lf 954846691403137048) (lf 7046897701) (lf 7046897701)) (node (lf 1035937878814244998) (lf 900815590502498350) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407344877742) (lf 1044920335634071572) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11610988683) (lf 819750800632234030) (lf 8707800060372300988486) (lf 11610988683)) (node (lf 131403384971407) (lf 9297978754052024352796) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704818709) (lf 864791189114060854) (lf 5704818709) (lf 5704818709)) (node (lf 1024123) (lf 1062946277337956400) (lf 1024123) (lf 1024123))) (node (node (lf 47830836387863) (lf 14228414548) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730988573316399126) (lf 98966650126366) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510321741) (lf 13422395464) (lf 6510321741) (lf 6510321741)) (node (lf 3326245) (lf 1108019659154571380) (lf 3326245) (lf 3326245))) (node (node (lf 990895282651873420) (lf 9297870665461944008728) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12684992669) (lf 8264961094718503436332) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 9371954913417183887446) (lf 16443613413) (lf 16443613413)) (node (lf 3309933) (lf 1099008059235991560) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1597587) (lf 864780749256523806) (lf 8707908129171172032550) (lf 1597587)) (node (lf 15771984011) (lf 6715326497336932417564) (lf 15771984011) (lf 15771984011)) (node (lf 4899512329) (lf 954858786031042606) (lf 4899512329) (lf 4899512329)) (node (lf 13577312605488242360368) (lf 1130494776941264932) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11745353871) (lf 1144013272338382900) (lf 11745353871) (lf 11745353871)) (node (lf 7583703085) (lf 10469605404) (lf 7583703085) (lf 7583703085)) (node (lf 5839052823) (lf 1008906378532192310) (lf 5839052823) (lf 5839052823)) (node (lf 2089087) (lf 130852286480440) (lf 2089087) (lf 2089087))) (node (node (lf 118209782145171) (lf 17046683715) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655833) (lf 7896071241543333707806) (lf 3825655833) (lf 3825655833)) (node (lf 6510338135) (lf 1008916275210747976) (lf 6510338135) (lf 6510338135)) (node (lf 3391803) (lf 792723697592205320) (lf 3391803) (lf 3391803))) (node (node (lf 4362313753) (lf 95667712540696) (lf 4362313753) (lf 4362313753)) (node (lf 12953575599) (lf 9371846803936382615596) (lf 12953575599) (lf 12953575599)) (node (lf 15638257863) (lf 91269867290632) (lf 15638257863) (lf 15638257863)) (node (lf 3219847) (lf 9076861011850404134926) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 107212987826206) (lf 8781532981377116962864) (lf 13221798021)) (node (lf 130304007577771) (lf 94568469331996) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772246155) (lf 9371765743541136310324) (lf 15772246155) (lf 15772246155)) (node (lf 13724936101521842143284) (lf 1098968479434702884) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 14161207443) (lf 13087801408) (lf 14161207443) (lf 14161207443)) (node (lf 16308953267) (lf 8265105201110486532124) (lf 16308953267) (lf 16308953267)) (node (lf 5839069209) (lf 9298167919530025418806) (lf 5839069209) (lf 5839069209)) (node (lf 139654889996480) (lf 1130534361507938372) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 31337759301641) (lf 1144037459110920227) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548459) (lf 139648580960286) (lf 1548459) (lf 1548459)) (node (lf 15101321425) (lf 1144030862041055308) (lf 15101321425) (lf 15101321425)) (node (lf 3342661) (lf 1098969576328445960) (lf 3342661) (lf 3342661))) (node (node (lf 6778363941) (lf 819738700165857304) (lf 6778363941) (lf 6778363941)) (node (lf 12953559217) (lf 8265105209906579554348) (lf 12953559217) (lf 12953559217)) (node (lf 109412288176133265261412394) (lf 138004682096648) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 734172511369134104) (lf 9076861016248450646038) (lf 734172511369134104) (lf 734172511369134104)))) (node (node (node (lf 891803995751956615) (lf 107213927055404) (lf 1062977062656868408) (lf 891803995751956615)) (node (lf 1433647) (lf 9371729701549977747484) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 116560312827956) (lf 1712209) (lf 1712209)) (node (lf 17114783987) (lf 1062940781927301158) (lf 17114783987) (lf 17114783987))) (node (node (lf 117108525703317) (lf 622627) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322458773) (lf 7895981169550786134046) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 123158187999296) (lf 1810643) (lf 1810643)) (node (lf 3326217) (lf 1130537660848177232) (lf 3326217) (lf 3326217))) (node (node (lf 1253526) (lf 7895909108658213191704) (lf 1253526) (lf 1253526)) (node (lf 4362575917) (lf 783720898263105580) (lf 4362575917) (lf 4362575917)) (node (lf 1925315) (lf 138552827412566) (lf 1925315) (lf 1925315)) (node (lf 3342681) (lf 891820483057057800) (lf 3342681) (lf 3342681))) (node (node (lf 1035927981061849222) (lf 7822320290746845429784) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 100067235512366) (lf 117111478853765) (lf 117111478853765)) (node (lf 139104127590573) (lf 1130533258238197772) (lf 139104127590573) (lf 139104127590573)) (node (lf 1008913529116033048) (lf 9076590807967389319204) (lf 1008913529116033048) (lf 1008913529116033048))))) (node (node (node (node (lf 1138821) (lf 85769423708188) (lf 8560081975002093977638) (lf 1138821)) (node (lf 7046832137) (lf 963853890657894424) (lf 7046832137) (lf 7046832137)) (node (lf 4899528773) (lf 1008901980485681198) (lf 4899528773) (lf 4899528773)) (node (lf 62129856946257) (lf 1071941933398343700) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11611119757) (lf 95668451278894) (lf 9076861042636729712710) (lf 11611119757)) (node (lf 8781442908838841073806) (lf 105563585773596) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134704470319301) (lf 864791191529979958) (lf 134704470319301) (lf 134704470319301)) (node (lf 2089211) (lf 1098975076504469552) (lf 2089211) (lf 2089211))) (node (node (lf 84023517546404981246148614) (lf 14362001475) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968320663) (lf 9371756724247253647390) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369941) (lf 1135017065582264392) (lf 8389369941) (lf 8389369941)) (node (lf 3391789) (lf 675621309442588680) (lf 3391789) (lf 3391789))) (node (node (lf 86441664369572064459407374) (lf 6715389545532692463640) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 105564659515436) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 1135030259722092640) (lf 16443547813) (lf 16443547813)) (node (lf 3375473) (lf 8707601870102859120652) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1409359877) (lf 10940039198) (lf 9076870032243798425638) (lf 1409359877)) (node (lf 26941055082509) (lf 86871887822876) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028745) (lf 9298122879135705120814) (lf 7047028745) (lf 7047028745)) (node (lf 16443662547) (lf 137999715598372) (lf 16443662547) (lf 16443662547))) (node (node (lf 14027202703) (lf 12215148598) (lf 14027202703) (lf 14027202703)) (node (lf 11879702701) (lf 1134992876326453276) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068487) (lf 116560447045686) (lf 135804653068487) (lf 135804653068487)) (node (lf 115457101795695841518534718) (lf 135250333057080) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 118209782145159) (lf 116561319690324) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543129) (lf 10603823134) (lf 4362543129) (lf 4362543129)) (node (lf 6376054815) (lf 1144024264971518024) (lf 6376054815) (lf 6376054815)) (node (lf 3522875) (lf 1044925280483049480) (lf 3522875) (lf 3522875))) (node (node (lf 1297071879068287000) (lf 783709905562746904) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 12819292319) (lf 1008900880974053420) (lf 12819292319) (lf 12819292319)) (node (lf 16040911015) (lf 10402332680) (lf 16040911015) (lf 16040911015)) (node (lf 3441021) (lf 8707655917696434176020) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1543577607) (lf 1144003926154002462) (lf 8707908134668730171440) (lf 1543577607)) (node (lf 97318390243469) (lf 9371720694350722990108) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710789) (lf 7896071253637961613364) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104664576181) (lf 792724802137096230) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 29139004497941) (lf 963877535526600768) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864371) (lf 1008892085954936860) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510157849) (lf 9372080996614564446262) (lf 6510157849) (lf 6510157849)) (node (lf 3285391) (lf 1044943975603830854) (lf 3285391) (lf 3285391))) (node (node (lf 3825410069) (lf 139648916504688) (lf 3825410069) (lf 3825410069)) (node (lf 1564843) (lf 9298113863140357341214) (lf 1564843) (lf 1564843)) (node (lf 843811) (lf 123152819290188) (lf 843811) (lf 843811)) (node (lf 3260743) (lf 936845484885409800) (lf 3260743) (lf 3260743))) (node (node (lf 810742502000967812) (lf 8264961083723387158552) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 614467) (lf 1008900882047959084) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 138005219033096) (lf 16040943819) (lf 16040943819)) (node (lf 774708756306296856) (lf 7674593222366639472676) (lf 774708756306296856) (lf 774708756306296856)))) (node (node (node (lf 1006739467) (lf 954857684640227372) (lf 7674737355146901635140) (lf 1006739467)) (node (lf 25841409253391) (lf 7896017197248293535772) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192777) (lf 138550545711156) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114783927) (lf 96767425577008) (lf 17114783927) (lf 17114783927))) (node (node (lf 99516339626117) (lf 116553870311459) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098977826827436180) (lf 9371720695450234617886) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827027) (lf 7896161332227578953792) (lf 1827027) (lf 1827027)) (node (lf 3211535) (lf 1130534363923857512) (lf 3211535) (lf 3211535))) (node (node (lf 1286299) (lf 9371648634557661675544) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 783720900679024684) (lf 4094074909) (lf 4094074909)) (node (lf 1876069) (lf 139653010145376) (lf 1876069) (lf 1876069)) (node (lf 3490139) (lf 1071964470836232200) (lf 3490139) (lf 3490139))) (node (node (lf 2617548809) (lf 10201169944) (lf 2617548809) (lf 2617548809)) (node (lf 1026930679425286276) (lf 9371765740242601426990) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 138554371817644) (lf 85221681070094) (lf 138554371817644) (lf 138554371817644)) (node (lf 1144003925751349272) (lf 1062939679261130788) (lf 1144003925751349272) (lf 1144003925751349272))))) (node (node (node (node (lf 1138823) (lf 774706001822973982) (lf 882796790993584166) (lf 1138823)) (node (lf 3154485291) (lf 9298167903037351002136) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 116559910174766) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856716849) (lf 882790749182656534) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 25840603750411) (lf 864790095440904244) (lf 8781713156148537688168) (lf 25840603750411)) (node (lf 1450033) (lf 9298023790048298139676) (lf 1450033) (lf 1450033)) (node (lf 134704470204565) (lf 7822320307239519846454) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020088513050675347548) (lf 138001863180344) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 87421443301511) (lf 15033983072) (lf 87421443301511) (lf 87421443301511)) (node (lf 1107986125593821334) (lf 7822239229252087496734) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8389369885) (lf 13422690376) (lf 8389369885) (lf 8389369885)) (node (lf 3359023) (lf 81367618715656) (lf 3359023) (lf 3359023))) (node (node (lf 999903581552459918) (lf 7895981166252251250712) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523358271) (lf 864785693971841068) (lf 8523358271) (lf 8523358271)) (node (lf 7047274567) (lf 137998104625160) (lf 7047274567) (lf 7047274567)) (node (lf 3195253) (lf 8707745985290935238668) (lf 3195253) (lf 3195253)))) (node (node (node (lf 4630618117) (lf 954870333990141982) (lf 1062946276330897456) (lf 4630618117)) (node (lf 90671650296583557193433100) (lf 711654510547943452) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035269) (lf 9371954891426951331886) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224480056519836713138) (lf 1130512369127571492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114361021612172) (lf 1135007172595253302) (lf 114361021612172) (lf 114361021612172)) (node (lf 1466419) (lf 123155772080156) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 138550679928886) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089213) (lf 1130512371275055172) (lf 2089213) (lf 2089213))) (node (node (lf 7896026202252887867526) (lf 117658683834454) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499739) (lf 86868935409694) (lf 499739) (lf 499739)) (node (lf 15101321375) (lf 15033172044) (lf 15101321375) (lf 15101321375)) (node (lf 3473729) (lf 792724797103849480) (lf 3473729) (lf 3473729))) (node (node (lf 352291) (lf 810731500911099928) (lf 352291) (lf 352291)) (node (lf 17114325151) (lf 117659287601196) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 108862053597192) (lf 1908841) (lf 1908841)) (node (lf 3359103) (lf 7674584207470803320854) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4764917767) (lf 783720897659125804) (lf 891820483057057848) (lf 4764917767)) (node (lf 130304812884133) (lf 7379481341585722294300) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 8265042163909842763828) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443547829) (lf 882796796832153638) (lf 16443547829) (lf 16443547829))) (node (node (lf 83418980840616371656237060) (lf 1135012670153392192) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93089501971846011145191444) (lf 1144000075715706908) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1549291054011318296) (lf 12885524544) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3416479) (lf 1071965573368102982) (lf 3416479) (lf 3416479))) (node (node (lf 3825410057) (lf 6346382606463792283672) (lf 3825410057) (lf 3825410057)) (node (lf 1466523) (lf 9298122870339612098590) (lf 1466523) (lf 1466523)) (node (lf 1990885) (lf 1144052852273938508) (lf 1990885) (lf 1990885)) (node (lf 3457357) (lf 1098975073886666760) (lf 3457357) (lf 3457357))) (node (node (lf 8412526040113556504708) (lf 864774696439644184) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 1144008871808729132) (lf 1663171) (lf 1663171)) (node (lf 62129722712141) (lf 85221546852364) (lf 62129722712141) (lf 62129722712141)) (node (lf 864774695835664408) (lf 792723698129174564) (lf 864774695835664408) (lf 864774695835664408)))) (node (node (node (lf 11476787339) (lf 94568939651116) (lf 9002902928456405270596) (lf 11476787339)) (node (lf 91277957880799342247591950) (lf 9371756723147742019612) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5839167571) (lf 9298113875234985246772) (lf 5839167571) (lf 5839167571)) (node (lf 140204310323415) (lf 891809493645049904) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 6641530511650192507012) (lf 117653516156995) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772796967) (lf 95668115193886) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728715) (lf 9371900858127027437632) (lf 1728715) (lf 1728715)) (node (lf 3391773) (lf 1071986464089030764) (lf 3391773) (lf 3391773))) (node (node (lf 1286173) (lf 7084261376612771282968) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 98967589650476) (lf 8389107741) (lf 8389107741)) (node (lf 7315693637) (lf 963886876006727764) (lf 7315693637) (lf 7315693637)) (node (lf 3195235) (lf 1062958370958917640) (lf 3195235) (lf 3195235))) (node (node (lf 7046832167) (lf 1143997876692156440) (lf 7046832167) (lf 7046832167)) (node (lf 12027664485213765386246) (lf 7896071250339426730030) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129856929839) (lf 1062934733740933134) (lf 62129856929839) (lf 62129856929839)) (node (lf 774708756574732316) (lf 7674737337554715590692) (lf 774708756574732316) (lf 774708756574732316))))) (node (node (node (node (lf 1204363) (lf 810737553727979550) (lf 1062940778772758566) (lf 1204363)) (node (lf 11611234443) (lf 9372080980121890029592) (lf 11611234443) (lf 11611234443)) (node (lf 5436416069) (lf 138550143057966) (lf 5436416069) (lf 5436416069)) (node (lf 62129454063665) (lf 1062934734277804054) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671480971) (lf 1008905283517022260) (lf 10671480971) (lf 10671480971)) (node (lf 4362477615) (lf 8265042150715703230492) (lf 4362477615) (lf 4362477615)) (node (lf 1098995421161226388) (lf 9298059833138968330294) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 114852565098911132447113276) (lf 127553751547960) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 118207768879239) (lf 16912769148) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655861) (lf 9371765731446508404766) (lf 3825655861) (lf 3825655861)) (node (lf 16980353237) (lf 8265096218100487585864) (lf 16980353237) (lf 16980353237)) (node (lf 3359031) (lf 792716001010696200) (lf 3359031) (lf 3359031))) (node (node (lf 6509813789) (lf 9371720692151699734552) (lf 6509813789) (lf 6509813789)) (node (lf 4228243487) (lf 7822320301741961707564) (lf 4228243487) (lf 4228243487)) (node (lf 7986798631) (lf 85222217662472) (lf 7986798631) (lf 7986798631)) (node (lf 3277175) (lf 6493992582353198022670) (lf 3277175) (lf 3277175)))) (node (node (node (lf 11074117765) (lf 1008895937332641822) (lf 7305793455477668479024) (lf 11074117765)) (node (lf 90673421238057828838834188) (lf 6715389547731715719196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 127556839325892) (lf 7084369478396991160372) (lf 127556839325892) (lf 127556839325892)) (node (lf 68727329169461) (lf 1062939682415673380) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659219) (lf 105564055633984) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 7896161312436369653788) (lf 12282405043) (lf 12282405043)) (node (lf 6510272597) (lf 954863184077553718) (lf 6510272597) (lf 6510272597)) (node (lf 2072801) (lf 1130531062973005892) (lf 2072801) (lf 2072801))) (node (node (lf 1677910037) (lf 1144031961552699459) (lf 1677910037) (lf 1677910037)) (node (lf 417835) (lf 117658348077086) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 963886874261880908) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 936839987327189000) (lf 3195205) (lf 3195205))) (node (node (lf 1400995) (lf 8264952076524132401176) (lf 1400995) (lf 1400995)) (node (lf 4362575929) (lf 139649520484396) (lf 4362575929) (lf 4362575929)) (node (lf 15638241481) (lf 138004279394312) (lf 15638241481) (lf 15638241481)) (node (lf 3473791) (lf 891795194289520662) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13355835527) (lf 864785690951942188) (lf 1044943972181000248) (lf 13355835527)) (node (lf 8707655931444491223180) (lf 7895990175650529263644) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344237589254090412032012) (lf 954862082686812212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298262528114529304756) (lf 1130517866820010022) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 99516339626131) (lf 1008916278633300040) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593222676) (lf 7084324430306089467934) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 778267) (lf 1135012667535753280) (lf 778267) (lf 778267)) (node (lf 3178761) (lf 1130531063778312272) (lf 3178761) (lf 3178761))) (node (node (lf 10268885140) (lf 7379400274593406222360) (lf 10268885140) (lf 10268885140)) (node (lf 2056347) (lf 1134993975838375966) (lf 2056347) (lf 2056347)) (node (lf 1990887) (lf 138552693194836) (lf 1990887) (lf 1990887)) (node (lf 3211609) (lf 127550328602632) (lf 3211609) (lf 3211609))) (node (node (lf 127005875364007) (lf 8265006119719660945432) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943860034904130) (lf 98967723868206) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 68726792429613) (lf 936833944040112140) (lf 68726792429613) (lf 68726792429613)) (node (lf 10201096216) (lf 8560081973902582349860) (lf 10201096216) (lf 10201096216)))) (node (node (node (lf 42334217805837) (lf 1135014320024813612) (lf 8707908145663846449220) (lf 42334217805837)) (node (lf 105015240155303) (lf 100066027552796) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 9298167918430513791028) (lf 14430134419) (lf 14430134419)) (node (lf 16577896681) (lf 1044931880975925296) (lf 16577896681) (lf 16577896681))) (node (node (lf 7822230220957683957892) (lf 138551552344140) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424767508503) (lf 783713204097630238) (lf 65424767508503) (lf 65424767508503)) (node (lf 1663131) (lf 1008911877164236864) (lf 1663131) (lf 1663131)) (node (lf 3408159) (lf 1108015261108060268) (lf 3408159) (lf 3408159))) (node (node (lf 121506572181645) (lf 7822131139562495524888) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980123837) (lf 7379517379178834346028) (lf 16980123837) (lf 16980123837)) (node (lf 15906709733) (lf 9371954912317672259668) (lf 15906709733) (lf 15906709733)) (node (lf 3211625) (lf 1071971067906097160) (lf 3211625) (lf 3211625))) (node (node (lf 3825606693) (lf 10201464856) (lf 3825606693) (lf 3825606693)) (node (lf 118210990497927) (lf 900815588086579246) (lf 118210990497927) (lf 118210990497927)) (node (lf 140203773485231) (lf 792718756500865044) (lf 140203773485231) (lf 140203773485231)) (node (lf 878307490923020316) (lf 9002947946860493013028) (lf 878307490923020316) (lf 878307490923020316)))))) (node (node (node (node (node (lf 155653) (lf 1008895937198424092) (lf 9076861023945032040484) (lf 155653)) (node (lf 7046733833) (lf 9298113859841822457880) (lf 7046733833) (lf 7046733833)) (node (lf 8486466154191170060422) (lf 9298059828740921819182) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139654017663150) (lf 1130531059751780372) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 95118293049483) (lf 864786796906020910) (lf 8707908146763358076998) (lf 95118293049483)) (node (lf 131403384938639) (lf 9371765730346996776988) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433429) (lf 105565330604086) (lf 7852433429) (lf 7852433429)) (node (lf 1040507) (lf 1130533260654116912) (lf 1040507) (lf 1040507))) (node (node (lf 47832447000599) (lf 14227767363) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 8264952079822667284510) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389402717) (lf 954873077803089992) (lf 8389402717) (lf 8389402717)) (node (lf 3457321) (lf 1130538762775740532) (lf 3457321) (lf 3457321))) (node (node (lf 8117414155484147122316) (lf 9371657641756916432920) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091053) (lf 9297978762848117375020) (lf 16980091053) (lf 16980091053)) (node (lf 15906676933) (lf 1135024762163953750) (lf 15906676933) (lf 15906676933)) (node (lf 3244399) (lf 1108015258624950280) (lf 3244399) (lf 3244399)))) (node (node (node (lf 7158066364012550996100) (lf 864777994370547742) (lf 8781695105466144456742) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 7084261378811794538524) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 9298113871936450363438) (lf 57729259970569) (lf 57729259970569)) (node (lf 13577312604388730732592) (lf 792723704772952100) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 783713206178758790) (lf 1144013269854871604) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 62126769446957) (lf 963856087936237596) (lf 62126769446957) (lf 62126769446957)) (node (lf 7986667543) (lf 100063074943030) (lf 7986667543) (lf 7986667543)) (node (lf 14093884496544902529086) (lf 138004682096696) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 100615985488007) (lf 17047249022) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543157) (lf 8265006123018195828766) (lf 4362543157) (lf 4362543157)) (node (lf 8523620447) (lf 9298167929425630068808) (lf 8523620447) (lf 8523620447)) (node (lf 3440955) (lf 90163711868936) (lf 3440955) (lf 3440955))) (node (node (lf 6509797401) (lf 7822203197156533583896) (lf 6509797401) (lf 6509797401)) (node (lf 12953575583) (lf 11543347244) (lf 12953575583) (lf 12953575583)) (node (lf 15638257831) (lf 137999849668616) (lf 15638257831) (lf 15638257831)) (node (lf 3375485) (lf 6494001592850987663380) (lf 3375485) (lf 3375485)))) (node (node (node (lf 882795696851353733) (lf 1134996726899245086) (lf 8560181059691454447664) (lf 882795696851353733)) (node (lf 130303739125925) (lf 8264916049926136627228) (lf 130303739125925) (lf 130303739125925)) (node (lf 128656485138570) (lf 864790089602433076) (lf 128656485138570) (lf 128656485138570)) (node (lf 16980549875) (lf 1130537657895387172) (lf 16980549875) (lf 16980549875))) (node (node (lf 7748434236364146507923) (lf 954868679756505152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929043885775664726162) (lf 963856089681149980) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510256201) (lf 9371954895824997842998) (lf 6510256201) (lf 6510256201)) (node (lf 3187075) (lf 1107993270875504708) (lf 3187075) (lf 3187075))) (node (node (lf 1677910025) (lf 1144037461594194016) (lf 1677910025) (lf 1677910025)) (node (lf 1548443) (lf 7896161313535881281566) (lf 1548443) (lf 1548443)) (node (lf 15101305041) (lf 117655261069388) (lf 15101305041) (lf 15101305041)) (node (lf 3162439) (lf 96760781733896) (lf 3162439) (lf 3162439))) (node (node (lf 88255274414894044026257412) (lf 100065759117336) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115624304816) (lf 963864885774172204) (lf 106115624304816) (lf 106115624304816)) (node (lf 16040960235) (lf 134150821412872) (lf 16040960235) (lf 16040960235)) (node (lf 878287699444989976) (lf 6494001601647080685604) (lf 878287699444989976) (lf 878287699444989976)))) (node (node (node (lf 4899151881) (lf 11544059948) (lf 1071986461069115448) (lf 4899151881)) (node (lf 26941189316623) (lf 7084360458003596869660) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750395977) (lf 117659824472116) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880279) (lf 1130533259983028262) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516071190661) (lf 1335372) (lf 99516071190661) (lf 99516071190661)) (node (lf 846776247694688404) (lf 8264916051025648255006) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810635) (lf 12885819456) (lf 1810635) (lf 1810635)) (node (lf 3195149) (lf 1130538760359821392) (lf 3195149) (lf 3195149))) (node (node (lf 1253524) (lf 8264843990133075312664) (lf 1253524) (lf 1253524)) (node (lf 4362575901) (lf 95669054717996) (lf 4362575901) (lf 4362575901)) (node (lf 1925283) (lf 139652339056726) (lf 1925283) (lf 1925283)) (node (lf 3359067) (lf 936856480001851400) (lf 3359067) (lf 3359067))) (node (node (lf 8486322024707295297670) (lf 8265042148516679974936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377182341) (lf 7822239238048180518958) (lf 125908377182341) (lf 125908377182341)) (node (lf 138554371817700) (lf 1130534357749841932) (lf 138554371817700) (lf 138554371817700)) (node (lf 89620399128600) (lf 882795691481956388) (lf 89620399128600) (lf 89620399128600))))) (node (node (node (node (lf 1204357) (lf 107212853608476) (lf 8707655927592038826022) (lf 1204357)) (node (lf 7046897673) (lf 9298122867041077215256) (lf 7046897673) (lf 7046897673)) (node (lf 57729259987013) (lf 95665028431918) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856946225) (lf 738675561106538518) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 95118293049477) (lf 1135002774548742190) (lf 8707908152260916215888) (lf 95118293049477)) (node (lf 8781505959783715651726) (lf 7896071240443822080028) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 117112149942421) (lf 9298023804341949300790) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056435) (lf 1130537658700693552) (lf 2056435) (lf 2056435))) (node (node (lf 87421443301523) (lf 14362894422) (lf 87421443301523) (lf 87421443301523)) (node (lf 855784546461073558) (lf 7084369466302363254814) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6241820701) (lf 1144024264971223112) (lf 6241820701) (lf 6241820701)) (node (lf 3440941) (lf 738671705165299720) (lf 3440941) (lf 3440941))) (node (node (lf 855771350710796430) (lf 7084324427007554584600) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592311) (lf 7822284272944942678060) (lf 4362592311) (lf 4362592311)) (node (lf 15369543845) (lf 9372081019704308629600) (lf 15369543845) (lf 15369543845)) (node (lf 3408241) (lf 792710503989641228) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2483101701) (lf 10603749406) (lf 882802288551723056) (lf 2483101701)) (node (lf 59926672416805) (lf 7822131141761518780444) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614661) (lf 9371909855430677545006) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443662515) (lf 882795697320525860) (lf 16443662515) (lf 16443662515))) (node (node (lf 14027202701) (lf 12214362166) (lf 14027202701) (lf 14027202701)) (node (lf 12953460911) (lf 1144000075715411996) (lf 12953460911) (lf 12953460911)) (node (lf 122609976533143) (lf 117659958689846) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783983) (lf 138005219033144) (lf 17114783983) (lf 17114783983))) (node (node (lf 6715326495144419672198) (lf 1135023667417153620) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11511056563710617616408) (lf 954849988058906654) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 8523603999) (lf 9372081006510169096264) (lf 8523603999) (lf 8523603999)) (node (lf 3350935) (lf 1062939679260966920) (lf 3350935) (lf 3350935))) (node (node (lf 1297089471254331416) (lf 9297942723055982067736) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 17114325175) (lf 1135001672419475500) (lf 17114325175) (lf 17114325175)) (node (lf 16577781959) (lf 16844783624) (lf 16577781959) (lf 16577781959)) (node (lf 3473789) (lf 1062930883168108564) (lf 3473789) (lf 3473789)))) (node (node (node (lf 2617319431) (lf 1144001175226966046) (lf 8781713125362212110384) (lf 2617319431)) (node (lf 130304007577765) (lf 6641611578635998052380) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 8265006135112823734324) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980549845) (lf 1130500274633703462) (lf 16980549845) (lf 16980549845))) (node (node (lf 46732801155093) (lf 1008911880586788928) (lf 46732801155093) (lf 46732801155093)) (node (lf 29140480991253) (lf 9298167905236374257692) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549291054145634376) (lf 109964048269376) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3293443) (lf 1130531063107223622) (lf 3293443) (lf 3293443))) (node (node (lf 204821) (lf 1144052854756982908) (lf 204821) (lf 204821)) (node (lf 1564827) (lf 9371900839435329765406) (lf 1564827) (lf 1564827)) (node (lf 106994141370981130044981282) (lf 1135030259721961548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293511) (lf 1044931877552914440) (lf 3293511) (lf 3293511))) (node (node (lf 1026919682631049378) (lf 819738702581776408) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 680003) (lf 9298167914032467279916) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 738675560435449868) (lf 16040943787) (lf 16040943787)) (node (lf 774702703288090648) (lf 8560036937906308562980) (lf 774702703288090648) (lf 774702703288090648)))) (node (node (node (lf 9597722763) (lf 963864889196724268) (lf 8560181070686570725444) (lf 9597722763)) (node (lf 61026049777679) (lf 8264952078723155656732) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513271052884082760) (lf 139650057355316) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16577781975) (lf 138000520904752) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670533) (lf 116553870311491) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 6715398556030482104350) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 8265096213702441074752) (lf 1827019) (lf 1827019)) (node (lf 3244303) (lf 1130537662458789992) (lf 3244303) (lf 3244303))) (node (node (lf 1302683) (lf 6346391613663047041048) (lf 1302683) (lf 1302683)) (node (lf 8389107765) (lf 9297942734051098345516) (lf 8389107765) (lf 8389107765)) (node (lf 7315726437) (lf 16912449648) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 1098986069003108360) (lf 3318163) (lf 3318163))) (node (node (lf 7046750245) (lf 954846689524023320) (lf 7046750245) (lf 7046750245)) (node (lf 8412670170696942895236) (lf 864786791067549742) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 138554371768492) (lf 1130511268139532302) (lf 138554371768492) (lf 138554371768492)) (node (lf 1143997876692082712) (lf 1071946878650089508) (lf 1143997876692082712) (lf 1143997876692082712))))) (node (node (node (node (lf 1204359) (lf 783715955963707422) (lf 891803990382542886) (lf 1204359)) (node (lf 7181033515) (lf 9371954879332323426328) (lf 7181033515) (lf 7181033515)) (node (lf 7047028807) (lf 117659421818926) (lf 7047028807) (lf 7047028807)) (node (lf 62129722695761) (lf 1130511268676403222) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 25840603750407) (lf 864790088998453300) (lf 9076861061328427384936) (lf 25840603750407)) (node (lf 3288719405) (lf 9371810766343270563868) (lf 3288719405) (lf 3288719405)) (node (lf 1098999269653364932) (lf 7896107283534492270646) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 14020088513050675347516) (lf 108862053597240) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 100615985504407) (lf 1335408) (lf 100615985504407) (lf 100615985504407)) (node (lf 1107989974220062870) (lf 8264961087021922041886) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305045) (lf 138551887888456) (lf 15101305045) (lf 15101305045)) (node (lf 3457327) (lf 891794094777597960) (lf 3457327) (lf 3457327))) (node (node (lf 8191210140077751713934) (lf 8264916047727113371672) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 9298023798844391161900) (lf 4228309039) (lf 4228309039)) (node (lf 7986864231) (lf 85221680726024) (lf 7986864231) (lf 7986864231)) (node (lf 3309941) (lf 8707908114877520871436) (lf 3309941) (lf 3309941)))) (node (node (node (lf 4630683653) (lf 963859941058854942) (lf 1071953475719856176) (lf 4630683653)) (node (lf 90673421238059478307651620) (lf 9297870667660967264284) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044949476249747652) (lf 1135002771931398190) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2007157) (lf 1044925283906158628) (lf 2007157) (lf 2007157))) (node (node (lf 114361021612172) (lf 1144014371850010678) (lf 114361021612172) (lf 114361021612172)) (node (lf 3691421747) (lf 10469900316) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 139650191573046) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114833121) (lf 936856485035114564) (lf 17114833121) (lf 17114833121))) (node (node (lf 7896026205551489900678) (lf 117655261069379) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1007677) (lf 1134993975838081054) (lf 1007677) (lf 1007677)) (node (lf 17114587351) (lf 917580) (lf 17114587351) (lf 17114587351)) (node (lf 3522881) (lf 91263223513096) (lf 3522881) (lf 3522881))) (node (node (lf 417827) (lf 98966247473176) (lf 417827) (lf 417827)) (node (lf 9371810785588483047582) (lf 123156845821996) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7584161865) (lf 138001997414408) (lf 7584161865) (lf 7584161865)) (node (lf 3383707) (lf 792716001547780118) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4765048839) (lf 810742501865848876) (lf 936856480001851448) (lf 4765048839)) (node (lf 130303739076749) (lf 783712102170083356) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 900818889037381684) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443416757) (lf 1130511269750145062) (lf 16443416757) (lf 16443416757))) (node (node (lf 86321931657363) (lf 109964249628744) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593337380) (lf 9372080982320913285148) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778333) (lf 954868679756578880) (lf 778333) (lf 778333)) (node (lf 3482023) (lf 1130534361642156102) (lf 3482023) (lf 3482023))) (node (node (lf 204809) (lf 6420169582758764707864) (lf 204809) (lf 204809)) (node (lf 2056371) (lf 1008893185466564638) (lf 2056371) (lf 2056371)) (node (lf 1876163) (lf 117661971955796) (lf 1876163) (lf 1876163)) (node (lf 3490125) (lf 107756703383560) (lf 3490125) (lf 3490125))) (node (node (lf 1368103) (lf 105563317338136) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 9372080991117006307372) (lf 1728707) (lf 1728707)) (node (lf 68727060930637) (lf 137998104985612) (lf 68727060930637) (lf 68727060930637)) (node (lf 878307490654584856) (lf 7231916400593078714404) (lf 878307490654584856) (lf 878307490654584856)))) (node (node (node (lf 13624270987) (lf 94565516730412) (lf 8560226106682844512324) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 7084369465202851627036) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430150867) (lf 9371900851529957670964) (lf 14430150867) (lf 14430150867)) (node (lf 140204310192311) (lf 1130512369932877872) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7822122132367603810436) (lf 10939662412) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424767508531) (lf 7822203200455068467230) (lf 65424767508531) (lf 65424767508531)) (node (lf 2056403) (lf 8265105220901695832128) (lf 2056403) (lf 2056403)) (node (lf 3490077) (lf 1130534364192292972) (lf 3490077) (lf 3490077))) (node (node (lf 1946329101) (lf 7379409281792660979736) (lf 1946329101) (lf 1946329101)) (node (lf 12953559221) (lf 8264952087519248678956) (lf 12953559221) (lf 12953559221)) (node (lf 7852564549) (lf 9298122900026426048596) (lf 7852564549) (lf 7852564549)) (node (lf 3228003) (lf 1071965570347876360) (lf 3228003) (lf 3228003))) (node (node (lf 3825524745) (lf 116558433779736) (lf 3825524745) (lf 3825524745)) (node (lf 12027736542807803314182) (lf 8265006131814288850990) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129856897071) (lf 1071941932995690510) (lf 62129856897071) (lf 62129856897071)) (node (lf 783715955829489692) (lf 8707755005684329529380) (lf 783715955829489692) (lf 783715955829489692))))) (node (node (node (node (lf 1335435) (lf 810734798842003486) (lf 1071947978161717286) (lf 1335435)) (node (lf 15772000427) (lf 6346391615862070296604) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 139649654702126) (lf 57729796874309) (lf 57729796874309)) (node (lf 13577312605488510992464) (lf 1098963531296833558) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11745222795) (lf 98966986162228) (lf 11745222795) (lf 11745222795)) (node (lf 7583703087) (lf 900805694897848348) (lf 7583703087) (lf 7583703087)) (node (lf 1098999269653250196) (lf 9371846809433940754486) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980549869) (lf 138004279394360) (lf 16980549869) (lf 16980549869))) (node (node (lf 118209782161559) (lf 16912449603) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813337) (lf 7379562407478526738462) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832803997) (lf 954873079682203720) (lf 14832803997) (lf 14832803997)) (node (lf 3424567) (lf 82467130359816) (lf 3424567) (lf 3424567))) (node (node (lf 4362330137) (lf 6715398552731947221016) (lf 4362330137) (lf 4362330137)) (node (lf 8523341871) (lf 8265042159511796252716) (lf 8523341871) (lf 8523341871)) (node (lf 6912794663) (lf 137998775795720) (lf 6912794663) (lf 6912794663)) (node (lf 3309943) (lf 7674584203072756809742) (lf 3309943) (lf 3309943)))) (node (node (node (lf 13221601413) (lf 1008913529518686238) (lf 7674728336952530599984) (lf 13221601413)) (node (lf 90673421238059478307602444) (lf 7084324429206577840156) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 127557309112518) (lf 7379517383576880857140) (lf 127557309112518) (lf 127557309112518)) (node (lf 13724936101522781798484) (lf 1130533259848810532) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013707411) (lf 105558217089088) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 8265096193911231774748) (lf 12148170899) (lf 12148170899)) (node (lf 5839167561) (lf 9298113876334496874550) (lf 5839167561) (lf 5839167561)) (node (lf 2072769) (lf 1062957274601717828) (lf 2072769) (lf 2072769))) (node (node (lf 1677910025) (lf 123156241973344) (lf 1677910025) (lf 1677910025)) (node (lf 94905178124558540946620442) (lf 123155906297886) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 794719) (lf 1008922871206674508) (lf 794719) (lf 794719)) (node (lf 3227973) (lf 1044926379994693640) (lf 3227973) (lf 3227973))) (node (node (lf 1466531) (lf 810731503327019032) (lf 1466531) (lf 1466531)) (node (lf 4362543153) (lf 7896161321232462676012) (lf 4362543153) (lf 4362543153)) (node (lf 128108541542600) (lf 129752774836232) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506559) (lf 1044917583901818902) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11208417415) (lf 900827139401121836) (lf 1062958370958917688) (lf 11208417415)) (node (lf 8707709976289488486540) (lf 8264925057125391384604) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827885064449117683724) (lf 1008905279020564532) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2023543) (lf 1044926383417786406) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 1008916280780783688) (lf 117108525670547) (lf 117108525670547)) (node (lf 99517816152213) (lf 774706002426953758) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007691) (lf 1144019866924712000) (lf 1007691) (lf 1007691)) (node (lf 3211529) (lf 1062963871671484496) (lf 3211529) (lf 3211529))) (node (node (lf 10268885140) (lf 702645109854011416) (lf 10268885140) (lf 10268885140)) (node (lf 9224227824150015983770) (lf 1144001175227334686) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892547) (lf 139652204838996) (lf 1892547) (lf 1892547)) (node (lf 3227993) (lf 129749620293640) (lf 3227993) (lf 3227993))) (node (node (lf 819750800901554310) (lf 864774698855563288) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926090784102505085681668) (lf 8264952088618760306734) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 68726792233005) (lf 1130517865075179532) (lf 68726792233005) (lf 68726792233005)) (node (lf 13087473688) (lf 8707655926492527198244) (lf 13087473688) (lf 13087473688)))) (node (node (node (lf 9887797112474035109892) (lf 1144008874291871788) (lf 8781695121958818873412) (lf 9887797112474035109892)) (node (lf 97318524477583) (lf 7822239228152575868956) (lf 97318524477583) (lf 97318524477583)) (node (lf 8929188018558074372242) (lf 9371954894725486215220) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023657) (lf 1130531061630828592) (lf 2023657) (lf 2023657))) (node (node (lf 7822230220957885309060) (lf 139648916504652) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424633258023) (lf 9297942726354516951070) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956932425629850) (lf 9298167925027583557696) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490079) (lf 1130538762238869612) (lf 3490079) (lf 3490079))) (node (node (lf 846763051944411276) (lf 7895918115857467949080) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058221) (lf 100067101294636) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 1135023662652325972) (lf 16443580645) (lf 16443580645)) (node (lf 3309929) (lf 1062977062656868360) (lf 3309929) (lf 3309929))) (node (node (lf 3288637449) (lf 138548666662936) (lf 3288637449) (lf 3288637449)) (node (lf 127008023044231) (lf 109962840309806) (lf 127008023044231) (lf 127008023044231)) (node (lf 140203773452463) (lf 137998641856532) (lf 140203773452463) (lf 140203773452463)) (node (lf 107212853313564) (lf 9076734923155465437220) (lf 107212853313564) (lf 107212853313564)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008913529384468508) (lf 792724797640802342) (lf 77978150488493595035746308)) (node (lf 3825606665) (lf 9371900836136794882072) (lf 3825606665) (lf 3825606665)) (node (lf 1035945575395639430) (lf 11677564974) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139654017630382) (lf 1062934734143586324) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10537246853) (lf 11678277678) (lf 8781695123058330501190) (lf 10537246853)) (node (lf 7010555477762724118670) (lf 7379562406379015110684) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 64327135043605) (lf 7822284278442500816950) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007723) (lf 1071953478740197424) (lf 1007723) (lf 1007723))) (node (node (lf 47830836371475) (lf 14228676692) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968418967) (lf 810734801861902366) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321693) (lf 1008916274136842312) (lf 6510321693) (lf 6510321693)) (node (lf 3244331) (lf 1062926485121237000) (lf 3244331) (lf 3244331))) (node (node (lf 1302559) (lf 6420241640352802766872) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 9371765739143089799212) (lf 16980091037) (lf 16980091037)) (node (lf 15906676901) (lf 1144031961552912470) (lf 15906676901) (lf 15906676901)) (node (lf 3285391) (lf 666609714423037964) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 878307491057238046) (lf 8781713119864653971494) (lf 1089541)) (node (lf 1417261) (lf 7379409283991684235292) (lf 1417261) (lf 1417261)) (node (lf 7047094345) (lf 9371900848231422787630) (lf 7047094345) (lf 7047094345)) (node (lf 1990771) (lf 1130500274499485732) (lf 1990771) (lf 1990771))) (node (node (lf 11879440525) (lf 864791194952532022) (lf 11879440525) (lf 11879440525)) (node (lf 7583834161) (lf 1008892084881031196) (lf 7583834161) (lf 7583834161)) (node (lf 135804116164807) (lf 1135007169977614390) (lf 135804116164807) (lf 135804116164807)) (node (lf 14093884496544902398014) (lf 134150821412920) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 118208171532423) (lf 963886881576763476) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953542169) (lf 864777997390446622) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510338079) (lf 9371954905720602493000) (lf 6510338079) (lf 6510338079)) (node (lf 3473723) (lf 882795691481792520) (lf 3473723) (lf 3473723))) (node (node (lf 6510092317) (lf 7895990173451506008088) (lf 6510092317) (lf 6510092317)) (node (lf 17114341567) (lf 954857684640301100) (lf 17114341567) (lf 17114341567)) (node (lf 16577847527) (lf 96767425511432) (lf 16577847527) (lf 16577847527)) (node (lf 3391869) (lf 747678905762365460) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1105927) (lf 1134993975838007326) (lf 8707755012281399296048) (lf 1105927)) (node (lf 130303739125901) (lf 774704905331245084) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162635) (lf 105565196386356) (lf 59928820162635) (lf 59928820162635)) (node (lf 16443662549) (lf 1107975678689460260) (lf 16443662549) (lf 16443662549))) (node (node (lf 1220629) (lf 954870336271843392) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 9298122869240100470812) (lf 1482805) (lf 1482805)) (node (lf 6510256153) (lf 1135007169977909302) (lf 6510256153) (lf 6510256153)) (node (lf 3195139) (lf 1130538759554515012) (lf 3195139) (lf 3195139))) (node (node (lf 3825410071) (lf 138549404860528) (lf 3825410071) (lf 3825410071)) (node (lf 2056381) (lf 8265096195010743402526) (lf 2056381) (lf 2056381)) (node (lf 123709958095056) (lf 1135024762163740748) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211591) (lf 882802288551657480) (lf 3211591) (lf 3211591))) (node (node (lf 99517413499013) (lf 7822239225953552613400) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 9298122878036193493036) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 138005084798984) (lf 15906726091) (lf 15906726091)) (node (lf 734173610880778264) (lf 747687701855387684) (lf 734173610880778264) (lf 734173610880778264)))) (node (node (node (lf 9740205143286557491204) (lf 11543273516) (lf 1108015258624950328) (lf 9740205143286557491204)) (node (lf 61026184060967) (lf 810733699934355484) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843418185) (lf 123157382692916) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577880247) (lf 1071947981182058534) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108257235077) (lf 622659) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098981675319574692) (lf 774706004842872862) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056413) (lf 138551351017536) (lf 2056413) (lf 2056413)) (node (lf 3244301) (lf 1062977065811017832) (lf 3244301) (lf 3244301))) (node (node (lf 237595) (lf 702645112269930520) (lf 237595) (lf 237595)) (node (lf 8389140541) (lf 7895990184446622285868) (lf 8389140541) (lf 8389140541)) (node (lf 1990819) (lf 15033303136) (lf 1990819) (lf 1990819)) (node (lf 3391835) (lf 1044942872669356040) (lf 3391835) (lf 3391835))) (node (node (lf 3288653861) (lf 900803495874592792) (lf 3288653861) (lf 3288653861)) (node (lf 1026937276696404162) (lf 8264961095818015064110) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1135037413930598572) (lf 738675560569667598) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 83570400452632) (lf 936838887815708708) (lf 83570400452632) (lf 83570400452632))))) (node (node (node (node (lf 1335429) (lf 1134996726765027356) (lf 8781442903887011250214) (lf 1335429)) (node (lf 10920940896786848202788) (lf 9371909843336049639448) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 40136939708425) (lf 1135002771931103278) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856913489) (lf 792718756635082774) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 774704907278172292) (lf 1144009973803499566) (lf 8781713142954398154832) (lf 774704907278172292)) (node (lf 8781505959783715618958) (lf 8265006121918684200988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134705007206597) (lf 9371810780636921724982) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056427) (lf 1107982275759226928) (lf 2056427) (lf 2056427))) (node (node (lf 100615582834835) (lf 15033720928) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107989974220161190) (lf 819741998700740638) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389369933) (lf 117661166649416) (lf 8389369933) (lf 8389369933)) (node (lf 3457325) (lf 747678904554258440) (lf 3457325) (lf 3457325))) (node (node (lf 999886538786652302) (lf 774702703892070424) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592303) (lf 7896071249239915102252) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 1144052852273938544) (lf 1892455) (lf 1892455)) (node (lf 3457393) (lf 882782497342423052) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630585349) (lf 13087522846) (lf 891809487940681776) (lf 4630585349)) (node (lf 59926672416781) (lf 7895918118056491204636) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147973) (lf 1008901981559586862) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577880275) (lf 1130511269615927332) (lf 16577880275) (lf 16577880275))) (node (node (lf 11812323468) (lf 1008906383028650038) (lf 11812323468) (lf 11812323468)) (node (lf 12953460909) (lf 116558702215196) (lf 12953460909) (lf 12953460909)) (node (lf 135804116066455) (lf 123157516910646) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114718399) (lf 891820483057057819) (lf 17114718399) (lf 17114718399))) (node (node (lf 7895918115861830975622) (lf 1144030862041055299) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499763) (lf 963857187447865374) (lf 499763) (lf 499763)) (node (lf 15101321431) (lf 14227767372) (lf 15101321431) (lf 15101321431)) (node (lf 3375425) (lf 1071946878649925640) (lf 3375425) (lf 3375425))) (node (node (lf 1297089473536049176) (lf 9371729699350954491928) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 12819226783) (lf 1144008871808434220) (lf 12819226783) (lf 12819226783)) (node (lf 16577781927) (lf 107762541953032) (lf 16577781927) (lf 16577781927)) (node (lf 3506557) (lf 1071938082557067284) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4764803079) (lf 1144021518340046878) (lf 9076861030542101807152) (lf 4764803079)) (node (lf 130304812916909) (lf 6715398554930970476572) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551710733) (lf 109963242962996) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980549813) (lf 91269867438118) (lf 16980549813) (lf 16980549813))) (node (node (lf 46732801187861) (lf 1008913531800387648) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412517) (lf 9371954881531346681884) (lf 64324987412517) (lf 64324987412517)) (node (lf 1549285556453179416) (lf 8265042170506912530496) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3318163) (lf 1062958374113345606) (lf 3318163) (lf 3318163))) (node (node (lf 1677893641) (lf 1144052856904466556) (lf 1677893641) (lf 1677893641)) (node (lf 2056383) (lf 8265105202209998159902) (lf 2056383) (lf 2056383)) (node (lf 1892581) (lf 1144037459110920268) (lf 1892581) (lf 1892581)) (node (lf 3342663) (lf 1062946276330831880) (lf 3342663) (lf 3342663))) (node (node (lf 1026915284114751620) (lf 9371765728147973521432) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1614019) (lf 9371954890327439704108) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 747682759690207244) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 819744752580083736) (lf 8707610890496253411364) (lf 819744752580083736) (lf 819744752580083736)))) (node (node (node (lf 11476770955) (lf 963864884029186092) (lf 8707755023276515573828) (lf 11476770955)) (node (lf 91276186993368266130636814) (lf 810733702350274588) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15101206729) (lf 7896161325630509187124) (lf 15101206729) (lf 15101206729)) (node (lf 16577781943) (lf 882802294390292528) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136348821) (lf 116561319460940) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098981675319459988) (lf 7084333437505344225310) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056415) (lf 954868681635692608) (lf 2056415) (lf 2056415)) (node (lf 3195157) (lf 1130538761970434152) (lf 3195157) (lf 3195157))) (node (node (lf 1269907) (lf 6420178589958019465240) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 7379508371979579588652) (lf 4094009373) (lf 4094009373)) (node (lf 7852597349) (lf 17046683760) (lf 7852597349) (lf 7852597349)) (node (lf 3514795) (lf 936857579513495560) (lf 3514795) (lf 3514795))) (node (node (lf 3825606695) (lf 83570400526360) (lf 3825606695) (lf 3825606695)) (node (lf 1026937276495052932) (lf 105564793733166) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1957999) (lf 1044920335231418382) (lf 1957999) (lf 1957999)) (node (lf 734173611149213724) (lf 1098968476816965668) (lf 734173611149213724) (lf 734173611149213724))))) (node (node (node (node (lf 1335431) (lf 783713201077731358) (lf 936839987327336486) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 1134990677303492632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4899528713) (lf 123156980039726) (lf 4899528713) (lf 4899528713)) (node (lf 62129722695729) (lf 891797948437413910) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1215988393071165446) (lf 98961147322420) (lf 9076870070726705397868) (lf 1215988393071165446)) (node (lf 35737416622125) (lf 900805692481929244) (lf 35737416622125) (lf 35737416622125)) (node (lf 990909030104334484) (lf 8265042165009354391606) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14020088513050675216444) (lf 138001997414456) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118208171548823) (lf 917571) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 819742001116659742) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980386013) (lf 139651399532616) (lf 16980386013) (lf 16980386013)) (node (lf 3391797) (lf 1044916484389896200) (lf 3391797) (lf 3391797))) (node (node (lf 2080612377) (lf 774702706307989528) (lf 2080612377) (lf 2080612377)) (node (lf 4228309023) (lf 900814488574951468) (lf 4228309023) (lf 4228309023)) (node (lf 7449927751) (lf 85222083428360) (lf 7449927751) (lf 7449927751)) (node (lf 3342709) (lf 9003074034455920082956) (lf 3342709) (lf 3342709)))) (node (node (node (lf 4630814725) (lf 963857187447791646) (lf 1098975073886732336) (lf 4630814725)) (node (lf 90673421184014633310388236) (lf 9371657643955939688476) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114362699792580) (lf 1144009971320356910) (lf 114362699792580) (lf 114362699792580)) (node (lf 68727329415253) (lf 1130531060825522212) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13960085646) (lf 900825483422752832) (lf 13960085646) (lf 13960085646)) (node (lf 3691405331) (lf 138548935098396) (lf 3691405331) (lf 3691405331)) (node (lf 1108003719927611542) (lf 7896161326730020814902) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089185) (lf 1130517868833275972) (lf 2089185) (lf 2089185))) (node (node (lf 7896026205551422750854) (lf 117660831318102) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516147) (lf 1144001175227039774) (lf 516147) (lf 516147)) (node (lf 14967038111) (lf 16912449612) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 882796790993436680) (lf 3547567) (lf 3547567))) (node (node (lf 1351843) (lf 7822230218754297856024) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 11543642156) (lf 1581121) (lf 1581121)) (node (lf 13282160193960349040712) (lf 138002668584968) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408255) (lf 8707655918795945803798) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10134610055) (lf 819749701120606252) (lf 1044942872669356088) (lf 10134610055)) (node (lf 6936768500368374268044) (lf 95667980976156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 9371846808334429126708) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664461493) (lf 891803996086911014) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99516071190675) (lf 13422362691) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 6420241643651337650206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 761931) (lf 963875879145537600) (lf 761931) (lf 761931)) (node (lf 3514795) (lf 1098987171132375110) (lf 3514795) (lf 3514795))) (node (node (lf 466969) (lf 6715317487938654404632) (lf 466969) (lf 466969)) (node (lf 1400987) (lf 9298167906335885885470) (lf 1400987) (lf 1400987)) (node (lf 1876131) (lf 123159530176596) (lf 1876131) (lf 1876131)) (node (lf 3244369) (lf 108856349229064) (lf 3244369) (lf 3244369))) (node (node (lf 3691372583) (lf 7822284261949826400280) (lf 3691372583) (lf 3691372583)) (node (lf 1613893) (lf 7084360467899201519662) (lf 1613893) (lf 1613893)) (node (lf 68727060930605) (lf 882790748511567884) (lf 68727060930605) (lf 68727060930605)) (node (lf 83567984533528) (lf 7305703376888051138596) (lf 83567984533528) (lf 83567984533528)))) (node (node (node (lf 7453250302387237781643) (lf 107213927350316) (lf 8707800059272789360708) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 7379517370382741323804) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916691) (lf 8265105214304626065460) (lf 14295916691) (lf 14295916691)) (node (lf 9372058511608756486326) (lf 936845489918836784) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7822230220957885309074) (lf 13087146060) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772698647) (lf 7895990176750040891422) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728667) (lf 963875880890449984) (lf 1728667) (lf 1728667)) (node (lf 3522845) (lf 1099008061853302892) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663780156267462668) (lf 711652309108768792) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559213) (lf 810742498443296812) (lf 12953559213) (lf 12953559213)) (node (lf 7852564517) (lf 9371909876321398472788) (lf 7852564517) (lf 7852564517)) (node (lf 3309923) (lf 1098987168514752520) (lf 3309923) (lf 3309923))) (node (node (lf 7046897703) (lf 117657945423896) (lf 7046897703) (lf 7046897703)) (node (lf 98531217821732469624815622) (lf 864786793483468846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826572574767) (lf 1130534357884059662) (lf 69826572574767) (lf 69826572574767)) (node (lf 878297595318222876) (lf 8560226089090658467876) (lf 878297595318222876) (lf 878297595318222876))))) (node (node (node (node (lf 1597579) (lf 819744752982736926) (lf 1098969576328593446) (lf 1597579)) (node (lf 11745452171) (lf 6420178592157042720796) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 7896161322331974303790) (lf 44535120437257) (lf 44535120437257)) (node (lf 13577312605488510992432) (lf 1107970730551590934) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10671480967) (lf 98963563241524) (lf 10671480967) (lf 10671480967)) (node (lf 62126769446959) (lf 9298059818845317169180) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 12214435894) (lf 1761367) (lf 1761367)) (node (lf 16980484317) (lf 129752774836280) (lf 16980484317) (lf 16980484317))) (node (node (lf 100615985488019) (lf 16913031292) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543159) (lf 864777994974527518) (lf 4362543159) (lf 4362543159)) (node (lf 16980353181) (lf 9371900862525073948744) (lf 16980353181) (lf 16980353181)) (node (lf 3277113) (lf 1071939182068416520) (lf 3277113) (lf 3277113))) (node (node (lf 6509813785) (lf 7084333434206809341976) (lf 6509813785) (lf 6509813785)) (node (lf 8523341855) (lf 900814490990870572) (lf 8523341855) (lf 8523341855)) (node (lf 16040927463) (lf 90170355646472) (lf 16040927463) (lf 16040927463)) (node (lf 3449251) (lf 792711603501269006) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 89620801781790) (lf 8560172052492199690288) (lf 11074183301)) (node (lf 97318390292645) (lf 7379472334386467536924) (lf 97318390292645) (lf 97318390292645)) (node (lf 127557309112516) (lf 100067638165556) (lf 127557309112516) (lf 127557309112516)) (node (lf 13724936101522781667380) (lf 1071946881670430756) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 14161191059) (lf 12886237248) (lf 14161191059) (lf 14161191059)) (node (lf 16308936883) (lf 954848890426392604) (lf 16308936883) (lf 16308936883)) (node (lf 5839167513) (lf 8265105215404137693238) (lf 5839167513) (lf 5839167513)) (node (lf 16980385985) (lf 1130533261996294212) (lf 16980385985) (lf 16980385985))) (node (node (lf 3825410071) (lf 123158389456992) (lf 3825410071) (lf 3825410071)) (node (lf 1564861) (lf 10604118046) (lf 1564861) (lf 1564861)) (node (lf 794717) (lf 116555749425228) (lf 794717) (lf 794717)) (node (lf 3260741) (lf 1062940778772611080) (lf 3260741) (lf 3260741))) (node (node (lf 1351717) (lf 9371756720948718764056) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 8265096202707324796972) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925227) (lf 138004547862536) (lf 1925227) (lf 1925227)) (node (lf 3539327) (lf 1071939182068695062) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13355901063) (lf 94563100622883) (lf 1098987168514752568) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 783712104586002460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 98963563315252) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826975031351) (lf 1130531060959739942) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86321931657349) (lf 109964249923656) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322573461) (lf 94568603549726) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608356753915930) (lf 116561118134336) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3227913) (lf 1130533262801600592) (lf 3227913) (lf 3227913))) (node (node (lf 10268885140) (lf 85772107743256) (lf 10268885140) (lf 10268885140)) (node (lf 1548349) (lf 9372080983420424912926) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 123159664394326) (lf 1892515) (lf 1892515)) (node (lf 3277145) (lf 130849266139144) (lf 3277145) (lf 3277145))) (node (node (lf 1035927981531652258) (lf 9371810764144247308312) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681079912863791333380) (lf 7084369475098456277038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 110016382146554406048989228) (lf 1044920335097200652) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 963859940656201752) (lf 8781442902787499622436) (lf 963859940656201752) (lf 963859940656201752)))) (node (node (node (lf 9887797121270128132100) (lf 1144008871808360492) (lf 9076861041537218084932) (lf 9887797121270128132100)) (node (lf 131403519221927) (lf 7896026204447548293148) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 1135006070466281524) (lf 1744981) (lf 1744981)) (node (lf 2007273) (lf 1062946276330831899) (lf 2007273) (lf 2007273))) (node (node (lf 1237015) (lf 139646433067075) (lf 1237015) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 9371729702649489375262) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810525) (lf 1135012667536048192) (lf 1810525) (lf 1810525)) (node (lf 3211553) (lf 1099009161364930670) (lf 3211553) (lf 3211553))) (node (node (lf 990878240020267148) (lf 8264852997332330070040) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058205) (lf 7822239236948668891180) (lf 12685058205) (lf 12685058205)) (node (lf 15638241477) (lf 1144030862041284692) (lf 15638241477) (lf 15638241477)) (node (lf 3359083) (lf 1071984262045827080) (lf 3359083) (lf 3359083))) (node (node (lf 7046832165) (lf 139648178307096) (lf 7046832165) (lf 7046832165)) (node (lf 1035945575462789314) (lf 7822320302841473335342) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139654017663206) (lf 882786895388696596) (lf 139654017663206) (lf 139654017663206)) (node (lf 10940022812) (lf 8707908128071660404772) (lf 10940022812) (lf 10940022812)))))) (node (node (node (node (node (lf 1106053) (lf 89620667564060) (lf 7231916401692590342182) (lf 1106053)) (node (lf 7046897713) (lf 8265105198911463276568) (lf 7046897713) (lf 7046897713)) (node (lf 1646665) (lf 963865983540887598) (lf 1646665) (lf 1646665)) (node (lf 62129856946281) (lf 1130533258775068692) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11610988677) (lf 1008901984982138926) (lf 8781713137456840015942) (lf 11610988677)) (node (lf 8781505959783715651750) (lf 864776895462899740) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726246480931749908) (lf 8265006136212335362102) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2072827) (lf 1130534360165761072) (lf 2072827) (lf 2072827))) (node (node (lf 47832447049751) (lf 14362632278) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 9297969747952281223198) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820749) (lf 109958679593032) (lf 6241820749) (lf 6241820749)) (node (lf 3375405) (lf 891790796242665480) (lf 3375405) (lf 3375405))) (node (node (lf 2080563215) (lf 6641602569237720039448) (lf 2080563215) (lf 2080563215)) (node (lf 9298023808193998979228) (lf 864785691555921964) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443547845) (lf 9372081014206750490710) (lf 16443547845) (lf 16443547845)) (node (lf 3309935) (lf 738667308461096972) (lf 3309935) (lf 3309935)))) (node (node (node (lf 872488965) (lf 86866519416862) (lf 9076861025044543668262) (lf 872488965)) (node (lf 24741897609229) (lf 711654508132024348) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416009) (lf 8265105211006091182126) (lf 5436416009) (lf 5436416009)) (node (lf 7986913395) (lf 90170355810340) (lf 7986913395) (lf 7986913395))) (node (node (lf 14026924173) (lf 100066497495094) (lf 14026924173) (lf 14026924173)) (node (lf 106114751783085) (lf 85769423781916) (lf 106114751783085) (lf 106114751783085)) (node (lf 118211661586583) (lf 1144014369366573110) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884496544365527102) (lf 138005084799032) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 118209782210711) (lf 116555749425219) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639449) (lf 109961766567966) (lf 3825639449) (lf 3825639449)) (node (lf 8523604055) (lf 1135017065582559304) (lf 8523604055) (lf 8523604055)) (node (lf 3506491) (lf 936838887815544840) (lf 3506491) (lf 3506491))) (node (node (lf 6510092313) (lf 8264925054926368129048) (lf 6510092313) (lf 6510092313)) (node (lf 12819292335) (lf 963864884029259820) (lf 12819292335) (lf 12819292335)) (node (lf 16040911047) (lf 138000520839176) (lf 16040911047) (lf 16040911047)) (node (lf 3416479) (lf 792714902036152340) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1006706695) (lf 1135014319085289502) (lf 8707800048277673082928) (lf 1006706695)) (node (lf 103915728511141) (lf 9297933718055750565916) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921869) (lf 7822284277342989189172) (lf 44535388921869) (lf 44535388921869)) (node (lf 16443662517) (lf 792724804284579878) (lf 16443662517) (lf 16443662517))) (node (node (lf 46731190509587) (lf 963875879145463872) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638579237) (lf 9371909845535072895004) (lf 31339638579237) (lf 31339638579237)) (node (lf 5704851481) (lf 1144014369366868022) (lf 5704851481) (lf 5704851481)) (node (lf 3219847) (lf 1130517868967493702) (lf 3219847) (lf 3219847))) (node (node (lf 1677893641) (lf 138551552344176) (lf 1677893641) (lf 1677893641)) (node (lf 1564851) (lf 954849989938020382) (lf 1564851) (lf 1564851)) (node (lf 942181) (lf 1144031961552699468) (lf 942181) (lf 942181)) (node (lf 3227975) (lf 891809487940616200) (lf 3227975) (lf 3227975))) (node (node (lf 125906229502117) (lf 7896026202248525037592) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 9371909854331165917228) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 135250333057032) (lf 15906726059) (lf 15906726059)) (node (lf 878288798956634136) (lf 7231871364596804927524) (lf 878288798956634136) (lf 878288798956634136)))) (node (node (node (lf 1138699) (lf 13087637548) (lf 1108016358136594488) (lf 1138699)) (node (lf 61026184060943) (lf 98966515908636) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192781) (lf 12080513076) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114783959) (lf 1130534359494672422) (lf 17114783959) (lf 17114783959))) (node (node (lf 117110136316053) (lf 1597516) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098981675319574676) (lf 9297933719155262193694) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810587) (lf 139650862661696) (lf 1810587) (lf 1810587)) (node (lf 3162383) (lf 1130533264412213352) (lf 3162383) (lf 3162383))) (node (node (lf 253979) (lf 9297861658262689251352) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 8264925065921484406828) (lf 4094074925) (lf 4094074925)) (node (lf 8929278100447367282850) (lf 138553498501216) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473755) (lf 1062957271447273480) (lf 3473755) (lf 3473755))) (node (node (lf 3825524773) (lf 9371846792941266337816) (lf 3825524773) (lf 3825524773)) (node (lf 954873085387358340) (lf 9297978763947629002798) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 130307833233580) (lf 747682759824424974) (lf 130307833233580) (lf 130307833233580)) (node (lf 1134996726496591896) (lf 1044925280483213348) (lf 1134996726496591896) (lf 1134996726496591896))))) (node (node (node (node (lf 1597573) (lf 774708756708950046) (lf 9002803832771928522790) (lf 1597573)) (node (lf 1400875) (lf 1008889886931681304) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 1144009971320061998) (lf 5436416071) (lf 5436416071)) (node (lf 62129856913457) (lf 85222217941014) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1171471) (lf 819754099167117364) (lf 9076861048134287851600) (lf 1171471)) (node (lf 8781505959233624260750) (lf 864776897878818844) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330671253) (lf 109963377180726) (lf 121510330671253) (lf 121510330671253)) (node (lf 2072701) (lf 107762541953080) (lf 2072701) (lf 2072701))) (node (node (lf 118207768879251) (lf 15033172035) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974220161174) (lf 100066161770526) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241755165) (lf 123158724870216) (lf 6241755165) (lf 6241755165)) (node (lf 3506477) (lf 792714901499052040) (lf 3506477) (lf 3506477))) (node (node (lf 999903581552459926) (lf 94568200896536) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 8265006130714777223212) (lf 4362592287) (lf 4362592287)) (node (lf 7449944167) (lf 85221546491912) (lf 7449944167) (lf 7449944167)) (node (lf 3482023) (lf 1062926485121597452) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 954849988058832926) (lf 1044931877552980016) (lf 2483134469)) (node (lf 59926403915789) (lf 8264852999531353325596) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 9298167915131978907694) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577880243) (lf 891802896575283236) (lf 16577880243) (lf 16577880243))) (node (node (lf 13959807116) (lf 100066497790006) (lf 13959807116) (lf 13959807116)) (node (lf 105564995961004) (lf 117658213859356) (lf 105564995961004) (lf 105564995961004)) (node (lf 1108007568553951430) (lf 12214730806) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9408965512754617893054) (lf 891820488761327684) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7896026205551489900690) (lf 1144030866671910996) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499755) (lf 1008893184392658974) (lf 499755) (lf 499755)) (node (lf 17114603743) (lf 14362001484) (lf 17114603743) (lf 17114603743)) (node (lf 3408193) (lf 1098968476816801800) (lf 3408193) (lf 3408193))) (node (node (lf 303139) (lf 7084360455804573614104) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 116559775957036) (lf 17114325167) (lf 17114325167)) (node (lf 15503777959) (lf 138001863180296) (lf 15503777959) (lf 15503777959)) (node (lf 3539325) (lf 6493992586751244533782) (lf 3539325) (lf 3539325)))) (node (node (node (lf 4764852231) (lf 783720904101576748) (lf 9076870037741356564528) (lf 4764852231)) (node (lf 130304007577741) (lf 7084333436405832597532) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162629) (lf 7822320306140008218676) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443547861) (lf 137999849816102) (lf 16443547861) (lf 16443547861))) (node (node (lf 83418980840616371656237074) (lf 105564055928896) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 64325255864357) (lf 1134992876326748188) (lf 64325255864357) (lf 64325255864357)) (node (lf 1549291054145536024) (lf 900825486107148352) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3350935) (lf 1130533262130511942) (lf 3350935) (lf 3350935))) (node (node (lf 3825410069) (lf 5829873772398985314328) (lf 3825410069) (lf 3825410069)) (node (lf 1466539) (lf 963857189192777758) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 139646433361996) (lf 1925349) (lf 1925349)) (node (lf 3375437) (lf 1071953475719790600) (lf 3375437) (lf 3375437))) (node (node (lf 1026919682161262724) (lf 7379562404179991855128) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630403) (lf 1135001672419770412) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 792718755963994124) (lf 1941613) (lf 1941613)) (node (lf 864780748853870616) (lf 9002758795676143108132) (lf 864780748853870616) (lf 864780748853870616)))) (node (node (node (lf 13624254603) (lf 1008900885470511148) (lf 8781541999571487998020) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 9297969746852769595420) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15034097864) (lf 954862084565925940) (lf 15034097864) (lf 15034097864)) (node (lf 16577650871) (lf 1130511270421233712) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136283269) (lf 117658683621452) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 783713201681711134) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 9298113881832055013440) (lf 1826971) (lf 1826971)) (node (lf 3277079) (lf 1071986461069115419) (lf 3277079) (lf 3277079))) (node (node (lf 1269899) (lf 6641539518842936737816) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 810742496027377708) (lf 8389107757) (lf 8389107757)) (node (lf 7047258181) (lf 139654889193596) (lf 7047258181) (lf 7047258181)) (node (lf 3162467) (lf 1044943972181000200) (lf 3162467) (lf 3162467))) (node (node (lf 3288653833) (lf 1134990677303197720) (lf 3288653833) (lf 3288653833)) (node (lf 1630279) (lf 7822284274044454305838) (lf 1630279) (lf 1630279)) (node (lf 69826572574827) (lf 1130531059349127182) (lf 69826572574827) (lf 69826572574827)) (node (lf 878288799225069596) (lf 7674728330355460833316) (lf 878288799225069596) (lf 878288799225069596))))) (node (node (node (node (lf 1597575) (lf 878297595452440606) (lf 1044926379994841126) (lf 1597575)) (node (lf 11745468587) (lf 1143997876692451352) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 11677859886) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722499121) (lf 1130531059885998102) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1215997189164187654) (lf 12080930868) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 62125695688749) (lf 109961632350236) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098999269653364884) (lf 900819988549009462) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14020088513050138345532) (lf 138002668585016) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 100615582834823) (lf 1597552) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558581) (lf 9297978755151535980574) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 7896161336625625464904) (lf 15101304989) (lf 15101304989)) (node (lf 3424565) (lf 1071938082556772360) (lf 3424565) (lf 3424565))) (node (node (lf 4362330141) (lf 9297933715856727310360) (lf 4362330141) (lf 4362330141)) (node (lf 8523341879) (lf 109962706092076) (lf 8523341879) (lf 8523341879)) (node (lf 7986798663) (lf 137998641561608) (lf 7986798663) (lf 7986798663)) (node (lf 3252619) (lf 9076861010750892507148) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 963877533244899358) (lf 1107982273275691056) (lf 10000375941)) (node (lf 90673421238059478307651596) (lf 6420241642551826022428) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044949476249747652) (lf 9372080992216517935150) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68727329300565) (lf 1062939679260966939) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 13960085644) (lf 900827140743299136) (lf 13960085644) (lf 13960085644)) (node (lf 7717969971) (lf 139648446742556) (lf 7717969971) (lf 7717969971)) (node (lf 1108007568553853078) (lf 8265096208204882935862) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2089153) (lf 1044942876092203076) (lf 2089153) (lf 2089153))) (node (node (lf 1253401) (lf 1135024764781297750) (lf 1253401) (lf 1253401)) (node (lf 516139) (lf 116558836432926) (lf 516139) (lf 516139)) (node (lf 17114587295) (lf 17046683724) (lf 17114587295) (lf 17114587295)) (node (lf 3178821) (lf 891803990382395400) (lf 3178821) (lf 3178821))) (node (node (lf 1368227) (lf 7896017195049270280216) (lf 1368227) (lf 1368227)) (node (lf 4362592313) (lf 138550008840236) (lf 4362592313) (lf 4362592313)) (node (lf 15638257865) (lf 127553751547912) (lf 15638257865) (lf 15638257865)) (node (lf 3441023) (lf 8781442895090918227990) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11208351879) (lf 864785697394393132) (lf 1098986069003108408) (lf 11208351879)) (node (lf 8707709976289488486564) (lf 7822203199355556839452) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 12080218164) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104664330421) (lf 1130512369261789222) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117108257235091) (lf 13423370312) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025196665124454420) (lf 6641602572536254922782) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 761883) (lf 1008911876090331200) (lf 761883) (lf 761883)) (node (lf 3547567) (lf 1107994370387132486) (lf 3547567) (lf 3547567))) (node (node (lf 3825410057) (lf 7084252369413516525592) (lf 3825410057) (lf 3825410057)) (node (lf 2056363) (lf 9371954882630858309662) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 14227996756) (lf 1925351) (lf 1925351)) (node (lf 3424597) (lf 114354578456584) (lf 3424597) (lf 3424597))) (node (node (lf 100617059360903) (lf 7896071238244798824472) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412161093) (lf 7379508373079091216430) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129722466349) (lf 1130511268005314572) (lf 62129722466349) (lf 62129722466349)) (node (lf 10939990040) (lf 7674638258362913259556) (lf 10939990040) (lf 10939990040)))) (node (node (node (lf 1155085) (lf 1135001675037114412) (lf 8781587035567761784900) (lf 1155085)) (node (lf 97318524510375) (lf 819740899189112860) (lf 97318524510375) (lf 97318524510375)) (node (lf 16309215443) (lf 1008905280094470196) (lf 16309215443) (lf 16309215443)) (node (lf 2023669) (lf 1130517867491098672) (lf 2023669) (lf 2023669))) (node (node (lf 7822230218758660702340) (lf 138549404860492) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424767508519) (lf 8264925058224903012382) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056395) (lf 9371909865326282195008) (lf 2056395) (lf 2056395)) (node (lf 3359007) (lf 1130537662727225452) (lf 3359007) (lf 3359007))) (node (node (lf 103914386137229) (lf 86871619387416) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559197) (lf 9297969755648862617644) (lf 12953559197) (lf 12953559197)) (node (lf 6778560549) (lf 9298167936022699835476) (lf 6778560549) (lf 6778560549)) (node (lf 3178857) (lf 1044949469739221000) (lf 3178857) (lf 3178857))) (node (node (lf 7046750217) (lf 123155503644696) (lf 7046750217) (lf 7046750217)) (node (lf 127008023060679) (lf 9371810776238875213870) (lf 127008023060679) (lf 127008023060679)) (node (lf 13503521126143666995246) (lf 1107970730014720014) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 864780749122306076) (lf 8781587017975575740452) (lf 864780749122306076) (lf 864780749122306076))))) (node (node (node (node (lf 1335443) (lf 878301993499017246) (lf 8707800042780114944038) (lf 1335443)) (node (lf 15772016811) (lf 6641539521041959993372) (lf 15772016811) (lf 15772016811)) (node (lf 7047028805) (lf 8265096203806836424750) (lf 7047028805) (lf 7047028805)) (node (lf 13577312605488510795824) (lf 747687708499165220) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11745222791) (lf 1135006073083625524) (lf 11745222791) (lf 11745222791)) (node (lf 4362477613) (lf 9371846795140289593372) (lf 4362477613) (lf 4362477613)) (node (lf 7986667591) (lf 963870381587398710) (lf 7986667591) (lf 7986667591)) (node (lf 9335178535360133824700) (lf 138004547862584) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118208171532435) (lf 17046986878) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558553) (lf 105563719991326) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826911) (lf 963880278936961096) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 747687700647411720) (lf 3359035) (lf 3359035))) (node (node (lf 6510092319) (lf 783709903146827800) (lf 6510092319) (lf 6510092319)) (node (lf 12953575607) (lf 9298059827641410191404) (lf 12953575607) (lf 12953575607)) (node (lf 16577798375) (lf 137999715434504) (lf 16577798375) (lf 16577798375)) (node (lf 3187075) (lf 8781442890692871716878) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 86868935335966) (lf 8707746005082144538672) (lf 13221666949)) (node (lf 97318390292621) (lf 774704902915325980) (lf 97318390292621) (lf 97318390292621)) (node (lf 7181279307) (lf 8264961099116549947444) (lf 7181279307) (lf 7181279307)) (node (lf 13724904574675183108148) (lf 1130534359360454692) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12013723795) (lf 12885450816) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 9371900838335818137628) (lf 12282388627) (lf 12282388627)) (node (lf 6510272537) (lf 9371909859828724056118) (lf 6510272537) (lf 6510272537)) (node (lf 1843393) (lf 1071964473856475204) (lf 1843393) (lf 1843393))) (node (node (lf 204823) (lf 1135030262339436640) (lf 204823) (lf 204823)) (node (lf 1548467) (lf 138549069316126) (lf 1548467) (lf 1548467)) (node (lf 794705) (lf 1135023662652096588) (lf 794705) (lf 794705)) (node (lf 3293509) (lf 1071947978161569800) (lf 3293509) (lf 3293509))) (node (node (lf 3557138469) (lf 7084369463003828371480) (lf 3557138469) (lf 3557138469)) (node (lf 12953575601) (lf 954857686519414828) (lf 12953575601) (lf 12953575601)) (node (lf 7449976939) (lf 130852286480392) (lf 7449976939) (lf 7449976939)) (node (lf 1597475) (lf 1107967979624529942) (lf 1597475) (lf 1597475)))) (node (node (node (lf 13356032135) (lf 94568939356204) (lf 1107994367903711288) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 9297942725255005323292) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 1135006070465986612) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13798700558169410289718) (lf 1062940778772611099) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99516339658901) (lf 1144024264971190339) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702859460757) (lf 7822194193255813709854) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827037) (lf 117660629778496) (lf 1827037) (lf 1827037)) (node (lf 3260681) (lf 1130534362313244752) (lf 3260681) (lf 3260681))) (node (node (lf 10268885140) (lf 7822122132363240767512) (lf 10268885140) (lf 10268885140)) (node (lf 4362575925) (lf 7084333445201925619756) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 14362214486) (lf 1990891) (lf 1990891)) (node (lf 3293529) (lf 134148203675656) (lf 3293529) (lf 3293529))) (node (node (lf 1035923583015338118) (lf 109961363914776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115941660810297348) (lf 7379517380278345973806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104127639725) (lf 1062934733606715404) (lf 139104127639725) (lf 139104127639725)) (node (lf 1008895936929988632) (lf 9002803831672416895012) (lf 1008895936929988632) (lf 1008895936929988632)))) (node (node (node (lf 10537246859) (lf 810743601377476654) (lf 8560226107782356140102) (lf 10537246859)) (node (lf 131404458762415) (lf 8264961085922410414108) (lf 131404458762415) (lf 131404458762415)) (node (lf 7852433477) (lf 1144013269855240244) (lf 7852433477) (lf 7852433477)) (node (lf 16510779624) (lf 1062946279485440048) (lf 16510779624) (lf 16510779624))) (node (node (lf 30238650343447) (lf 139651063988300) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407855638) (lf 810734799445983262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321749) (lf 1144019866925006912) (lf 6510321749) (lf 6510321749)) (node (lf 3244321) (lf 1108016360619688046) (lf 3244321) (lf 3244321))) (node (node (lf 990895282651873428) (lf 711652311524687896) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980091061) (lf 7896026213243641315372) (lf 16980091061) (lf 16980091061)) (node (lf 15638241445) (lf 9372081013107238862932) (lf 15638241445) (lf 15638241445)) (node (lf 3178861) (lf 1071986461069115400) (lf 3178861) (lf 3178861))) (node (node (lf 3825508361) (lf 8265096191712208519192) (lf 3825508361) (lf 3825508361)) (node (lf 963880284776317062) (lf 8265042160611307880494) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1144045712696983726) (lf 1130517865612050452) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 10469531676) (lf 8781695104366632828964) (lf 10469531676) (lf 10469531676)))))))
set_option maxRecDepth 524288 in
private def p27570 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x101c02f84009f933fc400084151e4d3ec604b86e78f3e1b9a3c1c7970f051776116857108aa177238fc019014504263d9871f06750006000810900be0fce7e483f31e4d04267fa810900011e6e8c4877082133f947938ff91fca016c7d88ff11e4e04247fd43f1878e0fc23afc55f0c01042617c81088e730f140a78738800300047934759836e43a224dc66f0621126624c84e109351ce62408033099a1d643af87a10ed61ce43cd83df0a8e197a7fdc67b1ff5468e33d830ea34319bc25a43eb879a0faa8c4c09723121d1a8cfc51b02f945362a78600a23f13c427584ae9ff307cc7e44fef879a00ec1f445dd8b7e17727ebc27b22513e6e2ad855d0045129625284fa8ee316548a9473f82360582330c5c30bfa19842b346eb809a464a000c0011fe9165e21685ba8213050c2cb81088d9b1e843b8854a80030004375463b805a11fc25b863b0d9a1cfa000c0011fca16840db81df040a055c7eb827b1f36011c7fc911f1fdd3fe601680650db61e8439c84b70cfa3fe2202c66f08093fde8a6806480033fc400085a30dd73f241f9c1f31fc900067f2804d078e07cc10281571f923f5c0db81df2322098413d8ff71f3616541f987430e8e1e7c3cb86d90dd6019400080968ddf1d2c2fb876b0f0d042602683c709420fd43a187490f3e1e1436c86ef00ca000c084519d8b86179a8cdc2650bed46662e18600a32f087c1ad514da29a1ce20bbc17701f1465601684b683c306dc0f05193878e165c24f83f4a32309f4894518f8762463629b818e896f0f142b9847f07bd12d625a84e9096d440e02f9102a31711cc259460589020f7a189c3cd0c090c461888347062546263cb86ea8257002c003812a87fb0f3c1fe42ed80b21002174c2ed067e0ba28c3c513230b14b42a250e980be43a28c1c1150a6a12ca8c0c0e10a36125a099c36506be0d845bb412f8266004c097517f836a00e40e449bf864e0c6419189bea2fb02e407845eb8a2615122f4c5eb0a9e17a28bdc7ab0e1b1e3c38651798cee125a8bbc21104e545d624584fa83230d0c19e8531032145ce1d3830aa2e302e4096516b8a9a153c2ff50b184e61a0c8584709a2d61c228b7c0b901ed45b61599149867645243d1516b8f4e1ed2862c16b218a13ea8b0c0db22c1078e2d681e288bf0e8422f5169879a144c1f651678f7a1ca619d87350e51459617f91638f6e1c6e3ce871aa2c3146c84c515f861219fa0c0c16903011ab635683a10bfd45762988544a2b71d143c8c7a10f2145660dc82190045455e1d083c2a2ab00542b3459b8b36454e1e383f2a2a30ae41ad514f836e16a42b3514d8f421b6a8a5c7a90eaf1e743ab50a78d02429a316c5670d1618b427d51498f661c7a8a3c38d077945161b28692a287140c34843dd878a0f728a0c79f0e8528965428a2503362562349c6810d251a463408690a27f1a041b586928c531a2c314513d8c02085c1ad46298c5213ea89dc18f07620eb4301476f87521dba26ac36f0bb61a5a0c7c16b031d117e10b82a70515116e22d84d508bd44e634385190c961a7a07dc50d0ba6429a07ac0f5001603ea363c03f07cd1b1600286c70d8944de2e48442895b01742565135854e434a256c3cf095a16ac2025133875e1aba898c57d07c944be2bf85baa25b06dc0ef512b84f612360db85af03bd1226244848d09f544a60db85a303bd449e160835aa24b194c33f5123879e10bc2d084028ebb0ae418646c98d921d7426646af8d121aba38ec7850e39076e0db81daa2430f340da80410045447e21691168f27160c1f646ed8f421bb2366c6cd0f2537ce6fa8df309f544762c5804107d1446e3b5873ea23310bc88bc5a12225278624089e08e0302ec1ad46cf8d9e1c0203ac16f00e944563c2875c87ff0f3c1ff5113879e1002888c5af050d440e1e79102a21f0d04145510d803204d2885c5850bcd442600c812aa20f170c2fe51058d12078c2d485ad0d5d440e2d78400a20316b40f050ff836e078a87ec0b9025543ee1c0817ea1f303ac06d8022a1ef035c072802282ff146c0bf50f5879e1012879c3cf0b5e1012878c1b70b5e078a877c73b0dcb1e5c37250ed8a36038424d50e582d24392875c7a10e7143a62d781e0a1cf1e9c38450dd82d24372872c3770301438e26690e18e721e843ac50dd8a3a437286fc7390f421de286ec3850301436e3c6861ea1b31c5c3ce87a8a1af085c14347b18ab2157c2fe47a58a9a153c2fe46d18f4a1754368878b0c451e363d887b30f111b4e369878ca1830db486050d5a13e1e8a869c37507850cb619682fea1a30c54867c34f051d43360dc81bb06b5432e10b825aa16b1a0485a46f18f4e1bc2864d0b90779431e1b28361173d4316060818e8e2b1e9c38a50a5a14a188a861c5d5046d430628885d50d2d42fe15c90baa17b0d941b18a9ca177085c1bd835aa173428c39750b786fa037c84c50b58a221a52859c0e702c51dbe0b58113031d18162c383ea8c07180c2ab86048e671ef41de86d78dae1cca361c6c30ede152a858c6a7215f1ee4389c78f0e251c463d98710a15b02e401150ab82d60642854c473092d429e30f8697214b1e2c851c7a70f491bde3d986f6a1431eec37dc76d0df5427e3d987b0a13b0dcc1e1509b8f621ecc39646d58daa1bca0bfc16901c205fa84cc16902fd425e2e6835509f5) (q (ReplayFast.packedGroup 6 0x5e427d50ad80aa42b284ac0bd0045424e05d82c28e3f015438f8134a04f01647fd4485890a46e21fac05707e905de01b817701f243343d94f8382121c1c11b475f8ab21d7a082c105204e47ec7c1508f805210848f1506580720732826c5890395165e2be859687d7162c1f54105a0ca3e0c08282052099422629a90aaa007001c0e7462b8c560b0a0bbc03702ed3bee01e858905c2073a3cfc03b07cd12ae25590f48b97162c02083ec8a930e7c84e43f180de0f42111c5cb044504163cf827d0b5245343cf827d0b5244b400381dd1f061e7c77d8ef920ca07fc80181cd039e091c11e82b906b60eac3014095a2a60fc404a854902090fae02083eaa0fb15f42188fee862700fc1894fc180ba445a7d8c57707b93e862d08fb09f2f0ae4187479f9f061e7c83e90931f823e847cb803923e53e867c18fa1209a08148324fa1a0fa424c01280071f063e848fe4fb1885e0bb27d0cf831fae44a47d08261008e01a484480651f621b62844cf8302ae41923cfd0951f0647c47cb879f211e3f067e090030afe101c7c18415211244ae2d085ba9f833e0c203820303d2424c8138fc12112017c88b4fc1882a3e0a3cfcf830f3e41f484991f31f063bec77c912b1f8247f402d91dea2573e0c0a09064a0fb41f47c1479f9f06009c8fc908922563e8402380650db61b6437186e70f3e423e849907d841641923cfcf8300d2011c83e900303d2409c02f879f225141f62d08f83004e15fc0e6822500fa47dc83e8451211e47fe21785baa3ef10b41f4512b9f0644ac84991f7209a3f5c8fed02723f707cc832512b80b23e0c0fb8209204e44ac82651f98e863e0a8fbcf831df63be40f781fb204e400c02b91dea3eb009c8f747438b2a0134013874322a547be02391eea3e33e0c8f891f3a00607fc83251f1a0ca3e0c102820b209a424c12491e6a3df1d0c3b851ed85720e9c18751eb89be12ca8f4c10f0185479e2bf81cca3cb13a42a251e389020f7a8f0c6530931477e2d1857f03c244b40e78727039947762c581cea3b70dd41e191d98692096a8ebd1670d4547562c581cca3a709240e650e980a21284364c6c90e911dce05c90e922e10fd6141877280a301441fa42458c4e12dc32f87650e7901b612285c700d94626027877104ce46228e8c2b905c5473e2d6912ca39b1de42da449189220fb28e5c5570bc501b60368222a1bf437c2da51c98ca6124a8e3c59d233143be2b88069006208b403e90ef07b946c68c9849f236147161a08180a38715ac30985b4a3831a6c2f451bf8b4e43d2082c1050d8946f61d891bb8a6e42aa8dcc57307bd46de2518fe0a36b0ddc84c51b38746062a8d8c749222a133a8d7c2bb01851e163c28fe71f8a07c47e851ad89d615128d5c197199546a6298818c8627124418941938a6e064a717ce2f1c6213ea868c3a721a144162c183e8a1870e9c18650c18b3a16ec35a87a4a12f1afc66547b380fe008a3d3c9df1996069c68747a18f6a428c39a479d8a6242aa3ccc9df199606840d38325152e343c62687978a2e0df40c0478f8a2e05f23c2c77d1fb207b47e5477d83ea081c7e1477584fa1dce2d4912c8edb27644be819712c51dae4b281a513b5100e2d084028c77108431d40fb8d0203ea3b4c1b722091d9e34690968ea70dbc86146998b3a16ea2eec60b0bb9135634084d483871a0434c41af835e070a0bac16502e90f661e283d887b70f141ed418982ce0622351c6830d451aa634186a88d4b1a0c35247358d02430234ac6810d291a5e34086968d4f1a0c3534605883e181237ac7350de91c8e3b687228e571db43a946e18e561b82002c76b00091d2e3b5874a8ea31e3c3a847038f1e1c0a38bc79d0e2d1c863d387208d971e9c36545c18f661702392c7b30e491c663d987188ecb1e143cc42158f2e08523aac7970ea91bfe3cb86fe8dc71e8437145c18efa17022a5c7750a951d8e3b9854a89bb1d9c26e47258ec61372391c76909b91c863b284dc86771c8c19d47058e4a0cea365c721067508563828214800b1b2c002519f82d2467a8d3c5a707f91dc60278770a26f145c8ae46eb882a1baa176c3cf05d9166e029859a87a30f4489b46c7879a1b1a89ac3a122691e4e1e68792a2630f3489851a58b4644ba061c16d018518c63458630844706e411141dd836e0772221c3d1088505ee0b4817a82fb05a40be418382d2060a0e8c1b503a1073e0da81ce839706d40e541cd836a07321f3c3cd07cd0fb61e683ec8b9b1a342e64403879e100a161c1bb058511ee1e9847a839306d40e4418d82d606320c9c16b0325062e0b5818a8d3f1a1c34f50b586e242d21f4c3cd07d10f961e683e49e4f016c7934fd780ae3f5a878c05f21e144761e6911ca2eb0d3c1a4830c83bf008c2ad81dea203042c01150e98132008a12fc2dd06b5096612c834104bd134625b90e109a142fe30385b4880b0f3c2024605806618127fdc5a722253fe62e185e29feb160c7f74727874e42fa379c6f306761db43934fe58a6644ca793c1b706124402000c0011e4e082c7f2479f84c2025a3a1c7430f3e1b640324605878a15bc30243f5878e0fd27f8c05f21e5123e247917487bf0f141ef4fc98b22454a0f1c05b036e0c240f143f589420fd2254c06f09f5129602c90f48803171427d43f389521292000c3f31fea3f242d083cf0002) (ReplayFast.packedGroup 6 0x1c1628b90b689ab037c179c385213108c616b8b2712b228f435f927306ee059c0bf82310786289435b86bb07120e8464b8b9d1a42346c6938d290e0a300429284ff06de08441498d070bd213542ed87a32062427c08482f30d4908c65ce829102fe08c403b90dd02f6037c93b8c5304220d9c0df8d1b1a4e341c2ed8639046645ec9294231a4ea426428e816724ee0e64118836f1a4d08c693b8211213214740bd82910462314c6938d07010a1a042ed8f830562491c1718651039908c693b8211052205fc0df82310e1a1eac68d8d271a0e18e4929527581be3484629927706ce084493a52778556300293ac29102fe06fc118870d0f56346c27f86bb247a349a939cd2103322a6a8b1c5ad03b93496069847901852796295839d0cba2792691c05703b5346614b82110bae01e411b4d09842207541374c558bea2a625cdc11b061d2a661ce852b0d4d28f64ac8b2705ae1afc51e8a99152e06646874a9986ee49945fd4a3d8d6e1aec51e837702fe2a6414b82111736349469591631a16140c1b784d50f561c3411b823300ee06fc0bd80df18a92e6e14b83990a56348c68485030a12346254ccb9b17422e7c281829b1a4528f635b86bb24e628f414b8a9906de0db454e526d81be05ea691c3990a5617d46918b9b173e2e542e9926b88ce2c6a691c5f51a1217541b7926c9a13348c68485d724d549c62c281cc953317d41cc92711532348c937c51124dd49c62fa839924e128f65cd8199147949ce54f81991a4949c60cc8a9d0a0649be2ea926da4ba1a5a935c4672141495e1d092568deb0db490786390dea1ebc92952698a1a1a5a92dc2111f05458e5d085d71a15428614b91f697ff458c35449e5820e1aa4850818892b32c9c16b89590d761afc35b8bff1a4206744f24bff93be06745cd8d231a4a0a841b785d5073a14ac9338bff042217d435387b50f72439c389925aa4cf0ddc932c3a105560f0a931c1090e0e08ca4f1c05b03b51c2e1b382b3063206fc168870b0475256659386bf12b1273e2c281ca92b3273c4ac819913c5273e0ca819d15310cee0ea833a8e0b1a0c3408d2a86770e540b3833b0e0a1c6c38989cea4c3075413642cb859605d292fc0c502f5497610887a30f561c44386925b8da609bc11981eb0c3949662c485850d3d495e155909ca4ab084414b8236a4a7176c28681c2a4a3143426a524f870a05fa385c7170e1545ce0eb9172a49b0e44352523d86d618e434a42d785ae2c9a46cc5f501f50b5e16b88d919952f7e0438bdea4730c8c64ac2a5077931462fa86a697bf02040114a5185720b9a46cc19711b20b5c91e8a5092e71c8c3d648d985ae25cc54288d891b7432434a48d98702067c1c7819711b648e44f1818121ba05ec87d84fd1a46031406f80dd01a63464628863906460d9434a87af0dae1ea438b88d922860b641de82b3037a0a4464a8bdf05322ffa924c2b3248718e48a1523f877a42e434b523d950a2a5a917d20108ad48968b186a4a2870dac91286949a3b161c1f44a8587022a12682c52f0a89300e23a80c297f307a48044bdf842e0e9c12a808100462f5e0eb809f05092a1628b91fa94a348bc542819f1531236e45b819f11b50b5e1ba82ad05ae0e941e146bd81121af24e7c2fd030e09b235ec17b249a096a16bca51139e0b5c35f8d2485af1af469582ad06ea06642818a9f02fe022468e817b018a037c62a836b0c721a543d4871707860d241cf8255193606f415982d68d7b1af4692819924822a7a348d0a50d2129464e786bf24860ab489a837507861aec1a4839f1a0a2f7c5ff8c030332140c528817f01122ff45fc817b04aa174c06280df037a2f5c159836b0c7248fc34b4d058d7614ac1ce85f50d4e1ed48518d05033249248a185cf0112476a8a1c3750d7634141e18349228648f4927514386ea0f0c1a48347228618cc923924f811205ec8ed924d84aa0374925c585039d49262fa8a9d152a119c2e9829b163534161ba83c3068e348c682850d0ba61a5c348837106d618cc54c8c51248f037c173524588e612c2921c9cf0d7e0dd49218d271a420ab40cc83c315360d241cf817f0112096c12a8c971a3605ec2e781bd018a037c62982b306d618e491f913ea48734840cc8a9b2483022486e523f8f521c5c16b523d9a46066454e80df247702240bd523981122a6291bc0e705cd48d617e818704e948ce02b8022a3ef17d458d4ccd8aa247da4e7c9df12e704dc0cd819d12e61afc687497392e6273c28b8ccca1b7017487e4b1ba1b61a9a512c39f0785273e4e791fb12e5273e1ba838112e728944e781a1032e25ca4e7c9cf032a2c6a918c5310edd48be0cc8197199948b68bd8232a4570acc0ea870524531c4c13752178d0619741599216a4170eb490552278b560ff2912d0d905a9488e1a78256a44301dc0ba521fa1aa42d290ec0ed2131486e2ed8acea433176c5da5217a2ce1aa290ac3a10515484e32e86a4a4230acc084520f86ce141c03c920d819a05d2905c0a10f39482686a86a4a40f028414552058f4a1a62901c5a303b9480639587aca3fb110c27d51fb811206028fcc2550436178a8fbc55f0bc547ce01e81c89f133c147c481ff1f1d47c62bf81caa3c7145c87251df839607242a68007225946e628b8180a1c701741ff4033829e120401990e307bd05e601b80f902d2))) (q (q (ReplayFast.packedGroup 6 0x1c766d8816909de13d40f083f50cca364c6e384af009e127c3648c6d01922ae2195d1191b6216742c2800f1bf236840f081cf07ea0b146c9804f0cf636a41778db102da13bc1a5835109ea05ac6e384af061e127c8c9812d126a1d2409b82a50e3a0caa6fcc1ed1b5137b60b7816d2242101c7fd8ded0d3236da6f6c4071bda103434c8ec89bdb101c34c8eb69bbb0d541a5816f02d6028c88882ec91d301a48c4485d83fa3672361c04b04121b0a3c0c16d02d200f407946c3840e36a2325c5c3229d012e0258e791cd2082c6d2463b879a0f3c21c45bd838a0952025cdcf02de05b4025863b00460f3c7388da5009a0f347368409006216f2321c839032e232a31dc1b71c8e06d42eed28f1c4512de0b6816f1f35012e1fb857906aa0d0c01285dd1cda369421084b70c76155c2d185a10b3e179c7238e711d1a095402586eb007a1d346fc86e1029a019231dcda51cda10842bc85bb085e39c402685bd8b7a18960a980648b7b108436d86d921d645048ca86eb1d1219e474644b78bba39b46d28421004a003400783f70af2373c73a84510c9612dc2e185670bc6189434786431d1215cc31d44b79cda0f142bc84e706a213d4742867d0cf63a2424986311d1a15cc23f84b70c4e159c2c988e90e6e16f436147438af216ea325c0b106aa0d2c0b7816b0b3a168c14380a28bbb0fdc6e783550686010412a803f1bf236940a685dd1b4a15e4203842d1ce21d0c8ce8e848bbb00fc27384f5226217a4325849687ef3acc2ee83f71cda3694020878087ef17746e78e7f1d66009427384f507aa15c422a885d045e388c01e8da51bf21254210814d211e12044f587411a061b84032804d009601247388e471c1a43cc1fb811b03c121762ee8dcf1cfe1154759834306aa096c6ee803d1bf20f5427384f510b937762ee8da50f03388c0ff8e688bbb17743c08dba9bb305ac11847818bba1d9e1028e9c8bbb3acc3b38d8f0f02177422a92931b5a00fc6ee84e709ea44c433e84968bbb1d9c2ee8eb306860d5412d8d8f0f023fec6d8822d1bb210245ca47819d661d9c6c780b71bda11543c04deda52636b42188ddd83fa36da3c0c76706860d5412d8d8f016e08b40b58adb02d228fc23687809bb336b401f8d95045a05a40b98a4090bb12542408ba48ecf1d9c3bfc2051ba11d9e2ee8eb306860d5412d877f016e21743b382091bda4a1c14181ef1cb51d9e10487671d6e01040fd8e328ecf10343b3485d90ba0824764485d845a05a40b585a7222610ac236928d08aa28fc56d878183322ea23bfc1fb0efe08140f78e4c8eff08142ee816d02de0fd47139121234a101c6f48e8f0ecf115487745dda52208146e88ea109ce13e475984ef09ea1d9c1aa834b1bba0a1c94881fb0412081494b828b004a0034007834304b608b42ee877f0f0211546ec8fa11d5d1e061168ba28eff05a47198eb7007a11547288e008bbb1dfc75b85710bba1154206878122360f723bfc595078e08b42df85a31c4e3a3c2bf85710bba11542b3877f10ba189436152978082389a948ceb325220f54949929583f236a2948cd8f045a0d0c1aa825b252236b2949cdad008236726eecddd252636749448209225a168c71952939bba4a240fd81fd225a168c6db4e5182e628fa6eec16f02da44841a1835504b639446c781ef1b9a44b42d182091bb939461168e51252311545d14e519b5a07bc728912d0b464a361048eb6a50f05bc0b580a29d670d0c1aa825b250e39fc6e7928d1c4608bc0b6816f1d66115473683cd004606dc723928f83d23692946c34306aa096c945c16d02de4a32943d28706860d5412d816d02de4a2c115822d1b964a360e681b50aa6008a945c34306aa096c9454eb382da05bc42f8861004537666ec8453089e37526eccdd908aa3aca945c16d02de218c4338022a5134a240f281fb1b414a2670f81ef1b394a1e1a1835504b605b40b78ddf250e008c0da8e390452218a943c34306aa096c9448e61250e079471c528982da05bc0db80230aa64a2494581cd1c714a2e0fd8dbaa5134a241158861251a4a2c0fe8ddca517139c115886106864a2a946c22b079a0d0c273845503fa3adc945c8750ba621e433e869ea513154c1e69289045a218422a81cd1c554a260e68dcaa50f154c0e646c9893e1b248c945818b06160424951e18a3601cc03584fb068a0602077c0ef23c14a1686e803705e54a0e08f8125004549b6291868302ca1414390465585c249b2324c6490caa159a940c3a90a6a049c0c7527f887a10d42d090f4a4fb0ea4089818aa4f714d408a818ca4f314d408a818ea4ef0ea4091818a847713c427584b2846b08ec1978234964f41cc7bb840d20fd0b5e0cf87c6816701dc04780b284632c9c118819b05ae277a4b9c68112e549d62e28442a1b30a5c2fa904a846308c466542d784622c9c16b90d885e7147417950d9a1b2332a939c0df05d143660cf8d0e9f070d8414a8f8285b3436416c526d8b12074226ac51d09a90a3623780b485130a341a48288a4a703848cf51ab86fa49b216bc231164e46ac16b524785263e0e108823685af08c466582d7152d25ce4b98696973719cc5cd4d27811e0622690c0e109290b5e16b8b27071e1c1435c90c7189a2e5c6808d111a260a8c2eb850d1a371a5c3d78b9d8dae0c8c1de4a3d92e648f24acc11902c1) (ReplayFast.packedGroup 6 0x5b41a1816906a20be474981430d9219f44fa847d05ca03e40af413989de13d425881390946358a09cc4ef09ea12c470a849f1ac5025e04b85a30822101c04a84ef09ea04e46cc805b1e4e46440f08dc71b7e0bbc2c982f5093a12bc1e7842d016236b401282450cfa370a17acd930b4643d46d8849f232236fc2c98db1009e464c3a487650cbe19f43138dc2827336a404b85a3068613bc1a884f501fa04e4177831905f21d640f08dc71b6212c40038679094201ec1728c62827303f404b84ef09ea04e43ac8db109621284655413981fa0d2c1a891a2812f0d2c273835109ea368404b8d99091a365409c8da90db20c2c0af81e705ea01ec2429293092a12044e24097812e123636c803d00f5025e04b86d9090b010403d40979b2a36b404b84850db201ec00386791b5236840b6834b06a205ac1868dc7026a0bdc2cc849d0e7112161a183510db20b9c12591f0812f101c20480971b61107603086e7090a107424644859b5212146db46e78b0a01ec125803d039617a41a183510c9a0b9a371c24b1ca217a236cc6d91b3a36840f38da88db706740ca8ab08db31b640ff81f31c3d1b6672681e91c4d123674c82031c4d1076105841c890b08041058d9c883b36dc0ff8e328823168c3a142538b0a094c0e643f787ee065c0cf880487ef1fe40cc88cc818f15e42f340978af244aa03dc24b24e101866dd8097018e3aec030840700f63b6c2088007004a00e401e83f71b76381420e8ecd085e3b940a686050e821b840fb80651cc2011c246827b1be110762088dbb009a00f4702802500c2101c0a68065082201841f780c708723aec01e8e05090236ec0a6804d004a101c36d90eb090a1b6477a4411883a3bec030840708223b9403d8edb085e3b346dd804d083a38140a680c71d76120436cc6790d92041220ec4111dca15fc1a183510db2018403d8edb085e3b346dd8407018e3aec77a91950e6e45043758ef90e7a445423f84f509ce124c3c08e9d026e07cc2668e6109421072208c4111b751b6617381ce883b3c9c70c44118b62104476683cf01623a22208c0c70b6201841f78438818f01ec76d80611b7610c4772820b1d3901860638dd900c237c402c841c80c3376406380611c32017420e40619b761b6407e80c7011e01842088ebb1d12165e2d085968db33764063805f083b3b3420a8dba882305ac11884211b75031e0638ee502d636ec2148230818f01ec76d8dbb22323b340b58415046102c60b6816f036e017c011407b9b7601ec04bce3903fe3a7203dc07b1bbe36ec04b82490ece39fa04bc03902d205bc046407b80ee01ec6f880b1012e3982058c7e11b75025e02b83f7012b09ec700407b9b76023c230807701621fd4013804700d23a7404a8ef1012e43ac371841104163b9436c8ebb078a114420e88e107ba01ec03e8573018e089477a86551c091b660b6816f223a4484203842d00b63b3470c814323dd10460ff8e38812b3a743fa802700d2109c13e80470eea363c02d8ecd1c320f1c0a080650db61b648a086e70129025e3a286e9008e025c1308d8f1d9a10443b84eaf9d1a2a24514819b12b93a367468b1f032a274a746c1a1032e25da744ce6103ee3b92732c007014539560cc8b1c9c372a840cb8b289c0305bc0b58df980ae028a6f3c1eb0001375628883710d2d373641488bd033e24326c7c05f091923a638687309077081472647f59cc21f860f98e9c8e3b012c38e8d9300ae36846fc8da48e3b023c05646c58b860d2c1a88579229e199418746c38cce12ba34dc7f50332205a312c60f11b90f6e3f08805032a20ea063d0eb0d8a031c1ed44b7840a3a82195c1571c4d012e05b86c30e3a0cac02583f706aa0d0c2bc869b04aa18946c784b723fe36c46df859502de05b48908dad00620d541a585bb080e23a46c99287050e07841778dcd0cf6371a6e6c5bb080e127c1228dc31df636a439c8d94896f36fc0b7816d22420d541a585a30b42167c25b8da1050e00f41328d951b8e36c46d684ef09ce13d425784950902127c60e46259baa012c312832b1bce168c2d08dcc9bcf3754025862506aa0cac1a5828b07ee15e48ff912d1b9b07bc6e68e651caa23a46f34dd582de05b41a183550d36095489083f70af2101c8958e008c4b0d0c1aa869b04aa0cac1a58625080e469414392868c4b3e840b7816d06860d5434d825522423754195804b06964a1c1438e890c4a0134708c2051d25189631286d92282386c75f8eaf0b2a464c0288ec31e4e384270dc6250db2450436d90eb232a3b548ca91931dfa3c042ca8f2700a2386a744c5a303c205b4277834b06a213d40b586791df60c3c257816302593756013802d1ba939d624086c89cb72e3c51d819915b11a6e72d869b009637b4736c1fb040a389a72dd1c107ed1a6e02583f70bd231b434d8ded86860d448f88ded251539461a1835123e24a2c3268ded807a0b9a636d2951b390cae1fb85c3065637b46364e01882a10847574ded8af217942ce86b10bf931b6361871d80962ae46db4655807a1952195c6c300960cac38e8ab9840a3a6249ac59d0bf91c762ce83f70b8617f41fb834306aa09542c285c30d62178a195c04b0d860fdc2e1834306aa09542c28ded02de05b489081b509ce13d46d68db70b3a446419580230ace00f40e28d95092a120438e8df91b41)) (q (ReplayFast.packedGroup 6 0x3aec7ec8bf91e953aee75d81f704063f0a761c47f200d3afe08b91729d773c840f58f309d6f0fb42e5803b04a93ace2d485fe9b43081410481ef202d198e0f68f3488ef11dc33186471b413aa608a84b49d4b102c7b64ea1831e01548554e9d8f463a6684f84f89d273a3c6d582071b713a3e6d38e6b041639ea744ce6b1c9607cc6d34e858b3e1aba736c2f11cd939fe0ea8321200939d61a782549c2316b47084e718f6a13e2736c39305ee09a48eb4e6983aa0c847994e61857219a41864e518ba6335a628c3af18a1393629387389c7b458c87881db00b612d2393c2b91c1a1c9c3458e3c84db09b419c82fc9c8f0ca418e89c89c3b38746604e458ce61aba720c36306c2290a71ec2b90e4e0e9c34687669c73194c07382e89c67169433a4e2f8bf644ca628c5fb0bf23142715c5cf046d389e60f81d5196d37661d885371bb1388e1a4825c9c3f074c047826c9c3b075461740d180761252067c11907f212d2001c0d10006033a70cc1bb18d9385618e88ac9c23015c8964e0f8d1a086c1ad4e0d86f6071c32882e485f70bec1374e0b82224402704c5d5042208ca702c10b1805380623991809bef05b415d90ba9be7071407182e89be33e7469190049bdb06f41714de98a6e1dba6f3c0d901d2008a6f2c62b0931377e1c6838f15ed3776098818e9bb31da402b91ba9ba315348a64dcf8b52372e02d912c9b8f0c746564dc383aa0c748024dbf869e0d041724dbb8aaa154c1a78341043a0b9c172803d1b5b03540114da9831e43140984cbd939232f40808b129b430af43184d9d85ca0b9c49ec03d039924ee49d893d0acd36662ea8ba89b2b14342888aa49b27199c7f24c6d8576008a628c37b2176433415e856685d702541754b9b843a0a3a58dc38f07162c4a55cc03923cd27161c689c493c3015c0f049c587162f924abc2bd06b51b3636682ea91c3379c80f485d80760fb241dc0190261201629b83b10d5d1fe62fd85668b33146c2cc47f587520d6a3f0c70d1f051e6e1d6828e8f0300e48e9466186fa19823bfc5d324d11df607384988ecf159c33281d906191b361a7825c8cdb0b6c12e46358c6a1b32332c6650cda159a3b2c37d21311d361cd90a086a310a41a8407b884201ea3a4c0a91bb91d060b491e08e730e6c628432b8b1e0caa38ec3ab17351a162398d208b831a142e046e984021df210ac1b1042915de295857689f30e5c27c46e7806a3ec2371c50924791b6621091948957169c25546c5870247ea330c51b2439197e1d1879c8bef432489f42678c16165413385bf0bed0b761bb817e81770b7405d434b8b0e0d2a315c04123a917761d192788b3342640c0806b21f115de1ce86a489f3149c90944dd8ca6125a26cc089235512de334830e85f7427c35386a309b20bec0844491872217d414e8b1a891b044c1d4830a883b42ac1184405850e0a2c035923287bf0dec91182e483270ec40c9433386660cc426e40bb817618aa1a8c56f21be46521a5c03f09210cae2b590be85f300d42bb83de808b05b40b7804485eb169c2fe42538a721b02122c055014505060cb8cd68273005c8aa40b1834a067c4a740978332255a03dc14d13c101160da8039004500960308025004e0114013871d1b4a36dc04a885c808b011410582091cd1011655c8e78804f15e403d81b5012a012c00b80b10b3e198403d80950e3a009c25b8e84804f01ec04a871d0096025c02f8139008a009a09cce111ce1011620391a4804f165403d80950e3a0504013804b008a454c3a686e1027201920a0c77f1b9d04e603d809500961c7404b805700be04e417c820502823832058c0b1027301ec04a804b00aa02b2058c0b100f6025438e85a3012d02c62bc807b012a012c00381cf002e1c740da835506960d4427a830f012e015c0ee828b0b86159c3238630812f025c41d8e46812f07bc0f98e68812b00e4129407b80f631b46d2407b80f639b4711407b83fe07ec734402ba5121774723402580c21074012802b0db1009604b8025016201ec04a805f1d4207fc3718e3c80f702c401280970cf20bd403d824b000e37b204ac0250162025c04a82f48163168c3ba827d002e016c36281dc812b1044203809509f213bc27384f500f600f42428007232237cc7688eff1c123afc750804702ae39d2012c025005701ec00386e2804b168c2088095012e0094793802b00be10143ac402b880e13e427784e709ea166417c81ff1bca0cac24640258bda04e42088407012a025c27c84ef0696139c27a86af005637947228047004a12bc2cc8e2f1b96127c0348d5f1ac617d43cd40259c8a164c20385a3079e017c21690f5016238ac24e8025048a19f4720402b8272168c2088407012e07fc015865f00be10b487a849d1d523a3c2c982450cfa3a9232fc09703fe1044203809502da13bc27a816b095e166432f805b025a37a47498dd1026e47d232fc4110b32025c0ff8407012a0be22ccc16902de093c05584350076023209cc411080e168c04a809705de1d640f081dd000e016c13e807b02720bd433d8e451bee387476b8143005647ba246ce2f23ea372a17cce0f1bd23a4c6e8814323e90bd671e81ff1d4104e627782ef0b46077413e81e1000e01ec2088407012e0d2c32d86af0b460bbc0f0805b008a001c3ac81390cba0bd470581ff1c1d0bd627784f50962) (ReplayFast.packedGroup 6 0x1002081c2b3020548de15c9236a583193496052db85460ef296cc3170779459e341821122ce1ce292ec057225147261ce8188a00707740ed854d20053bc60e481cb000e15340f04d218a3634823a4d0270e9119161ca86449c0b148c77840d781ae38126cac5031b2912ae02e84aaa12b0d5401285cf0686096a847c29b24b91016847840492e70d944b946bd87021af23b9c0550ee51f0e1cb8bdc8c7b18f43f781a30f8d18f60cc819d0f8503be329863d01de472484a8498a5af0e441c6838b17d120960ce8824a5ab069c3e252ad833e4ab26f2c0e70ca6379471c43f78a720fda72ac1e30cfd1fb63f68e548087071402152d38022001c04641df836e077a15dc0d505750fde1fb8825034a1fba331c663202207bc7a94663840a198a968cf45200e07cc81552cf8b0e0fb2966c05b22e14b2e2d78566a5932d4425c8b48a58f3c9c25742218442173282ccf5308163d5282ad055081a4162366c6cd07cd4b1639783bca58713c42718496a5830dfc34f52bf868e0cf417252bd81be058a95dc1b525753a4e28e869e9d1f3a4c747515786e6455a3fac16b0fe93a4e749820504123a6a804cde7213136866d09008a57706e412b52b98b9e009215dc47905754ade9288a5ea56b44741f286c70b0e0ba2912c57b0afe0b92180c397244a0c02959d2b313aa12fc67452b3898a12e44eb4a03a566280c25f8d72a567131425c8a0a8d9b0104366464986fe192434f52a79b7e09726d0cda1254e07c41038f32a54f368479d81ed1eb13be60798ef8a3d3078c25742bb857647a280bc5030a0a14045544e55904206643fb47ed833e06943f64dad806e36b2511ca231caa2a1a511c19f034a289a058c29917f1025e0588097016225c40d18a228163069c0584097833a025a7f3c58307c921762c1885c95db4a9c576404381c6010a7e5c36306c20d945234ec99f96405c7f381eb04063b2280bcfcb041607d47644fe79e4607dc7e24fcb9f963f9c0f381ff1d913f9e80b81e91eb13f2e7f38fcb03e63ca2366c37b007600fc3665009a5664014804820b1e614ace9598f4b03ea3d0a959c1f703e640ba958c11509614abe1be816918db4334636835aa55b06743e74aed95da4aae1498ad8a553140c28084ff1a7d4a9e14c8ad5853e2b5241dc01110754a9628d86c48c8b14a408381888c83191432052a3a4aa1c2439c52a1871a14ac34182a306be084439c87b50f7a439c90086d722560b1c1de470b8bae1c2a94fc293253d485e1cb82a106ce1a0c90b524b84b600f49254d09854217d4684529f842209ba94ec5d524c548d638887192469061e0c382fca4df17d41b6926ea53743dc0b15299864e283a94bcae3032a264a94ac5d700f208d2949c739252343543bf528fa1aa1a5a946c2b324014a2e0df8c4a8623045c0eb8310a17f45fc8f9817a997b42fc65e46858a361a12943c51b030143fe02d90fe9ca333e47288cfaa41b146c24a462f811603740bd4305860a02fc31782c28a170da4285920ca4e305940b38a2ea4d30c7453f47338e6613e2921c365062e1b8c91ed0b9228d48ce8578270a457194c91b52239d3a1cd290ec1070e511aa63d187348d270e5c354422786ce089c16782c70d25485e2fa821124550b561af82d4a4270d9434b52119e96104c7a3462d8b5618b2900c21106ce1b2a0e1c36b038543be179928501ed366687386cb059a08ca6a5c7a51ff12f265e48d4b1796175c6c44bc99792174c6cc4bc9a1de2f2285fd0bf13ed47fe1c1835aa3f716142f151f58cd21aba8f7c3932421478618b8caca3bb0acc1694bff872e2ffc18051d78aba158c2fe40cb8c72142406591428d53149c35451d586d61dfa8e9c3a3078547066b48c150bea3592081c1030e5146ee15f830ea3470e2c1c88cc2a33b14a46c04e45875639128cbc5a10acd0a060e9808f0509088e1408222a2cb0e4c2fa8527242d1ca61cb865d22ca13e2349c7290f5e1a4a708d27d022638442465195857e0d6a8c8c2172196095c01c91898afe073a13ac27722e909c613a833704e145ce337811b0936363c25a51558afe09624f0c5a313c1453e28880cd248545362399182a27f01048ee5133a26630fc1918c86a2670c6418e8c4a8c83193c2b3463d87a60f3424945478c82151c31e512b86c208ca3fcc5f90ff144860918192a237001c079472b86fe1cac34f511185ce00f4172451986fe195c28c869e9dfb0df406f8efd2355440622d920124a1391e7238c8706422762879c55b0b4a2e6c01150ef8bb6352286fc57f0af60ba285fc10301fe2d32850c05b0511423e0dc81b7050d41968bd86929f1740c47e8822f1f153be61718ef90399407e8bd82388ecf16142f246a98cba1aa2323c2b90ca2191c3b34fe58d1a465a7d8c5570bc93e76091811d00453e6e780805b0509255e34589569e030a2c14285a903c1088e03882229dff11e427d40ed8ca6146c0764efd9df241941714ef985c616241734ef587520c32778c5271ab93b968bd81c28feb0ae43fa420f85ca0d6c0de820f046503b607690a88e570b942c28d9c88bb1cac22e4ed79dae1a5a17dc39b0e220bea373c44f0dcd09ce1cd85f504e53b6e1d190aa9daf134c3534ed587464272768c20120113846708830e9d9b0e641cd8b569d933ccc78f82011e753aee27984e509293a162ce8e8497f3)))) (q (q (q (ReplayFast.packedGroup 6 0x1ea03ec20b1d2901ee1ec85db177d01a62d88e8e809f00c402783dd1d9d013e0da92f9009e3b9c2c2876725964bfc73d404f809e1d9c077404f836a013c96585850f7d013e0278e4b03ee17ba027c1f100f500ce1038e76806300cc018804f1db23a5c1058db4809f15fc97d857f0062013c01983ef09ba1a3434581b51dba01a42b3859f0b463b8c72c92f300fa376c55c82491cee07b474b407d8ae2014439b9141232501a601880331dba013c2bf80690f02376c22a88e680d300c40198e971cee08146da40318d1a1a2401889350062013c1a8844f08a21a241ee8ee71bc201a43d2878080d301a43468357069a1a242fe86030b520a12034c3f500d2392c03dc2091b4501a60fb92fc806301ec02784dd0d1a1a2c0da83dd1de6113c1338ee90afe00c4743861711ea19e468340318afe0f74779844f0ae2137434387811bc600c4028873b0dca37040348df51fae399c0f98ea280d301a46998d350baa01f2133c04f00f60f74779844f0c2634ca03dc033009e0fbc03d84dd04ce0f74773860d086634421eec68d0d0e47ea1a8c03307de13742198d0080f71a3434581b50afe01ec2b388e7089e114434686870bc6245c6f086110f023a0a03dc57f09ba1a3434385a30bc6099c03d87811bc211442db8d0080f70d5c1a6828700f5099e227815f8c1234ca03dce63260e3a0a027c68d0d0e01ec75c857f009e178c75e404f80f63ae40198eb50d1a1a24027860902bd013e0278ec10b2a137413387870e96454c0268dae809f013c03d8eb90afe00cc75a868d0d1606d42ce856706a2375c22988f486a301ec75c857f07ea394c3c08e6f03de36ba133c07b1d7215fc0198eb5036a34cc2298dd70f0239bc133858d0b3a168c7608e530b7e466a133c68d0d16245c2b3404f80f63ae42bf80331d6a13746f5804f0e8e1d5413383511cde1e046eb404f809e1a3434491530ee216342fe8ec084cf1a34344878304ce057e49a8ec080f700cc75a84dd0b2201ec6f592ef0e961dec0af8e6f0ece470c75e435188a611aa03dc07b1cde057e1038e9080f716442d8803307de13743448daf086e01340fb8fc91ca61d2c1fa827b0ef63b045fd8d150bea15bc2da405180620f72019c03307de137421c80511d7236e402683511df63aec701807b029a12040af86c91d363bb40f98f271cb90d4601980511d7236e426e8eeb08fe1b6439b873d2282445437584cd1dda385c793930280a3164426e83511b5e07dc1048e531cde09f43b38ec11d7a0cac3bb91410dd601447628f271c250d463a2859100660fbc21c83508f7f36f41048e8286a33a3c6d5876703ee03bc72787bf1d4e0d44303827d1d451efe26e85891df61e0475d8dfb0f7e374a3a2c59100660fbc21c84dd041607d41038e8f1b5e368c2f787450b123bec3c08ebb1b2e36443dfc48108aa340a3a2cdaf1b8a11fc3a28d9b1e4e19fa3a2c14521d118d60f98e5c84fb1a34344827d1d6517be6de87671b4d03be74f820b1b7900ce2bf8033124a4bec2db81b50d161a342bf8567003a04e4272800f231203bc34485fd009a24bc4a688ed0bde24a423f867b1d8917be2ca83c709ba1a1c47f85ef22a6247448287bf0e8a18dc31a48ed8d0e3b04779847f11da24a42e9892a929b19ec33e8f02925f0fbc27684f30cb6127c257890a91ff1a1c34488ff129a24bc2e98ebd090211fc7038efb1ded24962bf869900662494054912f0b46345c985ce8703de399a68bc4dd0d12345c984cd150bea344268bc92509ba08c40508bfa924b1374276834d083900ce2bf92fb1b7a36bc2b88033124a19ec6e449259b8a36bc2bf83ef09ba1a3434584ed09ca13cc0da865b092612bc23f849f1a2e249433cc5b70acd00ce6d784dd1df6365c33c8dab1b92127c01952fb8d1a1a1c2f144dda6124c2c978859f0b4644fc20383eb25f613b41a6835309e61374073830d095e4c3498784151b914c3e20a8dab1b46127c0aa82f7138d4c366d98e5703e63a52985d2fb0ed9137627284f309b94c2698492fb1b7210547655309a5f610a42098db2a60f1844980c265182d4bfe72e81ed1d354bee97f930125f24bec75c81b50b164c1696593039cba07cc74d5301a5f6101c10581f72602440c7295301836a162c9658e4ea5ff06d497d8daf0b164b2c6d192f91b7207d46d552fd83e2369a97dc41f25f210846dc52f9836a15fc75842f58d1a1a2417a52cb8d1a1a2c1e792caa32f1a3434386150bc636f2758c68d0d160f3c8cb456f8ade15ac3b38ebc87bb11541ee47678d1a1a1c12587668edb1db46d784151d611db620484211b65025e04b876d25ef4bdc0cd819515194bde59181a1145d4bd633584aea5e739640298ec6a5e31a3434581b5079a162c2b352ef809e3f221e8c3d109f54bb61bb817a8ae711fc2b9863e98a31a2462852eb8a620e8c0c752e986f642ec70786009c2b385446552e7849218aa266c1430942133281ac249157106be09f8f1a806b00d40d74feda06a11fc8154fe39fda11fc7f152e58f6a428c6ea4f5f857238327a9cf5308fe3d7a79cc1e71e714b8e7a284091e8d4b861bb9286a5bf2efc2ed8d3ca5334a6463b52dda5ba3cac7ad81e71e794b7696e81ff03e63f3296ecfe903d2406288dc20503fe3f6a268c47f09a117de009911a8b030d7c15185d50bed10062c085e30d1a) (ReplayFast.packedGroup 6 0x189615690d28c330e7c7cb46178a461ce2309c3db226a008400b800f003a077a308c3a1054e435a131d04f04c640a2306c08904a918263048fdb1fd2081479546098c123d6c0fd90308c13446c0fc8f4c8b3f19f4249440b8f0a16d42cf81e71da10f761cd916687b71aec1ed891707ba18ec205846107de24442d888670c121e2c85180331239182615086228ab7148c491446386ee2892205c3ef1222182423186090ab6154c2dd85610aa6179c306860905ae0f3c1e69081211a41d4845840b0c22189482346118aa6008400b800f003a0aac0ef81cd11c11836304826710b6234c2eb88dc8c130f3c1e684348c0b175c3a645ef800638b423f8e4288670d5c21945b583f607940fe8f3a8b4b3f147e881ef1e45167e80281eb205d118e473846311ad05ce050817288a74a3c54c43dd87ba251c43c85d711f110ce001825685af15842ad82d70bf90fde1bb83c285af0fbc48880ef85ae0ec429b83f70042005c0778433100a19a46ee4451814246f2219c2d70ac2156c22991bc85af0fdc35b843305ae1f4a219c1a710490fde21980ef0d6e0fdc2b7859f033e11422cfc837097220c2219c267237a235c2b0855b079e0f34219459b908206644054595882e3d8a2c8c1a51001163e0cf882c8b1b196c2c4c3a902263e5a2b8c6530ef915be070856e890b0f3c1e984848847108c82a8f588adf0f341e9920c83070e140c1444f9e923d142278f4c8adb0dcc528456b876249e222dc77f0ba61eac3a8845a8a8f0dfc17344b785720eac25b4423a0b2105c211905089ef3f7c7e781ef1e5d13761b288da899b0dac86486e2890b14d4958430b85720e7c185446b8756398222ac5232499114e050860088a30fbc4668267116e15842ad83cf079a0f4c07788c9097212fc46287d31a420fdc8de8433814210e4300842b8cf620121f7c3ef04ce11b446b43ef879e0f3421a83da87bb0f7447a85db10e90f762e985d510c10f6e13388d687b30e8c8444351875a49e2195c63d07b5099e203855b0aa60f3c1e682670b760bd620a8429084241aa13ec40908263d92133c5530ab6101c1e7827d0812099a13ec3cd079e101c2ad85531ec2104c2dd8f6481df14cc077427b883e3dba133c41f0b763dba0f8c677095d05ce1d690aa82bf108c752414f883210247b6413985561522077c3cf07a61b0a03ec66325a101ee2e185c7051501a62a685570bcd01460bd8096809f195c91b403386de1754281869680630a6c8fb4003806201f403d804f1d2e00c497884dd00063b6497c859f0b463b1c77192f30d92055c6da400380f6013c74b803125e213740288efb1bfe053c0018edf0b4e16a42d28ec725e61b247714003809e01ec74b8033009e01ec74b80511df637fc0a78031227e0b1426e92e7090a376c76e832b0ef21bb40b9800280a301ec0278e9700624bc489f82c509ba3b842b680511dbe03bc195820700d23b72077c04f00f600c4978913f058a3b842b68e970ef21e4431f86271dc616b40fa8e5880a3169c2d485a51d8e4bcc0288ee280f700c42e58031227e194c03d407d88fa172a03dc03125e201f41f5843100f63a6c6dc80ef0c6901ee018807d07d610c4978807b1b5607d46d180ef8b5a19fa03dc03100fa0fac21892f1041601ec33f407d80624bc489f82c509ba11f403e8431085603bc6d58e9b1d4e3a542b6804d00a201ec75540ef806201f421892f1027216b40af820b01dd057e01892f10b5a18d46dc4139806201f4218826681df07d46d1407b8b5a07dc7274069890a39da028c6272326456c31f404f809e00c49788051090a36f474f80ef03e63b9c2d18e6280a300c497880510b463a3a028c03125e2162c03480511b4e465c3088db90b3a3702028c0691d121864308930b0062014497840699d1200c49788069027201ea028c59d00a104e60f782051c9d01ee1ab834d1b4e368c6dc859d050e4c046e0404f8062162c0da807b02be04e402781f11b65013e6d38db92596013a0f8c3ef027201ec6dc861308c2137421d8d10827300c40af807b25e2163426e85b125f216742d181391b66369c6e08da30b7e0994377859a82bf01ec01892f125ce07c42ce8d911b82114c0af41f18062118488e81f10875099e892913e83e300c42e5913f0b160f3434684f706b213b427281b50c5a449209cc6170c1239ec2ce8e8680f700c4230911d00f64bc42c581b50b6e4c1421d407b80f601f688e803080f713b401883cd036a162c272868d09ee0d6423085b1087618b489f91250b9501460f78e5c809f07c46d140318062013c0288db925f236ca028c04f00620144765803100f616dc0188e95036a1a2c346857f0ace003c8f38021003a04e4018820503e639cc72b82a903bd01ee8978e950b4607cc72b4051809e4be475c80511d3607cc72e92f91b1e09ec6f78047036a4b2c2c48eeb1d3600b426e81571fee1b62028d2f91d1d013e0278051006201ec7698e95040e07d403e407b85ea3702028c05100f501f6739827d1cad01ee018807c80a3013c17a820b1d45013e2d88e8f0b1e013c303805100f643ac133820b1d223a9c3028efb1bf5099e02786070b1e014403d90eb04161b64748407b8b1e181c2b584dd23990146027856b09ba47346d7804f0ad6137427284f321d61e440288d9104921e048bf8589058a371423f85470926)) (q (ReplayFast.packedGroup 6 0x68c3e447db8cf60c32114cfe9206208a47c747d383e63f0a3e3c1b903760dd495d92b906b5190e3f6864310051efe0fd81e51e811ece3d981a703461fda3d9c8030342232a0f5c14b02a63c2c78a81eb1e191e560a5815302aa3c423c3c14b02a604fc78447838d7e006a3c0c3e9092900560db8015003e06ec0968ef50261006e00d8783117a066c35c86b50f02227c40c8a8506ca44dc429878711351e0635a835f12261e0448c4791a136451a3c0ca8510c61e043c3c4610546238c48f882901f6482c2fa88848f071e0c00d478591a2068440647838ffa068445e401b80361f5a3c0d13710511df62b1855507021dee2f192ba8ef317d42ea904a8edb06dc0dd90c28037006c35f88bc8037006c35c891880371db400d88288eef06dc0da87719fa240140f48f428037244c90592310d6a4b5c298816b06ca158c00d82a50ee2144c2f5846d088600d427d8473112e1ddc1de872d0e5e427c851877f114e23ec27c88ee8eef0c5c4544771a41648c496b83650ee20ef491c92310ee70c7444747718e5e428c48086e3112d1db63b68323112d1db60cb838f0eda1dc41b283bd0e5e428c3bf88e28ee30d941de872f2146201c54287668edb0a94403829f150a21c23b3c87124a223ca3aac319064622923a5c11b09351d1e0d287de8e8b003400f81bb036a0b94171865301e51cf644f85d511351cee3f185d50fcd1cde2d084a48aeb27e423389e885170a2c2ba82848e4f09f47b045718ae2447471c46eb8022001c37546ef875a02840c546ed852a451a375c5310bde02740c646e58132003a32fc3770a2e46e432f90988db342ac750858e8d9f11e408f84b28cbf4bac34d865e8097085c02546c9842e03bc154804b850a432c025825484a314c43ce800f031d090e121825106b51b0e29786028d3701ac01b800e8d3342ac346c33d030118a602c83fe891318a424486588d1714b423992f48cf300ec42e83ed0b0e1a7a332c5c50cc701bc221400f801e42b2325c00f2011192600786488c8f003c70c4641801e4a6a31fc00f18d918f600792ae8c77003c6d6462d801e379a309c00f0c8118460078f9c8bdf003c705459b801e191a2ccc00f0ff1165e0078c508b23003c393458f801e1662202c00f080915d6007864a8ae7003c332456f801e4a0a2b3c00f21ed158600790f882ef003c0bb455b801e2f7a2a9c00f0ee510ce0079158883b003c2b34023801e008a1edd1130aae110a1abd1cf061e076a01ac03506ae08041018daa86af000c714820b1b3d0d4e86a8576850f000c74f8e3b03ce398a132c265050e2dbc2e98b74850f176c2ea8c5c84cb317c5bb85d718f900d62b78003068a1394343835309e609946d58d9f0cf619f46e482e51b8a0b3c14385a3082216ec6de857d092636bc23f803518e10a1e0018d9f1b56079c6d142658ade099400182871c520d5c21084151c5a165c7184357800613b41a6841d1fae07cc7104287850e15f42dd85a303fe07a4727428789da0d340ff81e90b22393c7eb841c84cb15bc2c7867d09ca13cc132857d09260a1c74585751b4e39bc23f8421189d0a1e001855b1b5607e46cf4265800609940db82870aa6156c6cf4287836e3a22132c00f0d161a3434c86871d62159c2d183db086615cc744843306ae0d342d1828704ca156e00181fb040a38a21edc6990d0e163c33e868d0eda178c1ab834d050e000c1a282570b3615d42ad856107b5166e6298b6d05423a222c8ce91084236aa2c7c003068a0d4c33e82e48aeb000c7358e25059e3a2a2b9c5790bc915be0018e351d3607fc6dc404d809a10548d841df83be4a5c521443380060d5c1a282551fea10ca132c0031b46367c6e08dbd04ca182c1158b688ac3154c27984e50926000c71085ef04ca2ff22adc4f309ca124c5cc85ef0aa707940fd8da2890b358c60985f51abd0fbe9848bfa87b7000c71f822b1de500d631385750ae61e543678c6f0baa00d21e9c0bd218a0cf484c426784ce396c521819715c50f3e0df8234879b003c04287b286574acc195404b801e16143254045801e0114025432b99d633cc25e89d88283288c597814115490b5e52185d71591099e1338199033e28ea133ca1b034a2b620efc1df1436068c4b541df833206744a8401786be48e2007c3ef1222005c2c7800e802f005c242890b04ce077c25c890484cf003c1f785911221098e050927c83bf15bc00b40ef842e0aa41454021875a481a00ec53502e5005e1f780171221003e00788c0802f003c3ed81a71181003e1f7891101de005c1f789110ab6003a00bc3db05ae184c308400f87de2444133862d0b3618fc1ed82ad001e0b5c00b801d0146008414d8f9e804317d4491400f8042005c007801d03be0fbc488826303322004133c3db0ac2154c31e42638c7e023c131826707b60ab41ba8021002e0f648d98a250261099e1ed83ef12220cac3e392a5098a20c2131c3cf079a18b4420884d0e721ed437882630cf6099c21c823084c70f6c15686bb108e21042fa8375144a207c047863b05ae0f3c1e982630cba20dc25784df02c61b1405680c50fde01dc1b881748caf0dd415691d28c7f0f6c15683750c7e474c40b463f87b60fbc48885610aa6061434d863d811249042f183db055a476a31dc3db07de244427e85050a021b143fd46358bc60962316c3a307b6) (ReplayFast.packedGroup 6 0xd142ff81b7036a102c0dd867b061a07ea2b2c7db0ac91ab60bd817d067a137c0c745a5853e1692321c1ed03f23c7a2aec7cd114a0c843e744dd8cce20121e0c39b216106e60dc880c877f145c8c241b9901e06e441c42878bb622e20dcc80d255a066c3ef402b80560ab41e083bf0d760a1c0dc90cc850f15542b185e5036e1fbc14341b98fde0092015c8bd0372205c01585630aba06dc0da84dd0c86114430088050cf63b2226ec02b09ba3734315c451055d06e63eb81a7121a1ad4015d1d70c5622f401584dd0fae066c0dc402b917a18ac35686b9005518ae45e862b0ffa069440b890c8c57205c48684dd23ae067c0dcc82903720aba26ec4dd0c55205e35c87830e0a00aa3cdcfeb1eba07a480d41b9836e06e4050879a84e7084413948138e1a1eac909462b837206d4044862a901f4ab496a480d90424ab4465480b86de49442ed922c900f175485347cd863a0ca43e6462b87020972309c61310051266315803d0931200e28d856121511fee3ac92c68ff307143234307860e0c0c1ad47f38abe179a3f8c5db22011fb61c28e928d1b06340c584df0d191fa60058007026116762ce912e8fcf05b42ad90948efb03140ba46c9874e085c14281d70d0e0e0c364855b02da4652364c3830d0e0e9c10b9095224e1b2235ec39b0ef9106e26c86bc8487000c121427d882a09f20a7c421029d057e20d815e82070c6c0814755852e1d52367c5350d9d1f761cf875c809f0dfc02747c98a5647223a4c0590e911f1e1cc9234845f0d9c6cc4227845e089a3e2c26b1cd91f067508da88f6716b487942fb8d060bea3c2c16725411df614b926e8b370e9c2cd46cd9fce1b32325c37d0c951dee1c98d088eab0dbc7044631858218c2372d18d0dca46f22d2c2910eaa006c3bd875505221d1c148877d06ea0dec2d2877d0fda1e0c32145a58fe6220c0d2802b110d006e1c1801b0b491dee3bd87548b4b06e40dd85a48ef71dec14c88bc8ef70dd414887738d761d1a2d2c5a50edb1a1c8ff4767875e0d6a306c3810c191d56148800d10ae0a9443847478ac615543bd474588da457239dc2b324391ab63a387b30f9d169619e86bb036e06ec0da840b0cfa1ae417286ad0c860ea40fdc5650eee06dc0da81e58b4a07940fd8f328d5b147492087f88bff1f1c00642d5862e0acc16a45658eaa1dcc44844dd8ac6155492085e285c706dc0dd848c80571ff40d087d7002b1ff40cb8829002a007e08a8160802b1ad400a401ba5724aea00ac01f0056005419487e6802b0b8c1c883b5003600ac3a2837b067a1ff40d087c10f0a1cec3ee80151baa149c32d920885c7007c01583290fd100ae48f87fd12320ed400d83630722065c26e82e300561ed226ec7fd003e24640cb84dd076a006c1b1920b00561ed448388851c9a244a015c511037606d485186951baa18cc172837b0ece00ac3fd44dd876a006c0db81bb036a20cc293883d09ba0c343b692bf102618cc90f873889bb0c7440e42e38aba159432d86750d4a48c42938832803f1ff42b1855d0aca1f140cb801f126e252c4219231241619d4458888b0bfe251432e85f520cd007e3fe87c5032e0ed400d83630f920e44171801f2462203c41e82a521921cd200fc7fd076a006c3e281970f920e4400f82e38a220d8c0dc81bb036a0dec17282e30c66031434a84dd0f5a0a4436a922104a9007e1c88363076a007c1de86ad24160a9441e401f8e5a1cbc84f90a31baa007c27c886b0e6a24c23e4c511076a006c1b181bb036a2124918920b25ae22344a4829d228e1374397863321460b9439a837b10f51f163fe81a10fad1f060d081970f8a14c40c747858f9206843f8473b8e761e140d085d5100d007e00f88548e8f1ecc3a387c08ff3158c2aa83850bce1a7a065c2b301951fb60db81b9075a1fb23bcc5230d4d1cf634182110bea0bea0c1c51d03051ab6356884f11060a8c44446ad8d5a215c14e88708d5b0a5414b88ce801b0034356833d036e06ec0da82e50cfa102a356c00d07420e7c1d283a30d761fe435688771296227c42188b11116148c1b3816705660f744a246ad8d7600341d083a50746158c2ae85550d5a179439e880f107a212440982970ef11cf600687f907420e94292873d10f6214c427887106d61ce43da90a30ff71dfc42f473d8ac6155435d85e50aba003435687f907420e943fd88a110fe1cf486c889a8ff7059c00683a1073e0e941c487fb06de1a044598949111a0acc0198801842245223fdc5630aaa17942ae800d0d5a0e841cf87fb115e007c86c88808ff714940b3800d07422214159836f07ba244a3fcc6bb0f0600341d0839f074a0e8c2b1855d0aaa15944378943107222b44438899127e059c29582b306d60f7449d46f38de6483a3fbc52b07b90036006834507851fbe015887710e2174c42f47e388da17aa006c6bb001900ae01589450bae23da015c5db0baa23ca00fc8b10baa22ba006c7bf036e06e40dd81b5001a00ac1ad400d86ee0dcc0db81bb036a102c3c186b70cf60c34006816101fa007c42987f110aa21bc43d819906320acc40787290bba21aa00fc1b7036a1f8c2ea889b003e22ba3f1c1b7036a227c458801f837e0c642d2400d801a007c07887e30f2a1cea3dfc5630aaa06dc0da85e525b913de27b87bf201e07a47a847ed81420a123f1c7f110de))) (q (q (ReplayFast.packedGroup 6 0x1d3c22c80771069035e199853b0a7e20ac28184570ba6173c3e7816701ae120c421816701ae172c40d803b01060cc4410882e8663140c19886950c661b8c939889c890721a443e8811097215ac43643338a7614fc415850308ae174c3e78681078a0f2c1e4885b00ee11643a787510e4a0ccc34a863321da120a421c92d109612e437189391086228a241c3c510b2037c6fe848309b221a242cc859124d216e29d853f1056140c22b85d3106b46ac41a88598dc6227241ad253124d166e1d8859a9057140c22b85d30f9e0f141e487ab0ea2116403b92532356249c281889d105603140bd838110e5206e92985cb2356059c281883510b2204440d838124be20aa42cc4b9076249e44994835a4a621a4417838104ba463c0bd821901ba156a415c3c5079618e43718487a296121a3fec8fd0d6e22ea0bfc959003503ae075817e8f7f242425c890282ff242441584b9097e148c281853f0f7e1ff441a40d7a1f605fc92980d71021215e475882710ab05fc92980d7867e0cf4042807f01ad1ff647287cf0fb621cc95289268f7f0b743fe87bf08ad20d646188bb21f61f3c42c482b897e1f6222bc3c507960f2422b87510f560ccc34b4783906a12e44174757918e12e446140eb81d6148c281868107960f243ab817f1c020cf41ae863324f21e0c34a475781d6240c35687568f071e8c392816710551d5e29185030a7e1e0c3ab883d81be0aec8d5815b02320f323abc5230a061a041e583c90eae1c943d186e31126067c40d4757878a0f2c0b3881b0dc618e43d48757090e03140b147838d020f2c1e48377257a1e0c84f872502ce20fc932873910291e0e1e283c90e9e1e8c371889508ae174c44e4489833e1ab441740eb8fb2132426280eb12050f86262890281d70674075883d105503ae347885501b6069c45a40db8a6a1984239851b02d2036c8549099092a05f4327833d068a0f84244818f00de06ea06dc53508e6036c07584a90e8206ec00d83f90f0512a629a84730a3605a40c690ab0d3206ec1a684a890ab069c411485384220f023e7c5db0f9d213e1c0923a908f14d4412818d108e1a62426c1a71185212635d891a8d5b045493c927b068e0cf442486ad2132021427080c31049212606e80d310490f6629a83d9074643741798599031d211e03f81ba8fb7119c3ed4843822a037c0ae4841a4a20a5491e483d8a6a163a41cc479023e03648d74837821a045c1e640d781ae20942ad818a90070bcc0699285100620a4490865d11551a36412868c90671adc425483189fe1404475482da5be1a5a412c09d104920a693e881d104b026400d48218ab6463a40fc81d0752146c0c590ab023a13ac1e68747101d207604e92769033029451248178a6e163a407c1b7233d163e1bb83a30b1d20361c2851d0cf2060c01f834b07da160c3f648098f66243a401d18f21ba0bcc2cc91bc8ffb23ac16e87d48f9f0f141e4850d245e49423d9c7cf0f6623923f7c03509f51f9e1fe83ff0a9a001c1f4466ba30612c433582ec8f671ecc48a47db878a0f243ed47b38d721eca3efc2fb0e0d1ece48d87b3078a0f242e9850d06ca1dfc3d5875108ae119446a47b38f6611b48ae86b5122a1f7c3e783cb079213f428b85151242149c47287ff1236174c0b289728fbf1f3c3a285171212007c3ec81a10ffd1f6e1b2850d0ba648bc3bf47b38f6620aa38ec2b90e3917be15485ee8f671ae435f87b3033622fa3ebc5170a891ece35f87b3117d1f3e35f88be8f9b1adc45f47b38d6a1ecc0cb891b0d02059c1e583c90f9e1f944048705113a1f342848a3c8f9b1f340b147cf832e246c0b383cb07921ffc54288650baa25cc28688e48f9b249c07088088f7f174c49346738ce612d23d9c52b12411e362e98dd48f0714d492245478572151a3bbc3c907961c823b9c6210f1a2a62201c05908051a7e28a869e8e8f0f348e280748dd7034c1e646e58a6215740c746d986c24b6a364c5230a4a2d2a1e9c16907a613ea251c4a3093e3ee234dc21d00e9197e00d80f101ee020c943464b807a4622324c5090c830c64924463b868e433a0f6cf5503da3cda316c0a10511184e3c4878b213e428c76b46119f72127c7df400d801a184a2ffc00d100517be00686c88b4b00343f3459b801a1b922ccc00d0d35164600686ea84a30034128458f801a1b622b9c00d0cbd0f3600683cc801f0034007456f801a192a2b3c00d0c91159600686408ac7003431d4561801a18b22aec00d0c21156e00685ee8aab00343d94553801a166a20ec00d0b310b8e0068590850f00342c741fb801a15ca0ddc00d0add06e60068566836f00342b041b5801a156a015c00d0aa5008e006841c80370034011401584860732006c01b002a00ac0db81bb036a0c34171855d001a1aec1ba8746836b00ac0db81b5081619f400a92bf0f060b8c0fd855d075206e20fdc02b067a1dcc006401b805606dc0da867b0815005600d81fb05c60a1c1bf837d0ffa005419e83b5005606dc0da840b037619ec18681a51c290b8e00d85a500561dda143c1fb067a006c1da802b036e06d420581bb0ac907ee00d85a5005606dc0da840b03761ddc40b867d06460c741728899111e0b8c0cf8818803700ac2b1855503f622f400692bb0036178a0fdc33d00560d142ff81fb06fe23441bd8857050e1efa0fdc33d0056) (ReplayFast.packedGroup 6 0x67c4bb487b995e35ac63380cb1aad21e6671846719a121c62e9921290730a544ca46f384221bca3a0c5d710e10f4e2eb849081b7036c0cf81a712ee036c0d389a101b6069c4f480db034e1d041e9884d0a6a27ec41c84a9013a0264143880f067a021443bc1bb031d20e63289281107221064e18317136520e623c89c3136627cc4c7863905660e04044925f22850f4e29a868707a51d0606d86ed834e06944ae4677892225922ffc3610dd913ee29a847309521d0404e80a7101d11e61b2884083e30dbc14b80fa81b719dc43b847913a6036c94086511071036e29a816908e6146c06d803509f612a404c809d07b607c42ff44a98a3614d425480850d3120e66728cdd1906032c62246518a6a20e4328808500fe20940dd818c8ca314d441c88730d1a06ec412865088f311e433bc9d3033a2c7a23cc6870a6a21dc1e9c51d21ba4a1403f884703760f4c23c86650fda19dc259487793a621d60d18a888de70db40b282b30de521ce1be80e902f521c614b861e90df067458e486d97a2174c5e947eb8bea338a328d0ab06921fac34c422188ee194401141d1888208820c1c1d1007a00e40c1486ba2e638f2401d0f123d11a7608781190116447c40145df8d3a177c8fe46739b1e38f408d867290d315e48aa421ba332086a433c5331c89180610c80748437086c30044b183c612c2432c25b0936178a431c9bb033a2c12430c5a725e9217e03e847f0902217c77d8fed1ea207cc807485f9e1e3e9c0f98fa28697058c1a5843890bb000442e8f5703d2405242ec1ff1e71216e42d885d10be079c79a847f1e81217e797847f1e4921760ff81f31f9e11fc7e3485b9fc6216c0f48f5290b7407423f901090b33f0425748578a9a472a0a2c1451e311c060b6870090a347e412c47818c9e1e02426c5030a0227ba2dbc5b70875212e270866d21b612ba24dc25b0b0a0952094c1d70252126a041c01b010601d2424cd8f0b46372c8d04845a1e219ec2d190ff0969210e1b58369152120fe214841f1ec520d61b880fa8d9b0f942c386cc906717342b3483188e612bc02e918a905f12cc25781191ff519ae08a85350cd520ae0b68efe904f00fc07c421b8436096a3b3c689042e1d9a411c6590cfd206e88e857d1d91205e2a683ec902b096c12c803d086520462dc83ec858715342a8854f058644f23fec05521f91d7e3af87fd0c0117262e4880980e6110a336c4e123d516561a7866c85cf19dc173415f964e057c2ca90688f870e441cd87c2900710cc03a47ff8ffe273418b89bc8b6f16dc2dc80228fff0c7c1928c408fab1f5463547fd8586383a3f9c5f51a651fae27180748fcb440c81390d68fb70c740ea90108fa3046c8f6408b82321f42041c08301151f6666c8cd30dc6310a3eaccb31ab6032c6b747d1821e006a3e7c10f01a605723e6d2910c2d1f2e30b89f88f7f17b426e40cb8636032a3d9d0dd0d811e4630b829d06be0c5c3c84783853617d49198616817702ec84987ed0aa21fca07bc013000e03da3bbca0d098a35d210ac2150211115e22b82848117022c00d47638566453a3abc34b08791d469218caa8c5f0e04317474fa2f61d4a391c5f5078116ae2d582c289af185c86a86e2800b001426b423d847a091c1ad45ab8ab2157c30088048adb174c2ea8ba68a97142490940d781ae1d8a26bc0d70a95001606b80048387142431c81c285831e7c363878e845f428c3409213228a135c1174243a196095402582c1048514f615c8e108a77348c0ed805b2365132630c92cd0fb912b639a90b90db1126603c8f8280d7145c8dc9099006e01aa244d23d0efd01ae1d486e500d61e72181c30308af02fc02d813087f307248268498854f0a9c8ab43cb86ca0a7407d426d8e321c441c5829903aa09b21e3c5ab078d0f261c1913881af035c40481a5117e21241fc845701ae20240d187d90d020e8c06b88090a0a05941e583c924f2116448a84890e461eec3d687350cae21f439c8850891320242908523127111661d182ab0dde4994050826302220d04780445781ae20240d281990a0a05941e583c91046212c41f86830a4649b439187b50f5a1ce440a91350d76204439a884487f3035c40481a50f990f86329856c878f43d4256805903250cce03c925481d715740c540d78f66243c3ff80d7123603ac19983e10fb10cce0758333078e1aec3ab43c7a1ba0f1617989590dd50cce07583c50f7e0bcc86e86ad0dd60ccc24443c587f2148c34180eb078a0f2c1e383c908ae437403b8831101a3ab43bb87250a7e067c3da874f08b21e0c22a880311e1115e86e80770a7a14fc0cf85230d060f141e583c70792203475687770e4a1ed43a7845508b2196c754882687f3248406b86b112350cce26183f904610cc61e690dc81d7035c48d80eb249e1f62075c6bb070a146c25f81a7033a4a148b088c7108e208a06bc0eb01ae0cc41998457098a1adc496433386620ccc3e887e50fb61f52241c31709990cce262884c86631a3c199833108af1adc3f54331899212fc0ce8833102e0cc2199c68f0a7e0ccc26484bf034e067445a88c701b6208a199d2a50f961f3c3ea433191be036c49c40d781d6035c19882dd11760cc423e80d7033e215a198c0d70ffa067c47e882711d615ac25c88f081af14fc29d85030d020f141e583c908ae174c41580d70e4a)) (q (ReplayFast.packedGroup 6 0x27da47dc5d706c24a8a41cc8fb1072276a47dc29d052e262a3c2c5d70f0921de47485fe8a6b14d443b4259836a09623eec0c50fb923c647883fc91f30df43b280d90edb0f340c0445788ae1db247bc5cb04b923d683984211eed1a7e2f0869e91e70bb405a48f18c5223b2393c2f50e4d23be7a584212079053e0a7907691db169c8818288918b10f42d08434917f17d44fe455d873615723b3c5790bc6155c3a1464782d20e043b3463d8a1a21c2173cc0b181a00cc5b0422386fa1a241d885370056463c75091bd10761fa4323863d0ac2088c173880487b322fc0818689098a036c43783b10a6e23248c791bd1d421fa4098859b0182069c35b83d90a361f042e49179100922fe081886f1192069c26280db050e1adc1ecc3d919a922ee8c7881d237a04741e6887390e62092437c4c51176069c43748bb8d6e040a40fc5d5006645ec1e745a98cd2201423585a9057205ac1d5868925d1040e2628d37098a040c06d81a7103d22ce14388bb0ddd040e35d84c501b6069c081881f897e33521ecc4bd19a5040e26280db07b222fc40f81031a5e34d446e88b309f23272081cd431946040c62e8661097a34f245fc4c51a6a231426283d9103e234c45f88b30c2e3012459c7b5214622ca475c0db1a5d23162628d32903f068c55043d9833a131406d83d9165a207c586810315fe198425e8b2a903f0ddc5998b3111a62b6c01987a3213e185c4628aee8abb17d48474287903a207c04c8287101e06dc19f8085079a157460148e780161d7a262c1a70989239605290dc80570e04044802a8e834adc51b44c581b613143a048e3a5be35ea262c6b7098900ae8c791bd0fd200ac0bd488b81120e048c792a50fd2222a262c1a70989171e28e868706fa171a46fc3ad118523560508173103a1bbc26f84eb023a1d1c2b748d185720ea40b5876d04320dec70788d08b8f19342e392c08feb03142a347dd86be0a7c0df912b06720b422e3c7f50b8e442c6df45478c9a151a096c6190fba016c096486380b644a2262c4c501b612fc6b144c5898a036c3a0c4bf19bd0f3e15083ce898b12fc06d88c911aa0674262837724ca23744318467090a237c3da87b921461b4c5d892510e82238635d8c2891bf185c60948dd8746236e15683f690c732bc6af81030972355c3308c66898b12fc06d886306ee13149328af4898b119c30b85f50f721b4c3a08ae1098a4a945a14863995e2d3c08188630cc212e45a348d5897e235246bc6bb1831235606d88c911a6067446a88bf103a200c46b8603090a1aec2f481551406174c83148d7897e357a46ac8d3167a12fc23383770a462b842eb874d118a2bd245fc2ab014222fa469c377111d23463268e0d222207ec2ae8f96919312fc46448cfa13e2302466c4f917c1232e35d8ab49193036c0d18aae918f0aac1d18217118523161558a24917f0ea445f818a918702847cd86ee918313e453c48bf903a047445ec3cd015922ee942916f05e522e62908d62916f0e441c78b34916b06fc15085d51fb522ce0198ba280970aa407781b507061ec402548b18bae33f2076c52319cd036e076853502e6036a076c8b101da25da458c19f01da274c06d83a101da0aac1fb889e915f2124456c2a1037e3f6a455c19f13a5197e57285db16b118365db85d31769126e1d3915085c70e0404482a92196178c1c082170112126a121c3a702d20e0410b808905520b8c306824302f6000c01e809f0e02197a076c1a7033a03b243dc09b013e006a121c3a702d20e0410b80890552090c077484b9472494454040ed963e036c1d082ab07ee03b2401c37725c245841e640ed8346067451440db81b61adc07643d987b225d40cc895a87b3068c0ce8a2683e30e4c1ec40ed81da27a40d181f101b614d40768aa10b1e131469643d983aa4a7a0f8c1f101da27a20f8c0ed033a2ca2076c0ed01b607c44d08535034629542c784c5182107c60f880ed134107c60ce8af101db03b44fe80ed03e2200c92083d908ce185c2fa87b90da61d044c7480387b203b4233852313f61f562e9803087b327e4076c0db03e203b440185350b1e4a041ec86510fa9200e1d18535031e047c2c792811d420f6432883cd0c0621ec87285f509c2054c26288031e7e075465440ed81da06745a0432d853639fa076c8ab0a4606740f880db115a119c30b85f50f6e1ee438d86d30e82131409f8155065a2b9c56f929301da0dac56b432d87360ddc15686c501124a9451284df25da2d24588884b2526196c19648ad833a2cf20f8c0db03e222ae35d80da83e307c44fe8523115327e44fd895d114b0dc494941f18d7622940d18657156e2acc55a8a4108ce17d40f848a786d64a4a452c19d0346228e5188a351466119c2e98523006122860df880a913f06644ae489d8bae486a44dc5db1b1922662338ab2912f0ddc044860d24964bb244ac39b0d064a32449c6bb202d22461ba888f855a2892446c07725c1222e8b7817a9113148c5a0488796b24944572488586e20dac50f4883932a494450a48498ba6175c4cb48458ba6175c57345858ba6175c5c144b1896212ba219c8491089020e219808284db0c7413640158b0a00522cac37b0b2909ce14b82728dcb0ea4372484386be210a113c681044d1f1634187c480630e6c0184881811e0f0243fc38d07220e3c57e487d834e) (ReplayFast.packedGroup 6 0xdfe04488250d1a0444041433981ba05f2198d09b002d0b5e1b2929285a30204138c08b02c102ce295839b020e19743498bff0f720ce4914404f837e3f72025cce1076e04946b280b3009e1a840258b3b24822122027c0b3248209c44248ab10646013c6e388d118c9013e1b1850f02ca1a0c57b88fd160645cc2a3804f169a03145a28e4d0a4e11c43da86f10e4205d4223844d092109c6152924107220b445588363077a1cb484f8b3b05ae32b460a87190e22427c2fa873903aa0bec28f82710672023c17e80fd03190b5e3b7851f0e723052168c2a507221a0c0b3852b032e296c2fa8c550f6a1ee43de87130da61b5c45483bd0c9a0cbc6f9826f03aa29fc8b9804f05722b0455d8e0d0a0e11c41f6872105a2113422284491f1a414c055902a85a317d430e81f71ea508d61c88732816735941c880b3054a0b5c1688e41046a0ef46e3868704c62b8c2eb8017004a0dfc58142359c820a94396872f213e0cc411a83511c0a3574656865d249908d687386f115c628bc2eb80790a1e0f3c11a8175160606f4062864d05d10cc687386f104c62b8c51785d700f2143c1e781750fea2c0a168c2a521ba0bcc26a80d3066201dc06282d122660f0421f81110ddd10fe571870b16050b5e16b884886ff0dfc32682b90936367475f8dba85af0a941c890dd09aa01dc168913305ae1b6421f83bc85af1cbc8738bb305ae31921e0cb81078223a436c43c1970230fc16bc5d7079d0b462e090dc816702cc24c839121ba0bcc26a928501a601dc16886ad105244cc3c28e050eae0d7c41b42d195ee2b8c58183610bae005c474924681670abc15281850a56065c1688e4114b6099c16b85f509220844951846101660f02168c52b0722437417984d500ee03143ab835f0b8244cc2cb88ff05661cb4397909f0e2a315416881bf16cd126624c8c151c822ac46568bb30bea0a743ef449989321dbc93e851f011e237c60a44999c820e4457b8ae3145e0a742fa85d7042201e424c92a30e0e149c3888b4d04de074c3a547df84221f7c24cc5d70931237e14e85f5078208445d9483791fe1cb484f84f91ab91e165c08be516260d842eb86ad1c0a4a8a3abcb7311f62f6a2cbcb8117ca1e1461f443f86be2dca202c64b02c50ede1db8ce0838f0e0c10b825721960ebc3448df7038e10142fd85f90b2e139c2b3415da4a6038441b815c876f049421f83b70eae35942e98d668eaf1d5c6b4477f84c6237a3abcd650efe11443ab8b3a92073fc421c48a9871e065c00b8a6a8eff1d5c152877f06ca143445489c51b8e48fa47ec31d16251dfe1528c2f16aa0e348de918f1bd2023c07e88fd198209b439689028eaf0e3c0c282a51ace0d94286923f032e1d5c89984d924d11d5e1b282a5156219a43bf87ab0da61b141c0808909be05ec1d585ed01f6187423084650b6208c43ab867e920b143491f4903a28e005c1b18c7909b22b2a1d5c3ab23e922a66f48b3a876f10fc1db86c090270c7491f43b79aca0edc2288b3b087e2f241c7881311522f2c5c083650a1a484c152831d219122a61c788a8920302ac00048a986c222a43978dc70db123f618e8cc090270e3c092843f1792065c6b3850d24261ebc36b801718ca2ac41dcc2b91df90ede1db89c5087e2f241dc8b67185e2f941b0850d24261ebc36b831d11fd0ee61db8125087e2f241dc8d6717660a741b2850d24261ebc36b91470f561c3492a807700f20c7461f91ab14fd0ee614e835f0772143490987af0dae47848a343b986be0a744e28bcb1982084418b88ff0e5e439c0df912a876f04946f4843f17920edc0b8850f04ce065c03c8af716aa204c7c143b7887e2f242f481250cd20abc152903107720edc19188fd0a1a484c3d187ab0e1a24041528bb320623a0473e83ab04221d5408482b1061a0c3c08b912904024122480ca5b257a2f6a47fc6d9077a0a745b348fd959631e48d58837096d22a6851877f1acd012e37783ad0142042c088804a90ef2cec424c197156117461d5875d1f2e373c35745c1906e058221fc6b11ad1035606a80e30035084e21f85f10ba2084c2e041b3971e01e454641b1836206cc0844125824a1afc4fb41d78bb6075c92847e19d3a4942351c5db24a201e40ebc7e10f5504964f489d313f2075c4fb8849241623f44d08849115222fc1c6829d150a1ae44e189fd10ee0494047895d06c627ec3c687a30f5e427c38886d70d4609c417b9146824b46a4092811f036a0a74542895d13f60d8c46c8461015d21de35c8a8510ed22a654292810d7221de4fe89f50a4e22a2424ca851d1a25720ebc9f913a627a44fb81d710ee1a3c2f488fd131e482c42483650efe1eac38685d32416145c30189a1071a11e445f8eef11fd23f635a89f6909326841b2877f0f561c342e988491f0521de35c89fa90e31c448de808f22ed212603c895c8aef21dc92a41d783ae27a2199c5f508a5075e4fc89d303ae240c4bb41d791fa27dc199884912ee263c28688710f46427c2bb865b0722145c3d786d70db226840eb831d1385075e0eb80171365075e1d388f903ae1d72424c6b513f90cce41c89f913a61a3c424850d071a0d9443887ab0f5e1c3436b914706661a3c4248517120225da199c3331207065c4ae433392d60ccc4a7490182ce263c47fd2550eaa01dc113818106fa26ca47ec9fb0d72))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ee0fd82c7060a490421142d987b20b62182c2c7060a069492082bb21660f4e55784b915590c1692081a50a460f6406d895b12ca258423384910b9e12e428c895e858f0b1c26a842303e213540d28a4105760d8426542d9834a25a2163c2c7034a0f6406d848d12d10b1e0d285230c9a0f6406d82c70b8e1fb486e85cf00ee0b641b092a31f0628246578e990e0d0b66291898d132a119c24842c78a46256c4a8896508ce0f4a0fdc2c7034a0b640618ab7060a07ec15d83650186132e557825d14f10b660d281a705b225a4328848d8cc2283422ac4b914090b660d389fb06ca148c0d389e9252627e2163c1a505b2030c1638ab68847069455b42c785b2069416380c314810b1e16c80c31f960aec1088295018606941c68aaf08461ee4389825d14f20ae4163927c884711542c688c0860b030c55a42d9834e1bb433082cb81b627d425c89f2818742dc8d5808500fe030a15dc2bb01c60b2608a815a858f387c246425d85320c7411a41fb86f605ac1d482b90b12383470781fa849b19a42e84247a2fa00dc056400d8a66364c33385fb10620032120c52b020e197418042338a221a041b38079046649443d187ad02121b5416542338bb601e480f9250845f0ddc85f42278a7a3f442d891df1b4107de772823283c71b8c31c80cd05b105361b482110e6a06fc2ea922c824f1c343d58734821b04348dd4123842217543408123058e089c2cb41238d02498c1649065046502fe117872e809702fc02582ad1765012e02580f0817f012c03682250bd22f2407882ab017e048c63c8c5b17b631dc63d836f0aba4942091c2ab00da08945e485e9052206fc71b8fe9064e0c6409282030cfa40041648123024e044e0898160824f0d9c0a68127165e30246a487f71a9905366c58d8916aa1fdc6174127901618e49288211183e1eac61682dd0e1a4a5452d412399822f944148ca0817f072c8b591c1017d03c603686c0817f47c48ef90911efe07dc812405180da359a005c00b000e04d2025c051231e01b402582ad08a217a45e491bd017e47c47eb92dc817f07d41018dcb0a9a072a025c05111021dfc8c78537076201b431582a9017e3a146e581e30856012c093812301e244fc93f859c81e30ec433d9175061a0cfc12e404b80da014405f842b231e18ac0f182a90a6e0ec47428dcb00961fd4440816b0d5603c412388e7231103c6036804b076205ac96e885d1ca2090424e86cf01e20e043af40f1826e05343a5870b01e203d401f81d51cd211f48088fc500c6132c87086e6848304dc44587e922fa05363a5870b03aa39a40a68fa483c70ec40b58689049a09042bc835b0bc60c142e18804817f014431582a9231e02fc091842303c61dd4402442380a2463c025862b017e048c09387f511020ec40b586891d9244fc11e8305100a46fc21184371a1d02fe154918f076205ac3448dd91d9208f405f83050b55220605491bc8c5718ac028c6b700a107d6468888103ea082c79e4881a04207cc7bd42039102080c0ff82011ef5080e7ad820320c122067f48ffd04163caa028c04b0fea01440368881055217a45e488489103012c09b82af0112025a41fc881107e23d2440c419084a109c7b2405180961fd4028806d11be220447285d310912396597819b19ad237e67c819b16a523468308f5b03ee4062459cf7708263db2454c03f07d1220667d819b16a921260a98f5a906f054c7bd48298422202a3c2cae3037e2c0a125c0091cc90146036878500a215e42f185c31052012c09b824a9053012c3fa8795026e03d407b86c502a604fc26f8f1b075643f2028c06d0f0a215c0258137049601423fac3270652312a125d2a5012d01461548137049a092c89680f700a1092e1258ec88fbf0d9419289048f0b01b42f4477f814a46f23abc757054a0a64616475797e60a6c67c406d8d7601b2390c00701e1126e7f388f680db3384390806d09351d2e0d08a5a8e67045c08681b484df0a7413747218d76012a059c29b03aa02ca2b1c05b02c10aee93d82bb1049030e2ad84e109be063c0c68347013a20942b180c280db490403641f1a4fa044c40e809902b1034685781f081234b4c048409391da444a048c08d03720342002c09301220012385c1a114fd1c068bf80ac8d271dec8578c54827b1a4c0a8813d1e391a4e7ae813b1f791a3693f805d086919ae1b68d188b2f0a5c92d404f8542013a28ec51d1ad115de0ea8c148a8f36fc14740eb875203aa29ed02f23e23f4228ec5f5182901b635d806c8a1f004c0038ef880db01b4670444f8a5646720c5c40700c901b66988d6517660ed4025836105461ac403691a30316113c28781a114fe0c7c1de82350e5a2b0439e801d14b5143e0d08acc889f0ed497b418b80da1ac415185d706c20ed4025850f1ad2113c00e8cad03163572227d0dd00ee32b460a831f0931062e18f823480db0ed4025849b0546175c1da804b026e1a1c1c2850f07520a1c2e388b3101a43bc17990dd023a1c040c5806d11ca029c227813b1f69143e1da804b03362cea24dc1a1156112661b0857683070e1428e9259030511261d4853c857b19ac93d428b868e0d3c15e828a888f1c54223415981aa0562223c72f0bfd11161548217083510fe1b28317045e4b121dbc76f24fa147c440404b9a620edc350804b0d810f0615482170efd) (ReplayFast.packedGroup 6 0x119c599436d833a069c32b42f580164b4c886808c85c3038c0b141a7858a069c92b80b2841f0bd410741a7858a135495e82c524ae0b840d384c5033a1adc6f2836d167a148401987a3213e1ce425c8b4a86db1a3c0ce8a1b06da2b6a29ec36f100d131616284c509ab495c08144c58d6e067416292570d76069c5738b5916ba0e6c2c68b32833b06740cf84c513a64af40cf81991512131635b819f033a13544e9853d0cc21354262819f0c560ee441e87f51716334c6778c850fc233a23fac53d09aa20f40cf87d58972337a315c661033e33c441e84b919ed14f60cf81991512135616283730a7a4af426a453da4ca02ca26ac2c524ae069c26281990c562ada262c19f033a1aec29e84d50cc2274406d89d50972131229ec6bb033e14f23e8c887166117ee5e1856d178911de4368bac883b2d1c25c8b4e844311dc3338d930bf617e420e822121be19fa3bec66f0fa11dee25c8b368ef300ec68e45ad8eb216b40f0405580aa428216fc5251111097e16f825e8eef336c27c8c808e4f212c53b46e9897e1dda348c979097225ea2d6c5ad0969178e78d82091f750bd600182e484fb1414280895a84f71c9c17a827d04f5171e29188b88b7b428c2de4469a44a36720afc15f08d227e22dec5e313f51576154821706f616f21e3c05d078d02ce17084490206157435d85c703321adc437869112d225942fa8e4d0f6a428c4b3803312a2224405989548d23157435b886f0a42127435d86610a7e12e450184bf13d61f5450046758ac205ea2e3c86f12fe1adc4c18e4d0f6a428c2e3894f12ea1e3435d89808b8f198425c89788abb21bc455886f10fa25c22a8c5510a9a19d2240cb4700662b7a23fc9d10b8e27720d1c1a3033a06644b041a392f6068c51642e18472040c59c819d033227d495e8aae8473157422481030ef2036c1b98239033220f435b86bb0ef6223c15683c3068e0d24706922b1d6e2acc06d886b107a0664292850108ce0b843ea8ab485c32afc5698a830ba6075414d9007200a120423f8fa3201e1a4417086e88ef708e435b86bb01b620f40cc85010ef508e659e80db0d7608e41b982ad07860e9441e88a308ce1df41b8829b0e9603ea3bec6bb167d08e635d80db107a0dcc35b87f506da08e41c9839b22e62c621b6cae515ce2ba41b887cc84730594280821100f20db4402888716b21eb434086d50efa08e2402c58d0e9e2d723fbc70d0cd508e6928836f0bb608e23faca1b146a28c41cd858c8ef31574224877901b606641b986b7107a2a9c55585f518aa1ed485186bb155200cc51f888f055a29dc14d81d510d6180c806477b95662ad455b833314811de62ae84490206036c1b98b310d6e2cd430b87b521461aec599803315b6223c15684d9161a0f0c51381d5068e0d2485a829b10d648ac7068b2b1d6e3b0a068c39b01a21de2368c6d100651d2e3a58b408ebf16640b0474f84220a5c3a780328e9717d459e42398f461eac084870d056237b411c44c5898a275a258d0f109611c2e108829324c1195e32b8b1e8dcf140c2828a328b57141427f8a2a8abb15740818b39033e337a2aec1030aba067c2d58657834a28a22d5c83d01b515760818b1f01b620f429ec19915110cce2ea836f06651236955829d052a2b92224cbd9034f069c0818af103324af452a43b78d762daa1abc6bb14bd069e2468103034e26740cf896c834f069c5f6430b86ae0c2a0fdca3705462972081c1fb02060edc5ec80c308920aec5f683a30d6e1aec84e82ad14aa304c60b8b6317c230649118c1a876f07ec08183b7091b1adc2ae43b7933a13145f54103891a040c63585ab0cae040c29e8c6716e217d430b829704221ee41db87130ef630f229ec1030a7916ae08181fb1889123608181fb0d6e3112111c3a307ed040e081848d04450f1e1e391bf1009088e08181fb0d6e274c35b85ab044621d22d5c6b70ca221d2081c1fb020616ac37383a3213a0ab42ee8de51ac612e46ad46e78736148c1d1909d08920ab42ee80c30d76379438586a50dce1ee438984b90ebe1d2a0acd1b3013202740ac475f9aae1dec5d7470b81860e8c84e82ad0d761124385865d14f22dec65786bd19611d2e65c8a7b16fa1af465d470b8d760e8c84e82ad0bba030c373c62b1abe2ec435e8d608b5742cc2d586cf897233722e8c39b151e28ec543858d852e16322d5c2bb19bd040e0fd85ab02062adc2e8810307460dcc35d83c3055a18ae1cd8ab5156629042fa85d506de423c01941038ba2040c4fe81030d7627ec1d188db0f961ed485185e393d249444c745d18206274a2e3c98b0736276c41c858c8b87185c55945ab83f616ac0d186bb13a516ae0fd81a313fa274c1d1837313f60f0c4fc82ad0d7a263a2c4d28119bd12fe25f845483f707ec5ec81fb0b1216ac0d2918f02160ec429b8ea10ad6299c63183cd24a612e463045ab8b1207ec0d28c5718d6299c1c6837f16e2319c14a858c8b3b0d9407d437f909e1b1431780d309c60dfa2c6c5230bea175c935458983f6069c4d9453d820626ca28cc09d224107ee0fd853d01861462246c3b10a6e123229ec53d034a157411188c912a5157608189a08a7b0aec06d4519834a2952265c89915410c162918ab683f707ec29b83b1060a12368de8ea10132108e06a8162860b036c37682239176088a163c52113e9)) (q (ReplayFast.packedGroup 6 0x6740898235193a0a56081836b17c24a4c6574235970a329c5f480790e9e331a119c111033a05dc347885502262a0c39388cf0f45069e0d3821f84c6067422c81a51905069e0ce823502ed06760bb801f022206740d3810310aa2abc10f852306d608cc5d38b6525262f0a119c3970a460594081836b056608cc92887a3213e12143534233980e0f746a1421f82ca2f1c6a382331855069e0ce817710aa0d5c0d28294833b04440ce810306d6140c0d384f90f6a428c34b839705661a3c10f92510c19087e088868102060dac0bb88552146087c0b286cb0d1e0b9c1088ba2843f087c92891d51489087e51f8033154d069e0ce811102ee215455b8d37177201e46b6874f1835067617f819d08b2339a0cec2ef02221a3c0bb8855076a0d940ce8103034e13e410f87b50f7a069485186d706720a643a043398c7628fa0d3c317034a2924555847914c106760bb81110a06215403482ff034a0e2c1b2868f14e229245558ad1113a0c5c151923e8223044408981a706720d440ce84db06da165c1db419d834a06721a8c113003e2dfa0cec1a702ee0d44089885508ba067219cc1131965069e089811116f604440d38339022606941b684db0b12165e1cd858d198a1aec644458997ce1aec5ee44db99021aec652436d82261164641433982ee044c42a8a3906722a0435d8a72867305dc42a83b5046a040c089836d149908d642a826314f1069e088817710aa044c6648a830d761772088c111034e08d419c86bb003e2e3211ac1a502ee215452041a7822208d4291835105660e5c0bb8367034e05940d28295076e0f7444a87b50d4a196c8a686ed0d7633d21dbc01f11c22fc214ac01d08b2337a0d3c11102ee21540d382950d76007c54541a7822208d41a8817710aa0c5c22e83b70bfe069c396445d90aa0d5a1dbc855003e29621abc01d155d0d46081801d0b1108d60888235003e2f1a11ac177022208d41a885c6846b215400f8ac6822305dc42a811104c2040c1ab8235076e06945c486bb176d0ede52386bb14760e4e1af8299043d08d60bb885502220e4c130810305660d5c27c87b50d0648040b28367046a232c2e84357977205dc42a811106ae0d46130810306ce0acc1c981a506a214140b28cdb19fe01e42eb84670cd6165c38784db08b90d5e42a8ab68223171c17f8111146e0edc0d28b5e8223171c17f811106ae171c0d282ff11ae2fb21abc36706ae1c2c52742ff82220acc27c87b70e3619741cb86ef01fa0c6417f411180d2040c088845914ce069462245c782ee171c61b86bb249e2fdc0d28a608b8f044455b84590b8d0db653c8165093a06941b645dd834a32322e3c1a519cd0ce65e285dd17250a5654885dd158909ce1af821e82ef05dc139918f021646f441280dd02c509ce0bb86ad04e62ebc6a9817704e6171c19c811102060d9c14a8d5b0c5a19343d1462d873618b42c692511af518b69548d3f006620b214ac29504e61aec66e45c782223042139c29502ee044408186ad0b8e12e431686911ac61bb437187a3213e09ca376c6ed1a891a4635686bb19bd0a560bb86f3175e0ce408881030d5a0a5465a8c1d1a720c5c34884791ae50a5619c811102061c4c3958ca9052a0d7c18b821f1afe11e46a0472b82220ce408182f321ba031403b844719511c4e1af8c2517c61c2e14f821e8de705dc35686f3176204445b1833916f60444081835f04ba2ee2379c1770672044408186ad097218b43488cab052a490c6b0469182220ce408186ad05e643740628077088e32aa316c1110d5a304a223c211052a0d7c18b84470bfe0b54397863321ce38ac3f6433982221dbc40e83a909be384419f82bf0ed904460b986ef0142137c275811102160f343a38339003518ae1c6839114c107ee54984f914e505de0bb81fb0c56069435b8cdc846708441c982328c572ab40fdc1770ad607ec0d284b90d6e337a0fdc1770ad618aa0bbc62d034a05940fd80691ab634b466e817702062ebc608839b04221aec2c682331ad5193684f84f9195118b60fd8aac846b0a5410fc317046907ee03481fb034a087c2ee84b90c5a193434881770d761bb437a8bb08ddb30a45e2839b0b1a360a348c5dd1a5d19362ee8bc71a8e1bd435d8d868c5b17742c4c06918c50d4635d8d6e843f12e467383510b1201a410f8cd117121f0c3418c830de62fb21a8c35119bd087e0818351189107ee0fd85dd0c55069e84f81a682ef0e8c0b581730dde028415584ed0222042c056817702c507ee316821f0c5a07ea31dc36714a62a1c53b8295062e451a316c3510c5712e4557456f87261c2a26ac2b310010db66418cdf112a39c2139c7391abd087e93e808f156e069c3dc871314aa2acc1398a4083f72a24081819d86be4b5c55b819d034e2e743de41a78b8629520cec29903f5031e1ec80c680d30db406d83d9034e067429c8069012e1984348406986da0f6416280b3034e01a446a80c78dda274a034c36d07b2069c4e982c506da02cc37780db107605cc26f83d908a2069c29c86ed0ade016c02e86c1058a02cc0b984df08a21bb41be81810cc202841d68539101a4b040349107051e18b410f80ab018e057c21d87a686db14e41b682c50206135422881a70d811356377811102e6137c13180a108a219349608069220e1cac0f0863a86db4af41b644c596b2) (ReplayFast.packedGroup 6 0x18ac0888305078a0f2631e80178f5e1b5c00b43c580660dfc550430580660dfc18284cb078204441e2801f02260f3c52a829d156e124413985cf07922a021e2c03307820dfc08883c50226007c1e7cc1314fa1e4456343c580660dfc1e08111022612e452b8abf14f60ee614e827283c70da40f1436d8f3e126a137c38d04dd090e222824286c30ab444b402b86fe00aa10fc011043d08f61af84948007000c11e43578aea04921a8c38f06ad0ce626c83b885a7021c2ae427d85a609f211cc49d04710bfe292844e85ef213409242ef88922f6a059c2c501650b7609b83d885a704dc46442938d0e177a10fc0190e8d04461e08102806704440198199067100ce088821f00660b745204271886a1cdc21e41118222066410f86b7052609c41b7821f00660b7435d8161112603f408882d3113a494422987a30bda1bdc84f87c90b86023c52a83a10556443c93242d3843e00cc16e8aa0852700cc10f82dd156d09c610f803305ba232a088c1110d6e087a11ac86302c104460888b3d04e2087c15582930a7e01a40d38235022206fc1508fd11e4217a410588ad0da2175c59942718222087c01982dd05261b9c29f82a1072e14f4169414d852e0532019c27100662eba138c033176a00cc13882ef05ee149417f821f06ee49941498351176e0dac9498b6286a32eac26b8b6085ef00cc10f86b717710bbe019827103322902138c0330671069e8f9816282ff1d7c0b140d184222282019c17f1aae044410f80330d6e05fc364829325520ddc93280d106ce069c1a88d5a82ff00cc10f8163018a0a4c954837724ca1adc088806909720d841b6868302fe0bbc6af873f195e19041b38271186505fe0348111043e00cc35b837724ca0a4c25c836106da148c341816301ba034c06285e925522c1420e82d316622be43e8836702fe1cfc2ed821107361e8c03f8caf213e439415992490d4a138426f810905ee12c472f436d96b6361463f8d8d186a059c39f83670d021b8c108839922da32ba1b0c4b90066087c0b180dd01a60a4c2f4837724ca1adc034836106da059c29283c5073a0f3c0bf873f00fe439427084df096208bc22e85d525b911761b3845d07ba16341598ca488bb30342eb92dc879f00cc149821f255212e435b837724ca0d841b683c506ce1bb42b6848508a50f1610f816301ba034c2f4837724ca1adc0348d6f0baa0f140bf873f00fe439427084df096208bc96e43c5843e1adc6b1436d843e00cc35b837724ca0a4c1b0836725520444169836d0f46427c5a0861715e10d86088806904ca11241b0852518d614fc3a6436188920a5c1698aff16120dbc23388d886a30e741a8833318210d4669f858d1845069e36482d316562d2c9498af281a301a41328c5918e61124233874c806700cc0688199155900ce27f80d1079e069c10f80690d6e1cfc149816302c2031407e810f01f200dc01e8199006632bc3208ace806713fc0b3835106c200cc19987a30dee1f2404780ad055629521b0ca81037e0a841e2831905563f421a8cad30c822a0a068c111166e044414981a701a203342d583cf0e7e0d445ac864116290d46088821f079e1adc14985ab034e1cfc0b1806902c2043c07c803d06a20d8415585e908ba1754304445d962e120415083191fa1034608885ab079e069c10f8a2b0d6e1cfc0b18a35144203140688641146503461bc926501a10f3e1e7819907a50f3e10f86b70222069c1b385ab05264b241b687a3213e10742ea821f00d20f3c5a18b4b1c9a2bcc0b182ab23e611662f48608879f4b241e784b90dea2cb21e7ca2d097228aa169cb3316ba148c16943c59502485c52f436186ce06fc0688361078a2c5c35e8aea878b05940df83670632485c57d81e315e503465188a1d01a228821b0cb59168e2c5418c81e286a32d7451a8b4b16320cee066864085a72d742628b590c0a2bea149c6bb043d03462fa80d0843f087c1698b8884e30844149833a843f087c1e2833505a60d44034827119ba1cfc92887a90e2e311431c8361190509c613882d319c90f1610f850305a6337c16986ce876f176c4584271843e4374942807f04e20edc10f90dd05a6170464143b7843e437403b924f00d20d4416983b70d62339a1dbccdf097213e46238ced0f6a175c87383ce86c30d9c0df845886a33344169c19f0672067c0b080690222087c22e8351078a2c040878119079a494c1698b4924a21ebc36b836085a701a4088835116020edc92887a90e2e0b4a1dbc3c5076d0cde91f833710150d861b0811b16220a7c24a43c5843e43741e2845c866b0384342919f007601fc045815a85a718e41b0829f037e0c8c169833509990d460cf835088bb087c22e850381c2058a26dc6eb05e512561c592d8891b17546a84481837e2c1a22ec19f02222cdc25c8b3888b30c648ee43b782222cfa1cbc74b15e10db603480330d2a120431c8b0486af0e741cc8bf686770acc18c833a86a30444594433982222b7217fc06916e10bbe0348c6685cf0c8c3ee4295891a2b5211ac11100d22c0210fc111043e08ce0cf8656843f2a240cc8656834f04440348b010332299a0cec2b3062e1ca20bbc0e10a36460424a864f1fdd044608891bd013205dc1d885371d421592088c1a7033a04440bb801f10aa044c64f8cbf14fa148c10f8294834f08cc08881a70a42))) (q (q (ReplayFast.packedGroup 6 0x31450b8a19135a266425f888d0e9d031603480010a4a059c16e80310d060e74062836b018e034494989cb132a135444140d1930a1f844cd40c780620b740348001073a03141b5803306ee14945128291018e4a4c0688994818f0b744c289a9103e01dc9708238818b26ac4cb858d142902ee041806900020b7401892a508aa149411c4083800200c416e889e80d31aec019c0310002067c16e89d280030b7401880bb052200cc1da82ad055601a404180c502e206a437e90eb000225d44b6897f12d6119c10881bf0306202c4c040018d6e00c416e82ad0d760bdc1ab82ab0522268400089f113da1fcc4c6853d13dd000601882dd055a0aac1ab80db0d7626841638001034a0dac374929304d1000601882dd01b60ab403486bb06ae0b1c11782ab08fa146c97088030b1e01dc05580a509d22684119800123660f5417c805d0b3e057a062c0bb00661adc14882ad055600c416e80c5133e27c435d8102818b00c416e835701b60b1c35d80c7034a27e44ae88bf106900ce05d829105ba00c40198173055201a4062845112ea25c44bf896b12de14041af84670bae06fc1918183066e2602062c0bb02e60aa403480330062036c16e85390392067406241c9817605cc154806900660a4416e803112ea25c44c1897f12d625bc28085d706be0e442338323037e48fc4c08183a1ba060c480419d85520a1c37787e906ae03f40e489b3033a06fc00080ab0f6505ce129817284d308e45044253806602ec95282ae8473036c501836b05ba08e425c8a012526268a05dc0bb02e508e616e84b913d5066629b83aa82e700c4062c2dd059502ee01882dd018a02ec4bb926700620b740b99257136505ce37780a10062036c35d812302e61fa441d808d015905ce01882dd058a048c4fc85e906ae028451283410e0200842f6827d05ba05cc45789ef054214f20b9c2dd131d048e44888c68177031401882dd12ee1144129817309d6137c37780a1075a11440b5803101b608e40348033050e087c1c282f3017606dc7f280550f4a179c89c40c58062036c16e8083018a25d44bd897f12da148409186bb13020dac94986b71305048e01882dd018a25b44bf8975010614e404b8971254a0e341af829512d6175c2c689830d6217a44c08e7d024611e2062c03105ba020c06283a307ee0662119c1a506d61fc422d8994834b265c50a86051431066606286b700620e8c35d80c703320b741ab89f1142e25a450c88bf06e20a6c07d41998062434c081c2dd0f9616f43da40c780620662062c03101b6031434491bd231e14dc1d88099013a0f1c063851b050e203c0db87e90f82029c1f8842b087608ca062c10304a600c49528269050e036c16e90dd05e601dc06281a5134a264422389c6834b437403b838500624a94134828701660b7429091390b9e069450b89ad13321ffc24c426985ba11fc4ce41a586ae268441c849104e6272a081c03101b60b74081826d07360a2c16a876b0b1a094c134898b034a254216ac9d7034a2582134c38300620b7413481028517256c0d289d084d3148413682dd06ae44e42e7826913a509b616e82d913b909a60d28676833b26644c8898b033a262211cc2170bde115a0ccc2dd1341040e4a981a51339020e059810312dd00ce0638031806200cc15686b706ea474c041819902c603145a0803100660ab435b837523a61aec932839705be0f0c1c480830a0a1a9c3da8b3f21461bc41b88dd502ea173c03b91da806300c40cc8082846713c42718781258503b63f58ce6806300cc01883c104d100c60188269237a15ac04c809d047215940764031810608cc00f85390d8208e401880ed8d9e337a018c033070608e489c85cf17da339c07688790062338a134c233010508e60d280828467069458f41878fd62fb2088c6ab105d020e0198083030e2acc04180330222061e15684d907ee0d241b041118222061c11c82c50066020c1ba82ad23a61adc119826d0a4a09a41b59293156d09b65198a35110a1f32088c033010622440888a7684d3061c55a41118066020c11c8375055a474c35b8233144e2adc62a87b70e360442120c5f50566059c8b2824104d22792119c23314a908e6533803301060dd411982ad07860d1c11c922b07a508ce01991350105061e35d808282230acc1cc831903aa061c3c14083806604441199241011213641c0817b21f603141368c450516020c6768cfd097233d43248304810700cc920808909b21114362838102f6034c6228cd117da0e6429284e309be138401990fb0c5e33941b591d525261e8c37b8cdd19ce130c3ea82310cce12cc06780fd1a4e020a145c111163e09b6119803301120e040bd80c521f613649208111033e09b41458b59168e1b8c31c84b90f522d3c38b82d5060b1cfc657428b8066490404484d9088a43ec1c0817b018a09b40cf828b060a0dfc39f8b3886ff0a741c6819f167e2c3c2418b36860b067c3bd428b95e62bec371863909721ea457a87170e7e0b54575426d833e2c020e3c68905520ebc1698df7038e21ec2e785e10516009485d4233951208cc088c03306fe2a24019837f156600cc1bf83051bd20f04088826d0d622ad452a83c58c7a1ebc36b829d047a29e2136d1bd231e03f40478de900660dfc1e0811114a629dc14e823d04da1cb2182c03306fe2acc01983c106fe) (ReplayFast.packedGroup 6 0x428c31e86d18d723062367d20b0d9e144c00f88550d7e1d142b882c517d91b3e9058c108d9706140bb46c9834229022b1c56303c11aee2e98ba28d2303ac16c465f8556040a229c67708a518fe8528dd48bb715347d8448d891a2da42ed8c0a891b17542e98b6088ef11dc31f85d7091918fe44d8d4e8ae728fc2ea8aa88ac3211456d85d51665088e32f8b308263291444e8aa681d703ac2b986510096088a075c377026203ac2b0818109be3b6c0548a24826304c434891b2826318fc03f808511ba15cc2ad86911db646f426f91b5017204c402d86b10156088a358c06d016a0aac30186770c7617a4812857703391a4631f80a5044518fe1d1837702f6060426f8edb031e026400780dd0fd115862b98377103a03ac0bd818109be3b6c04c8561009602da075c377010a01fc40c80ea810f0dec1ad863f0ff2021c34846ab8786130c0cb85c28087021c021469587861404265878d09fd0f561ea85d30839078e18c81e28c6b073c31a4691867e39d2343c365247d1a1618e858e800300046ef46778002470228ec0010a3915de00085768ce300043ab404b8002012a036c00100d9195e00088fc824b000409241b3800206ca026c0010099193e000929889a30004268464d800232f2324c0012265190600092708c7700045e4462d8002391a315c0011d99185e0008b1a8c1b000470e4605800227122f7c00112f9179e00089928bc300045b345df80022bda2eec001134d17460008c2e8b8f00044a045c380022b2a2dec0011a61133e00084ce8b5700045f2459f800229fa2cbc001187d163e0008ca08b1b00046434589800233022c0c001198515d60008d3a8adb00045a2455d800227fa29fc001196d14f60008cea8a7300046bb4525800235e2291c001178114860008d5c8a3700045a6450b80022b02282c00119e5140e0008d80835700040d541ad800206b2280c001145d13fe0008b2e89d7000458944d780022c0a26ac0011645132e0008b52898b00044ec44c3800233ea25fc00119ad12e60008b728967000462d44b1800226e224dc00118e912660008c4a892b000463c4491800231ea243c001140d120600089c888ff000450944798002283a238c00112c5119e0008a1088bb00045c0445b80022b8a22bc001175111560008b8e889f00045de444d80022a32225c001159911260008aa4888f0004535443580022aea20ec00118110fc60008a5a87b3000461343d5800230b21e9c00117e50f3e0008ac8878b00044fb43c380022d521e0c00116ad0ee60008d4c875b00046c5439d800230c21cdc00117990e4e547819b14610e0e672819b034228ca1bfc6711c5d0d862bc8ff886bf32345398c8119122c2c645852b11490d5e8058f4d03e640c2115c33d23b108a61488229045608b47c34347800217a435c806c866f145c3b2433188ca03ea066c5110d020594066430585fa031a117c1070dee1c6411742fd800203c4162887681e30004162806d1ace000407882c505e631940008451237a0264047853707623a846f4804b000227142b282a5226613347138df085f300045e08b671c9a2f3217bc001169a2d5c7268af681e3000416280f085e70b1416fc0011ac90b7616b82d980022ac2028c00100a10b5e0cb8182858b1ad400b4177980a482c594401782ee005c35c8d631abe0b140cb82d718c6358459c8c131aa6044c14e8750858b0d8c2898197058a0b5e9058b38858b121416284611ac2304c1e58d2e858f2d4459683cb15e90b168ae854516a22cb457a851f2525005e35c8177058a005c63582c71ade482c08992d706c6144416b8c0f17d2174c18b82a5247d0b5e905811325ae34dc16ac29d0ba6346a163c1971681005e1628177002e0b1c1c8811324160cc4165ce4d11990b1e00b836318d2482c2938bd92526315a00bc19716020b1c1c88016858f2ca431e8b3e858b05dc1628d6d24160d8c60b811304ba32ba162c177052b065c59e417782ee1ae4089920b052a2b0c5348ac514b20f145514295a416044c35c829524160b145388ad315560f1453042c58a4e0b141af82c7059618f494987a31d322932165ca810772297a163ca770772294a162ca6f14ca0b5c525429595a229b4657839314b905de51486b914ce2ad4550838f07922aca066c0cd08e21b8c3d187ad0e4a1b540bb850a85172d1c0cb8abc8503380492987790d0909f60008b73179613345de426d80024a2c5c7426980021e12129c0011a1d09061c582398c721602119c7d90dc6475467641c980020dac5c08bbd179a18e428481c8845f191414082fc83933a7434a41c3800231920d4d2df0baa174c5d241a5800235520d1c0011765067e00086b719c106760008cac8307000459d41778a1218e4225844d090e070a0b9c5d50ba62e1a0afc0011acd040e0008c1481b71ae467240d1800235a2063c00119c1031618c873a81770cf40c740b3a2fe47cc0be40838116349400d40698ab6063202cc3ff00670164056403182ee494a000c0330d6e01a401980010a4a061401880db05ba020c47581a3141a282c50492670166269445389b6810700cc0419267010600c416e8001016602ec4d889bd137611241ce858d130e4a9425c89b4817700c416e806905ee00cc00080bb133e27c44f789ed06d60ccc120898d1122270205dc08300d200cc16e80310176)) (q (ReplayFast.packedGroup 6 0x34cc0a786cd0c2646f41638c01192e34a412e8d1e858f180c1eb84bb090a1b2a14ac2bd00860a5215ec28b00860b7c5428ac309762a6a145c14f00860b7c54280e705520aec69986cd05160af454d8a5d07ae21ac39f87db195d0af615d8294829f0ab402182df150a0bf415e82488087010c02584d9029e013c16e414f80860ab40634043809e0ab41988b1f0662013c5428a2906a216cc14882ad0552013c542835101ce0cc416a86b9058e0fbc35a83eb0cf644c42ce83cb0086053c0b042c788ca2ca20a7c2a90c060a440a78621015602a43c4909f0d3a0b1c7268b4087970bf429684af09c2151423083ca8b3b3f040b043eb8c063df431f841520f642141f58d8f1ffe07a481143ef8d6a0e5a16acaef0b660b5435c8afa86630d44542829107de167437e83310d721c2e0cb8ab486630d9419846fd87de2a1437e86b50bea1c160cb8ab68dfb0fbc1548a850a3d16761f78a850b3918fe20f84211ef916760278e1a87df0ab46688a85055a0d441488a890b661ae416a8ce486a3013c11842d588ca174c31f41898c2e0f4c1cc84d4830f0b7406340fb832e0b62076c18701da2fda073c16301ce012c07082a9055a0a4435a818908c211b41f7835105aa1ae46728ccb19ce061c2ce8bd517d6210c07d459d8b3a2c7444288d88b3b16cc3b942d5855a0aa40b180e701c2012c1f783510d6a0a4435c83cb05aa147c2fa87730b6608c228fc19714a90b5643f8c1b1ade0d946358d370a1a0b521e5c39707962bec2ce8aee87972cfc1e58b2886a3338c124c249167909ce0cb8a5c8493065c559418982c6039c025851305521ad40b080fd01c20ab48c3915d0a8a0bf428f86b919ca092439980af011e338c1398b1f06a20622139c2730df1092615482ad13c61c7c0578249049e334496e85d319c509c613880ae87df013c1f78ce28deb1ae403646e38f6a1ef485186d7077a1b8c31e832315fe065c53246e398ce1b8c14544e389c646b2379c30713c501d610c808100ea110443246f18e0a0492376c2a50dd30a8422a42ef85de115414e85e08b3700f42cd46cf8dce0672358c1a10789187e06383c50a3b068416c432f853a0fc40d085dc85df0a5c15183d281b7421c30a9084809f036c02786b702b3058c089d1bd013220842b580e302170374182404f81b60cbc027815902160e8c84e811324ae14ec0b180e3104a0bbc23780ae85df0ab405586b0809f036c19781130096474c1a0837500960e8c0d388c30a3a180c29d804f053640cc7ee81e72019013e2f0804f05dd0cbe06d826b80da1b0206dc25301b613ec35a920b0c0616441f7832f057a0ffc30981910c3e02ac8dc82c5256a09ec894826b0d9617d424284bb1ab51b2e83784151ed109ae21084091ee63cdc1358f068c3f0af4309879d07de44dc16292b5015e20fc81a867d257d184e2c88099015244dc21182c4857b49ec15e80a909c24572197c0db07de13ec14e859104a60cbc88b913109a74b8c210841520710fbe42a801f0ae20b12197c25301b613ec14e86cf0b2248c490588ef03b6447405841fba4221054214904281b71ad406d86bf09f6482c29881fb022a44ec07686b9055e33942f4829b02e6412a0fdc0db0b221afc27d920b04a603b430183ff0d7233942f48173210e10547bf40db8d6a094c36786bf09f603b4542923101b61e243c5909f2146334435c8ce503f647543c682bb14c5036e12986cf0d7e13ec076832f0c360fbc2e980da87df1afc668432f88ca33420fdccd108ca174c30d878b21461e340fd8a8a84e7428c66891d50f1a299a129c2530d6a094c36586b9024a0fbc376832f04a613ec2fa8273071a0a748638613077a1cb484f86a709a6187c64c873d173d187e1de872f214618f491f85d51729184e1f786ed218e0cbc12984fb0bea09cc1c6829d0a620c7c1928c3b16f232642ea86130c3e11842f58c910a121a5c37987a30ca2427c7268c9287df1bb41948253150a1bb427d838d053a0fbc35c90bd153a0ef439790a30c7a2a521f7c1a10dd90cbe12986ed065e2a1454f86cb0342279a197cba104e6326c37682531a161ae469586cb0a1a1b9c4f3427384a61bb4139920b023a0fbc68a825307521e74047881d250248c427d829d0d7e34342938e4d0e46214c3de832f172e1b5c8a381b50f3109ce37686f10dd2094c298818d013a063c1d48d150dea145c47c9185189a323c1398d0c8deb1b2c54b81a113bd1bce18f81a114e91bc612984fb053a1bb684b82528dd3094c35f84fb0dd20a7466546e984a614c40c6920b0dd21b2c09246e987de180c0548f4f02763eda365c6cb04a51b9e2ea836f07160a8c18f923e8da3164429885170dd6037441286988d9f16cc365c6bf199613ec1c6829d24621ae46898c8f1a020d94356c5d30a1a204a27dc6bf02ef482c3678c110d5a049436586b509f6482c0c286e7182605dc35c8c190c7a1e8c84f82cb050e1b42373d20b183513ee9058bed0d5a1b3c092920b0dce0684608920b09f62952373d18718211b3e35681250d9e1b2c90586d08d9f1b3c37392812416194435c8be11832032c5ec46e7a416304a368c1a114a91b3e35684bd02491b2e9058bec8d5b1ad49058c1b0d9648c49058be124161b3c35f8bed0dce304c35682bb14aa2f6418b82b3229e1b42373d20b0d7e2fb491882cb0f6a) (ReplayFast.packedGroup 6 0xa402980650bce178422a84b9071a0c940d0827d148212a404c809d0c7617a40db814b1f51019600e80c700ca01442ea801d0052028401582ef2502044c2cb86e70a1a12ca089d2810c0a0dbc192804f247e02fe286841c80cb01442ea8053003a00a4050802b05de13142ee84b125020e34108843f0901014e014801d00da15ac360404f871a084405f85fe80530074050802b05de01b431d85e90052012c0a98f4c805301b401585e90c76012c00e80a105de0614092804f060a101c7a6817103561bfc36e86c1076214dc6f48113231e0f1c75087691f524114805802900a60192015c02b023f0074135402b800601b40b58689076205d40c6918f00560e0404481ad023e194442882c309b9063600e818d02b204920c6c0510142048c09b81750c0a0074316832f1b2a0d9491f85d3034211220bac123014201446f4812502ea07142d4818c838b1464001918f109e0e04044811d102906360d0818c835b166c427418d86ca36541f88449088e0a741c685d3064a48fa0bac06d0332215c050919882930c8c2584123803a031a050c01d00da1144360401d80da057c00e86b702ea02840a481230345028603683a30cbe427407588910bc2290425c80a10dde098c12385e7019218ec2f483271f5505d635b80eb00da09840a49281112218ec17c92e514810076075801d05b10526348801d0206180c33b81a3033a000c14d853b0aee403200ec01d0292067200ec01d020605d48de808f0d521c442b741758206084414b83710cee034417d86a8803b00742288521244603420a4c7350f5a1b5428883710292197c081854904c6070c1e280c902ea01e42de4149a502148439a87a3213e39340a3c6b701a1007e23680b6801300242138425081e3dba004c8b30852105483f40038012007c1568003024a031c0cd818280070aa40a38009009614dc8de809d02d60ec404c800306f61dfc1268dd91d9210ac8e3867d254d051e00482ad04d504fe28e80c68013007c15482ad150a06b400480f10d6a03b40d08ab309f617d455b40098d6a002429881ad150a007c15680f081eb2a840ca81a1163903c67468a2903362a22004c0f10552180c00481ad02a63da2078c2a90c0603c420c81ad027a11840048a85003e0aa4156818d0fc603d46c7805b225210da07ac13d027e051c0a88fad203602e407980f5038a07a47f5413f827a3cfc7ae81491e2e02e407980f5038a079c79640f1855206b430180f102a63de2078c2a90c0606b454282ad015211b4078813f031b08c41298a9b0342333a09fc63f1f82018c2048f7281e306341188063027e3c72021c397033603b2020c4e123c9002635c8009150a007c15482ad05223a340218a888013007c0b58531008202ac054846d0f3a06340c8911d069203c41d4836d220a144c00487e908e60a4c2004041808214c40d685eb0466160c0ea8081013203c43ce423384660fb20eac1ad03aa08cc37241d5835a0754119c03f0f2907562c3857d0b06010435a867f0aa206ec29a91a9014a03c2020c58b008245a48ae41ad803e04920a7c841137e26ba07dc4a320bd03c619e8e2281cf14ac94940cd872606840ca8b24808704941c181a103360ca41b28a27143a122451840038ff2000a00fc1ad019a0dec00f80fb008611b427182a9055a1ad430183b302c6058405c824909ce039c11f824f036a255c2e6805d0b6d039e154804301f6007c0d680cd02c2092427e84e709ca03f41708163055a11b435a83b301e207541b2837b029e2a140738291015e023c007821906b616542e787930d2e10f43d187ab0b621bdc369861d072e1f2438241ad82c21ccc0d641d5803e03ec11980f1150a07520d6c0cd0552007c07d804308da02bc12580e722e60ae40d64249819a007c02180fb08da039c154918505c2058412480af04e21c7c7af83ec849303ec066804308da0ab40b0816301720aa42a286c309de34141bd801f09c608fc1278733036a17341d9805d12ae16da078c233055a03c46724233819a0dec00f80fb008611b427180e70552145435991850c0608cc33c823f049e2314419423388da02bc138824b07da4b3c34f41ad9c1a0fb413840f181f61ad400f814f150a0aa41568a8919a21e343d1909f163e2fb462a8ce6819b007c0a780fb008611b454280e705520ab414886b50d72033424e9173230a13f407892d7035a147c57841ad89fa06b40eac70b167d06b61b286e3035a0c8c266923f166e174c62a8d40835b06b418e8c3c835b0d9491f85d318ad03c6203813719ca03b4078835f099e1d6c37f81ad188a0754119831905661f1c3d140f1949e2fbc5ea833b17b9033607882ad01f61ae454282fd19ca007c0738b1f188a337454480cd19a103c615680fb150a0bf466f401f829e03ec021846d09c62a1407382a9055a48c42c887450a2a1ad4124801f01e2339466f825d0fb243543bb425d95121e343d1909f0596339a0a7c0fb008611b42718a85055a053c2c8801f049203c4671424982c60b840b080b901aa20940da8600819b14a4066414f855a338c07d8a85049103ee03682ad01f6058c08986c081f7060c156804b09b203ec063404380860ab4671804305be2a1407382a90516053c6108d71157a0d8c0cb8b4724621ad465c825d1af9053e145804305be0a542c883ff24620af41b182a901ce)))) (q (q (q (ReplayFast.packedGroup 6 0x502099c17f05be18f43d786d7053a08f40e140bf831a060a027c19f06ca06340c3804f09ae17bc2ef832505be0a748a3872f214618f427f404f849a067a010c18d00da061c35b81ad22e619240c4815904ba04cc01085d1017e178491f85d505bd00860c3806d02b204cc12e86b7031a06b48b981890c920ef439790a30346013c0108494809f084435b818d22e606240c38649077a1cb4339806d0096013c1e1860d0b12059c72491ee809f013c16f41598d6e06340d69173031201b40c384c30b1a13541e984550932059c159815905bd06b635b8671030e012c12a84c504da06b41134255831a061c12a84d7033612c212ac18d0d6e01b40af81030ce20b7c191804f04a9097614f82990bc1094e16f863d0c76152c2ba418784a61ad40c3824e84ab179c0cd845a84a71ad40cf41878d6e1ad40c380c684430dc434088010e69061e35a86b70ad6061c110871d05be20f416b859f07e20a7471e82471b85061e35a86b705be00a412980df030d094e35a86b7018e093e16f8029030609360cd81248493462c2398858848f000c157423f898e0712101c46d00820efc8c080dd07da1a32082c04b257a01b40018407026e17a431d82030b72041411f80ab25a60b841f6927e8407080c0fa85cb120504162dc806d000618ec2f4804b080e04dc33d867d020a091c17492dd01c63fc41f6824d009a092482d424d9e563e0401784d11ecd09260f981ff009a3f347f88ff2848f000c17091e6847f3e247828f8f0b96082c7c88f93005a19f42688f94846715fc49e42238ac2088a093c1270ea9017e2d7805f0a5a43d2118c5990f2908b643d828882b7058c3ca8124817b02f4060815a838317dc0e0415b82b60702114c4f509e20fcc2538314844b19942218073015905160ab8144841320fc21e81c4840311940e241fd8efa45ca0fcc06d0d8219c403a86ec80c7018c0e24149835a052426241f789020c5c2584009887600240e241e984f607120eac3d70389013e2ea804e838f11cc20041c58462094c68841c18f0e04920d9c321187106b61948327093106ae59081951515066601480968327482c0c6c02905bd05fe1e983f105fa065c2b585de82b30a6c1b58681042206fc94e411f85720e7c18540fd800603f423080c881fb0564001909d074a01b444882a71daa0b7c0bf8da102c203f433e8df30b6219dc0688389031a0b4470286a70f721b4c30d86210536047a0c6c00323b602b42e7808f0c361e2437b87c9030505fe878920302fe06320acc15906ea49944488003200610146d0417f82fe11ba0c6c003016e02d40408df882ff0d2c72a81608193032405b41598c4a0e94036834900060dd412a825710ae499433b8603112204dc0ee879b02b23684203817f0cfa02d427b907d03860b3c03e8f2d005a13420acc7670815047e1ea85d081df0dcc8e84087838218dc2ec81f6803f11b400f4075838e0ebc16986891bee21ec07785f905c6085c001837b00ea021c08f81590d7e06345508a8915662ad453c836507160a94356418d82b21afc1698689075e37dc43d821700060a140e3837b00ea021c02d819302c23a320acc2d30d120ebc6fb887b042e000c14281c706f601d4043805b03260564153817185ae031a0acc2d30d120ebc6fb887b038e03bc2fc82e305b1021e2d28086827306cc25f411386ca0dbc22a410182aa063200ec6bf0039007e00f80c982fe02d2010c4b924a212ca00ec2ab08c644d401081390556007433d8da1061219bc0d580510cb61bbc0ac81df0226032428083cf0a160a840808fb2822717bc0cc8478819304dc0ca817103be09a426580c90542044c7e841ab8cd2008200ec01d0556008433d81599b420c240b0401d855644d41d083f700a2008432d81390cd2193c00e815903320c9c0b8419988e2179c23f83530e69056626b83270bdd044e11289cf23e247cc8bf81131f0a08b47d341478a2a01b2010c2ab074e0fdc01086bf05b1008601086bf05bd0086155815924ca0d0490a808f074e0cfc18780fd00420de489a81990356051c3e486f921461cd435f81a2828f1afc0a341ab8d7e060a0ccc6bf02bd06361148f8a82eb12c423385e7116a11e20b8c4d7032a111a0acc6bf055649941bc83750bd218ec09c83a7067e0c3414187010c11048e09181591fb6081c7fe4159840207e48244123a06241840fe8fe8823f0e9c5eb4113a06241841048f5a814300a41e14065863e0c942cb40538932130c29e80cb0b1900ae3418681075900a6091802903420f1400e815904d500a616c802900a2198401585090a1a15d2015c02901860494028802b003a02841778053071a0194367836500da290422e80c3024a18ec22b831f12090196014802b003a01b408980651481044e08f80510baa014c1c68365003a028401582ef033217b4089869710e21e8a089c02911763654028405380a200a401580a1003a01b42f0805307e2030c2ee841d0a1a1b9c2d5806591761b02029c0a100a60f6401585e100a200a400e87350f46427c0d085dd03e216ac27c81590739014e02980290ca21472029c05100a6175401482bb0ca20d9400e80a100560bbc34084710bba05942888735071a084491f87a302121c4494084810e7a0bc423f87bf04dd014e01482bb0056179c014802b0ca21b22014c01d014200ac177806d0096) (ReplayFast.packedGroup 6 0x1047ea80c31fb2013404340419e42054c79080411fa607140618fd9085e02dc0208fd301423c8401681c50316011c7cc859902b5028679080411fa607140618fd9085e017436f91150472127493f404181863f647908041034a3f047ea40419e4201047e181f31fa101060618fd9085a3f5479080a11e4e0102061cf2104163f42050c1551fa1025e0aa8124810f19ec7f04041809a3f82017c08700062e8c04180cf116e025c017832318ad00be01482910db21a1c39787310a12439c38a90a30da6451401786331a5a145c020849705ce315a04bc0290522198437883290d0e14240cd8b36810f020c130824681071afc0144079a5a602ba025c611094203ea017c46108da0472015c81124fd00a6036815f009600ac0178029012e11f40368003052201e43be82df0c76094c08287ab044e1b4c31182010b7901e6014802b009600bc0f88339012e063c1da847d028207f4082807903ee142a03cc19700f2075c2ef402f849e00a600181a300da057c001806d0c760b7c014804b0056025c284836f0d2e1eac386802f0672020c92a813903be0ccc35b83b90cd6112a041c04b005600bc19c82df0052197c0b8844c805f000c036863b012e14241b786970f561c342f4806105be012c01582b9052200bc32f83d303320e9c1be8fe50aa6083a017c00300da18ec04b850906de1a5c3d5870d05be00a4025802b057211f4130875524aa06f4017813906e6077c077850f0732423c08f81270bda219c8b8402f85be00a4017815909a900be025800300da18ec04b850906de1a5c3d5870d05be1d540de8125005200ac19980c701de036425e802f00020342017c12d0cd2140a015c02b005e020c0c684d4810700bc0438657010e00bc041802b0096000c0c9862d0d0a030c050831d0b561a8c2cf40a1863a1172043c003005e020c04b850905220b7c041806d0052158430b8686810701b405082de805f00ac063802b000601b404b804b02be061423e806d032e020c316831d257a167a015c06d0006197c16f8029033a077a002c25d06de0844015839902ce141c110833324a2202c3a985c70b02021c3d1908f005e1c4410981090be6001212ec5890d260eb2110c7070e1a427c3d58c5524a20eb20efc2df02b21a5427f850108b61fdc3d5419d8006068c04b800300da18ec0af82910cbe084416f850906de1a5c3d5870d0ea61d5401781670d020e643d181090e2206c4043908f0be217cc0ce80058ade0ad415b8004831f000c0d14127a11e17d40c7411d844e188a04bc04b0006025c000811d0cbe0b7c1388de500961984093418f878211fc0ca844a824f0b7c014818305b206541e2411d812e012c00181271bca20f415d8268812f01b40af811d012e0b7c014804b00da000c0c78de50a7a14fc18e8082831f0474093c2df0052063c16f802904b9047635b865f00960dcc16f802900da000c31582710cc2194c6f28641023a06f417282b1024e0eb41cd82210895049e0ef81270b85077e0ef845b0d7a14020efc64105fe077c1b783dc812f0b7c014804b00da000c04b865f0d6e09c4330826e84e300a40368539089e15b4292836f01ce15d2137c3730572194c6f283e105ca13240de8669023b047452085c30a02112c3aa870918a9047608e812787860654233411d824e077a04bc04b05be00a4001811d012d09b60f886b0823b012c3308339023a063a04bc26d012e14f2136c26d012f379404b426d8ada065c21a4269886a14f40cb856c84c7031c18e819c831f063c2ae425d8096198404b418f8a7a066c2b6411d8752207447c84df031e42ac08e80a510e509561bd825a849b21ec34d4243a07a06048214241833e40e211ed0570302417211cc407099d071621081c4844f16cc0e2421d883e07120fdc4c1038907de25d81c4835b105c0e241a5882a07120cfc4130389062620781c4830f10340e24181881207120bfc429038905de21281c482b303ac0c141478dea0b8a099c37d0ce904a606986d082430ed417e41138006106a067c1770051022e0a3856680cb000c2d2405180261c82027c1c509a644c40fd40018d6a0002010c4190389000635b818d0002025c39f86b7030e000402882df031a031c0e181410c2e0f22006c4990b1a14f43b1844c800301440008d930bda0b7c2fc818d00da061c02586b7004200340278445022618ec032808501ba02dc0be864908c213f404186e9214d020e08982df0c2e094c3d786d7192901960c3804b00020ebc01086b7031a364c2fc8051001a013c29986670d120194041809b0b9221ec045866d1055020e142834f043a020c067828c80cb14cc1bf8562809f0b7c036804f05c6014c03281c30c2e048422e82390a7d048606581a480cb014c25885e70aba0904240405380ca07da027c053098900366c985f90a66199c19a918b1062442400640218002090c6c983af00da061c02586670252008409088bd05060c3419f90bf0c761162010c3af061e0cfc15f83cd0cda0602000c06d02be00840c3804b0a66199c02786af00020e0404486c5043613844304001830e056416f817f017e06340cf800102660a740cb8447090610d2099c19707e1013e0c38021009e05fc0cf818d0d6e0d24025841b026605020bfc04f22e606720acc187009e45cc0cf86b7066a0564099819c82b3013c19a818d0d6e)) (q (ReplayFast.packedGroup 6 0xa6084819d033e41b2011c0231ed606047ba4023834a0714838401f8a861fba004c6bf0011002e1b780e68013337c697801f0722357c28b86c50012198435c8023037a3584631850d0d0e0c9418b812502ba32aa004c00b08da357c28b86c500060b0435c85e9004606f4004903e803f1ad46b1400b803e002c2f5853109d200c401489f480470a8c5d8400b8016007e89b80031672066c00f81248017357c28b86c500060b040058d2f0402075481d86b9054617a42fd907480172eec69c82a30bae080482386b90bd100260ea8d528007000c005800902e6008c014c19b1671008e00580830006337a00bc1ab033606845164003801204dc0b980830052000c28b80f0800706a40118003002e00ae09a8d350bae2eda00bc0290a5a1514055801702fa1e5c2368003035217a40048137005620dc33d824901ee44640c2402b804600a4296854508da089a011c08319c606a400080290a5a00240b980030522008c3eb80ab0f2e35ac0178b5b08ee0e3c015402f872204640154023801205cc04180cc803743742f44017801204dc0b9808301e1002e004800b0352066c0ac8017000617a200bc00902aa2122005c00b02e606a459f400b803605cc514868f004600240b980030522002c11180170d420e44015802f0a1a0ca4343402b98ce1f7c699401782e6005c5a040238036008c0b98a28804700240b98661097a2cda00dc00902e6020c0d08b1e802f1ad4014400b82e6020c58f4009810600a4092800b0056006c00b800908da02a4123873f0242008c01f805f220600d202fc1e9220a06ca01fc0290d72056201ad227234e438c8684023800e0ffc0f4803f02b5002600b801b0106091c1d38009015e026c04f8565031500260148003014a4b4c0c5800902c2056c0dc85eb0956017c5cd4017803600a4041800323e2005c12383a7004619ec35c873f04ea05840ad810d070e17a4090803701f205642f5806109da0c1c06940238106005c123801b074e19ec188810d015e1cfc0ad802310f600fc93f4023800600a435c85e9074e19ec08680af0e7e056c201887b024203940ef4017803600a4041800308da02a433d8247074e1ad439f8017240a058413a828f08221ae41c38159006a0184183401b805205cc04180030522145c0ae80790b62170486e91b90f1e02e419f833d06ba0d0406e82470bd23afc130887b00361ad439f80af00ce087c236912309e2110416090c10cf6061433e828f0c620564132822308ee074c0ec80230646059c1c786830a5615a411e83bd0e5a1cc484f81b10e061a9c352820d0b7e189c2c982cd037e085406b40798052057403c846d041200242e083bf015e1e3c25280dd102d01e6014851702d2020c160820903d202ac05491032372091c19f833d06820d141478ffb234e0044296822907a100ae092800b00521bc40b0815b2166046c08b807903323fc43ba80d501c6000c00483470b4607440458111005606120ccc15b000600a423690e3068e1bd4088818480f300a40b0811b2166020c03c846d256a438c0cc81e880f3020c03c80090333091c1d3867b0eb901e60b0811702b6038c08d90b3000601e493f819907d901e6001807883bf05640c241d7a0de06947b441bd8bae17ea0d9c1b3033e05fc7b841b39ef60694841407987fe18a403c41998a9a43d4252807881c3038418b8264831f063c7b3821d1ef5063e0e2817f20f106163638048826b175435d41199a6648646b5411182e6000c0c740e1995e161464e404980923dc40c08f66809307140d2906c80170494024800a81a7000c2f481730221012606980290d7214b4041824702c2056c08c80e10ac609e43ac804904ee1fec2ac854d0d16168c33f84f309ea097c32c40e18052056c00186b90bd205cc07082330223063c96e40e1800617a40b9819881a700a42968083048e0efc3e7846d015602a40b0815b2372046406e833d0682006c12684f108821fec088828e801704940148173000606a400580ab02c2056c17a85170de202cc07086eb00ba016c004867d01a616e410140d380061e7c069885b0309034e00185e925b902e6069878e801704940d480830052091c0b9800302c2056c00580b9026a21ec02d80af08da1ad40de81d703be43048f381b3058a4afc2a341df8cfe15440e68ec883af056c33e86551d9106f637880e123720cf41a0828f240a1e943d88e33104506ce00185e902b24b720d4c6b9005106760849078833307d40c7c159026304c4111411184fe044441785550bf904c60cb8130831705840ad82090172209a0b9c19302e506160d48d5882e7020c12341718a9e110a098c1311482175c2b941598106000c0abcce502e62e442ea83b71a65053e3cf80b68273020c2a4412d85b204b413682dc825b0b640d083c502424a0416e4127818e187c6f482dc823f098432f9156823b15c41794109843a06048414105832a060a07dc55f2126383a077c6bf078903464fe86b50789030e0d281811e8902861218087843a0902029c2a1037e00b2026c0530b1a0c6c24c40499e4e16b2023c14f137e06ca020c24b07d100b67908fd1005a082c7ec402d9e4201047d78049028619ec7f091b7009a3f540238239085a1d847e986e1005a062a023cf2100823ebc0a1867b1fc201347ea8fd122061f4a020cf210082055c7e840419e42) (ReplayFast.packedGroup 6 0x56a023c00501120b640018549005e00344f18195001a0b7c0c680030bbe0cb4275403f8d6e00bc3018677027a0032018c011000a0dec10c802f00060204036825b10ae44b400a8da0805f047c03a8005800a00b616c8027801a065405f400f827e0032002c00b000600141d083f68017003c0634005801e031c006818d0116040c0018377144a068c16f86b7017e00142c786930771001605f800300da0b7c0d186b706ee2894002858900161602002c00300da18ec2f482df03460a5c35b8377144a003409b818d044203fc7da812b004e19840028270804f0b7c14b8211001a04dc036809d00ee08dc3a983670929003e0c68183033600361e28015000600b4036800f0bd218ec0068027005e1b0481892bd0c920eac26f80b30245003e006800307020224317817b015a05840078219022500b6006800300da00b422284d90702022410d862f1ba2155c31a402d804e0054001806d0c7617a401790491e9a082c8184027801a04941bb926500061adc03680fd0bd218ec00a86030cee418c825820721210036006802700fe0b6416f806d003a1cfc35b80fd027200b41d68491073a05341cd402d80da057c07e86b7003a0b7c0c6802d05ee1e8422d402d8a22000c512835d01fa1adc00e82df005a17842ea8452805b0b7c19981a2804f003416c82df031a01b423385ef01a2144430f839f003a177419986250bcd003601383c505b206340368031001a1adc07e83a124ae49941a08051007e00b41e183ad018a125201fc01505be000c22e85971b423bc4029402d85be000c02383f9009600fc1cd82a10059012e16f818d000601b427c85270f6a1eec85186fb0e6a116c05584b9011e1912023c0470095014600a800300f23bc46d0404785be488c023404b807e12440f18524808f072425c400d806202a40068075012a031a006c03104d60ebc05482d905be063400181210c9212642c68505001a0acc025804704cd012e0c684d5072a0b7c0018217045e1e8c3c684be8063012c07e8305006219c400a875903ba076c8b1854d000e014421c912507d90146001801504c6019a025c06d0c760054001806d006207740ed854d0bb6001c0e68122806300540018da0804f005400183c5004e38f46d04027804e000413580fd002a000c0369257034e368409185db0ac5009e000826b01fa01b431d4015806200542d18003004e012c1cf801d225a372c1fb805700a2168c6e5878701dd015e33d86188097009c00a8003240627841d0804b24ce018484e805680c3000c036857900f6179202bc0150b460784003804b23ce016c018800300da01443c38174809700544f09203004e000c0368375054e117c1b09190804f00c401381490cf6015c00a818d00da1b040008ff100c200bc05c804b060604bc323807e81730b7c152850480c300540188027029219ec03686c100023fc435080d1031a000c81b902d093e14140cd851a80af00c40138149002a168c0018d8f1b9619c47a18fb30866018402b4027802a168c01392031b9612dc1354027806201b403a802f0cfa1b0400083c5004e0ae403f837d08d101d603a826a80af050c24340318172005439f803100ae02ec00e809b02c6058406a810b001d02ee018925d002902be05780c3207100c600a823501720074001806d015a170401840b9802a168c2b140ab831a116c22e81070a4502a60c6806d0d55025616c818d012a065c32b4095831a185c16c82df095a099a03cc2df0006148c029849a8063049c3604027831a04bc3268003028a3eca00ac2df031a000c054857f02b624f43258015004e0a6c0fc82a701fa476c2ef812501121b6a013c2df031a000c03683570062049407e80df0156050200ac0a90afe000c0ad893d0c960dec16d803d0cfa06340368767004e025400a80b7086202e4018885f024a03f403c90b304d102e616f829b03f20e8408140a9800602e401680a90ee102e60f282050c8501f603e80af017208140f78187202502e60c081ec815f030c0e28f468157174c35540a983ce07fc798409980060262052c17f2085023e047836902ca0acc394865d09f20c043da81d30f8a428c14285d10e6a178204ed2ed25c245ba04cc03b016d022e08282d8810b085c3f282848107000c116407f825a031a03cd1ab01be0baa035c19b166e12f428d4061a05a12847d94035806a0634298851702521e3c84c808500fe156c05d4035831a00d4092833701b203a40018651104a002405a846d03f5011e1fc8052806b04940758035031a14c428b80b30006064c035806100f21e3c34c809d013206dc02392810012020c25e8d5681070a6c06740479a4607941dd804680f30634042807f0006049403c91a9016a06ec23681fb001101e628b80a722b901ae35a818c80cf40b47a181ad205d00c60aa803080c3063403381250a2e42648dc800300c202d42cc81451e8604ec7d94061831a000c28b8067213246e403f808504a20d341a480eb00d604940c98035016605ac05391a90de601e404186b900c1020e001877080f3180c02380ed2065019e0c98003031a145c01a80b301d6064403c8d2300ce011c3b84079832202640019281050e1b9404280b708da18a40274067870a000c28b80b31a4604943b880618bd205440708f4c807f0e6c0df8490806b2a140c6403182a63d0a017c6ed05bd))) (q (q (ReplayFast.packedGroup 6 0x14004803d00510036006801d0a9a008a016c3e5001d008e02691030071003600e802304c20034092802d0a9a00240268003015a00dc0b58041008500de00e854d009a00dc01cc025001d00de2ab8009000602b4404801d004609840068125009a016400f823f1aad007e030847300010036016854d000a00240268003026e022c02c83fb015a00e415d807f0496028c1f480710036095400f800c804700740028009009a000c0118137011601641fd8039057601fc01b8bf504e62be201bc009000602b4026808b00b20fec01c809b0845008e016854d003a0014004804d024a008c01b8193013e026c02183e5101e0332021c005001201340c7803d819a43740214037805a15340028009009a2fd401b818f0342297403b90dd00e500de0268027915244740f5402380060a2460b401d803a15340268023004b22a40ad40238b461684026800300f9007600e8003001201342dd857d015a3e8492e807c803b0034001804d003a00242dd857d10d215ec0118003001202b2011c04d007e1bd40c980050012000c04f809b015e008c0248131101e0a7c4718bcf0c72010c03f8c668013011c0258008801b001467140098012198c2ab854f004e013400685bb001d0036331855700de01341ed83fd00ba08ec33d804d0006440c6d04009809a00f40048fc102c200340924009804a00ec01e815b006e001437a8015017a009c0268003015e012402d85ed0c1601540768053024a010c0d081fb1566211c00440538bda0154076860b02b600dc0b08053014e01345598197072e01a408a8081090a04740fb88e280ab000c0c98043024a058402a83cd036a025202dc04d004e01ac022405380ee0462022c07b0302075a021c08300ee03d406685d3070500f601e81250076009401380a7009a000c0c7800f008a438c8d388f100ea04f400280431d5e014c02d4045804e003c09284a7001900f60128027001e00f42538160807b009c007804d21c6058201dc04d002d00960268001004a173c026800102d2009c001803d001e0114969803a808b00140b4816b00ca01740b08eae807b0134000835902da05a40b78027000619f40ad8493006e05e4079859d011a0f7c8d2807c8077011400d800f22064a22019c16b02d20332013c04d007a05fc0268fef0f3e41f400180330042049401d805f007a15342a78663004e1854028405b80ee020a028c005009a067c0fd814b1b6236cc789848f00a2018400480cc807b013483e800300661e7c7f7854f0cc6008409280631b6e36e40a58f15008e123a019cfef0a9e198c2a68ff5223a1e7c88987e700c211cc000816906860d5412b92d2804f016c0198e7b1cf23d2c0d28027208500ce02d817f1b4e36940cf8f47004f444c3f3805d00c20fcc8c54021809a022a00dc033207a07147a5401980ee006a00bc6f5199a00842e78003004a011c0138001002e006401e847b010a056c2458088807b173c01286f5010a00f47f380898ece003a00cc0470032030493a8000802f1bd400a8d4b0bd201dc0448005002a0584092813d03f612140c9801681131bd404285cf004a00f425a8fe70cf6003a042c5cf004a17a403b885707fa444c01e805d02c20702010c6f50006215c4798085007e0082042c0992209020e111819b02ad01ee0eb81c51ee501e606d860f0c16420a033c0150c050086010817700cd008603c8189004241aa03cd073030241fa033c19f043a41a201ec06100b6071a01cc08b00ce440c00180391ff600f4889807701121f3c140802d079a01ec03c806d031e055c06e808317f202c41528073891a30ca033c00300cd00f601c808b00c2000c8898557005a05840878115094e02a404e805b007a01cc05680910cc605bc00040738e9209140398000807b000c049809b0e920f6c00040398116000c88191130a9a00b40e781cb007200f4056822b05920212054c115021e022c02e80030152440c889854d005a073c0e58039015a08ac042c085049502a6889854d005a0f940c7809d000a1bd404a409d8006096204ac13102ad019e033814f0411023e0d986150c1642140d28f7c8117003c0ad816111520c4c2a6881b22be158a044c4db21b9007e5768197053e2902000c01f00010026004800080ff1bc4000407b8582000203cd1e3000101de542800080eb46a4000406d8f1e0002035d0c10001019e8c3800080c314b4000405b8a26000202bc52f0001014e359800080a314c4000404d88da0002025c5430001011e2a08000807f00b43a1403382fe08747a2402d8dea215a013c5c5044900762d0910305da0a2200ac6b50001003e21c81e8801b0554005c153035d001635f8001800a003c005837500020e8400e802d02d2022400a92ec8003040c036815f00160004002800d05be02fc01382d911a64a94019836b007e039c2c080cb0a4900fe006858f019615d2019c00f0385005607d8146800300140068137031a005435b812700024a94035832a8063169c017c0332225005635b818d001a04dc000812f0c9a003c00a8003009a178c7d9400f801a04dc0c68003005e00fc3388031001e18b402380010c9a3eca007c031001e12dc02d846a806300fc135400f800a003c04480310265011e01f800d026e06341358001025d003e01f800e8067000c019403f807e000c0238549001a04dc0c680ad0ffa) (ReplayFast.packedGroup 4 0x3e006804d00d6003a008c04d002601ac008804d007e004a008c013002a013400883e5000a006400dc0490c16011200cc04d00220f9400180ae802b00240018fa10159004e026801107ca000c00d80150076004c026801107ca0014006818f0c1641ec0e28f7c802b0134008802c8027013400883e5002e0134009818f000a18540268003001a021a009c005009a000c00986070c2a08748204013809a063a008c0150f4a15340028009009a000c00b802f0022004c43486f5009200ac002401380520284305861500f2060483d4011a262023c027400580260014006804d0012000c05685c900220084092911d07ea018c0f58bf90b6a1b1c0288f288023013400280110032064c03580228033019c0024013800a01340354011800a0036004804d0061001e00381a50149001e7a3819f1e9500160268037223a003400e8005000600bc0108125000e00440c98ce3034200d489680b114b9004600e800d005e0084092804d223a00140048003019a01dc00c81011722066c572400188ea0002003c021024a01340028009000e0f9c008848b00da03340038013000620940564011809a001c00883e902e2008409280050066011c0004037801a00bc00e800e804701340458125000a00240118019019900be004804d005d008e026808b024a)) (q (ReplayFast.packedGroup 2 0x160008003019100060028009009a000c0568001000e00340578017003500360088009009a000c01780590e92155c404801e800f0004002804d000600342a6857d0b0600bc0478006801b013401240018012000c056804d001a01ac1fa8021024a003c01385c9002201341f187a51ba221ec02b816d0001) (ReplayFast.packedGroup 0 0x28125000e002c0008003016a08c405b4007812e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27570 : (runProg 6 (evenMask 217) (s27570,get4 s27570 0) p27570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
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
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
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
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h68 h72 h80 h84 h92 h102 h103 h108 h120 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s27570 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4160 u39 39) u103 103),Z7558,(R u1 Z4 1)⟩,⟨(R u20 Z1004 20),(R Z5038 u120 120),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1814 u103 103),(R Z5547 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6210,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z276 72),Z4374,Z7771,(R u72 Z276 72)⟩,⟨Z1190,Z5136,Z1190,Z1190⟩,⟨(R u44 Z2151 44),(R Z5654 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6475,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z519,(R (R Z4622 u39 39) u103 103),Z519,Z519⟩,⟨Z1386,(R (R Z5239 u39 39) u103 103),Z1386,Z1386⟩,⟨(R u45 Z2331 45),(R (R (R Z5753 u39 39) u102 102) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3496,Z6702,Z3496,Z3496⟩⟩,⟨⟨(R Z721 u80 80),Z4935,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1534 93),Z5449,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),Z5856,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3816,(R Z6875 u68 68),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4210,Z7618,(R u65 Z32 65)⟩,⟨(R u93 Z1088 93),Z5061,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1833 44),(R Z5568 u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2865 u64 64),Z6352,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u72 Z334 72),Z4466,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u20 Z1214 20),(R (R (R Z5157 u39 39) u102 102) u103 103),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u44 Z2198 44),(R Z5675 u102 102),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3211,(R Z6518 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z554,(R (R Z4647 u39 39) u103 103),Z554,Z554⟩,⟨(R u20 Z1421 20),Z5262,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2383 45),(R Z5779 u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3591,(R Z6794 u68 68),Z3591,Z3591⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4971 u39 39) u103 103),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1581 93),Z5472,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2604 113),(R Z5978 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3868,Z7165,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4240 u120 120),Z7648,(R u65 Z71 65)⟩,⟨Z1125,(R (R Z5094 u39 39) u103 103),Z1125,Z1125⟩,⟨(R u109 Z1917 109),Z5597,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2972 u60 60),Z6390,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4524 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),Z5178,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2251 44),Z5700,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u128 (R Z3314 u120 120) 128),Z6556,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨Z573,Z4705,Z573,Z573⟩,⟨(R u93 Z1486 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u128 Z2469 128),(R Z5801 u102 102),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3641,(R Z6815 u68 68),Z3641,Z3641⟩⟩,⟨⟨(R u20 Z896 20),(R Z4993 u102 102),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u128 Z1647 128),Z5494,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2705,(R Z6016 u68 68),Z2705,Z2705⟩,⟨Z4050,Z7390,Z4050,Z4050⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4336 u102 102),(R Z7718 u92 92),(R Z139 u68 68)⟩,⟨Z1148,Z5114,Z1148,Z1148⟩,⟨Z2030,(R (R Z5625 u39 39) u103 103),Z2030,Z2030⟩,⟨(R u124 Z3026 124),Z6430,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z498,(R (R (R Z4589 u39 39) u102 102) u103 103),Z498,Z498⟩,⟨Z1353,Z5216,Z1353,Z1353⟩,⟨(R u109 Z2314 109),(R (R Z5727 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3359,Z6620,Z3359,Z3359⟩⟩,⟨⟨(R (R (R (R Z616 u68 68) u80 80) u92 92) u108 108),Z4915,(R (R (R (R Z616 u68 68) u80 80) u92 92) u108 108),(R (R (R (R Z616 u68 68) u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1502 29),(R Z5422 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2516 113),(R (R Z5826 u39 39) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3732,(R Z6839 u68 68),Z3732,Z3732⟩⟩,⟨⟨(R Z986 u84 84),Z5014,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1753,(R (R Z5524 u39 39) u103 103),Z1753,Z1753⟩,⟨Z2778,Z6084,Z2778,Z2778⟩,⟨Z4104,Z7510,Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4175 u120 120),Z7572,(R u65 Z20 65)⟩,⟨(R u20 Z1008 20),(R Z5043 u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u44 Z1820 44),(R Z5554 u102 102),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2843,Z6218,Z2843,Z2843⟩⟩,⟨⟨(R u72 Z287 72),(R Z4406 u120 120),Z7789,(R u72 Z287 72)⟩,⟨Z1197,(R (R Z5140 u39 39) u103 103),Z1197,Z1197⟩,⟨Z2170,(R Z5659 u120 120),Z2170,Z2170⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6482,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z536,(R (R Z4627 u39 39) u103 103),Z536,Z536⟩,⟨Z1406,Z5246,Z1406,Z1406⟩,⟨(R u45 Z2335 45),(R Z5759 u102 102),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3528,(R Z6748 u68 68),Z3528,Z3528⟩⟩,⟨⟨Z750,Z4954,Z750,Z750⟩,⟨Z1553,(R (R Z5456 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u113 Z2557 113),(R Z5864 u120 120),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3826,Z6954,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4222 u39 39) u103 103),Z7628,(R u1 Z37 1)⟩,⟨Z1107,(R (R Z5065 u39 39) u103 103),Z1107,Z1107⟩,⟨(R u44 Z1838 44),Z5575,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2927 113),(R Z6360 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z389 72),(R (R Z4482 u39 39) u103 103),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u72 Z1230 72),(R Z5163 u102 102),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2232,(R (R Z5680 u39 39) u103 103),Z2232,Z2232⟩,⟨Z3237,(R Z6526 u92 92),Z3237,Z3237⟩⟩,⟨⟨Z558,(R Z4660 u120 120),Z558,Z558⟩,⟨(R u20 Z1430 20),(R (R (R Z5277 u39 39) u102 102) u103 103),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2395 45),(R Z5785 u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3596,(R Z6800 u68 68),Z3596,Z3596⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4975 u120 120),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u93 Z1591 93),(R Z5476 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2614 113),(R (R Z5986 u68 68) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3876,Z7233,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4250,Z7673,(R u1 Z90 1)⟩,⟨Z1133,Z5101,Z1133,Z1133⟩,⟨Z1930,Z5602,Z1930,Z1930⟩,⟨Z2979,Z6403,Z2979,Z2979⟩⟩,⟨⟨Z471,Z4532,Z471,Z471⟩,⟨Z1311,(R Z5183 u120 120),Z1311,Z1311⟩,⟨(R u44 Z2260 44),Z5707,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3324,Z6578,Z3324,Z3324⟩⟩,⟨⟨(R u16 Z577 16),(R Z4718 u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1490 93),Z5296,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2498 49),(R (R Z5807 u102 102) u120 120),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3647,(R Z6821 u68 68),Z3647,Z3647⟩⟩,⟨⟨(R Z930 u84 84),Z4997,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5499 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2719 113),(R Z6024 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z4062,Z7493,Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4343,Z7733,(R u1 Z195 1)⟩,⟨Z1160,Z5121,Z1160,Z1160⟩,⟨Z2047,(R (R Z5630 u39 39) u103 103),Z2047,Z2047⟩,⟨(R u124 Z3032 124),(R Z6450 u92 92),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z502,(R Z4593 u102 102),Z502,Z502⟩,⟨(R Z1357 u92 92),Z5221,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2318 109),Z5732,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3384,Z6660,Z3384,Z3384⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4920,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5427 u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2522,(R (R Z5831 u39 39) u103 103),Z2522,Z2522⟩,⟨Z3739,(R Z6844 u68 68),Z3739,Z3739⟩⟩,⟨⟨(R u20 Z992 20),(R (R (R Z5021 u39 39) u102 102) u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1761 u102 102),Z5531,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z6126 u92 92),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,⟨Z4118,(R Z7517 u92 92),Z4118,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4195,(R Z7578 u92 92),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z5049,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,(R (R Z5559 u39 39) u103 103),Z1825,Z1825⟩,⟨Z2850,Z6254,Z2850,Z2850⟩⟩,⟨⟨Z314,Z4426,Z7833,Z314⟩,⟨Z1201,Z5146,Z1201,Z1201⟩,⟨Z2182,Z5665,Z2182,Z2182⟩,⟨(R Z3179 u64 64),(R Z6496 u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z543,(R (R Z4632 u39 39) u103 103),Z543,Z543⟩,⟨(R Z1410 u92 92),Z5251,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2339 45),(R (R (R Z5764 u39 39) u103 103) u120 120),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3536,(R (R Z6753 u68 68) u92 92),Z3536,Z3536⟩⟩,⟨⟨(R Z774 u80 80),Z4960,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1557 29),(R Z5460 u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2578 49),(R Z5956 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3843,Z6996,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4228,(R Z7638 u92 92),(R u1 Z42 1)⟩,⟨Z1116,(R Z5069 u120 120),Z1116,Z1116⟩,⟨Z1856,Z5580,Z1856,Z1856⟩,⟨Z2942,Z6368,Z2942,Z2942⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),Z4506,(R u72 (R Z402 u68 68) 72),(R u72 (R Z402 u68 68) 72)⟩,⟨Z1254,(R (R Z5167 u39 39) u103 103),Z1254,Z1254⟩,⟨(R Z2237 u108 108),(R (R Z5685 u39 39) u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z6536,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z562,(R Z4678 u120 120),Z562,Z562⟩,⟨(R u29 Z1471 29),(R (R Z5281 u102 102) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2412 109),(R (R (R Z5791 u39 39) u102 102) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3617,(R Z6806 u68 68),Z3617,Z3617⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4982 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1595 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2628,(R Z5994 u68 68),Z2628,Z2628⟩,⟨Z3880,Z7312,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4315,(R Z7688 u92 92),(R u1 Z103 1)⟩,⟨Z1139,Z5105,Z1139,Z1139⟩,⟨Z1937,Z5612,Z1937,Z1937⟩,⟨(R u124 Z2987 124),Z6410,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z485,Z4546,Z485,Z485⟩,⟨Z1328,(R Z5189 u120 120),Z1328,Z1328⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R (R Z5717 u39 39) u102 102) u103 103),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3331,Z6586,Z3331,Z3331⟩⟩,⟨⟨(R u16 Z582 16),Z4906,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1494 93),Z5301,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2508 113),(R Z5816 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3675,(R Z6826 u68 68),Z3675,Z3675⟩⟩,⟨⟨Z934,(R Z5003 u102 102),Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5505 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2737,(R Z6058 u92 92),Z2737,Z2737⟩,⟨Z4079,(R Z7501 u92 92),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4354 u120 120),Z7738,(R u65 Z232 65)⟩,⟨Z1171,Z5126,Z1171,Z1171⟩,⟨(R u45 Z2084 45),Z5636,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3042,Z6458,Z3042,Z3042⟩⟩,⟨⟨Z506,(R Z4599 u102 102),Z506,Z506⟩,⟨Z1362,(R (R Z5227 u39 39) u103 103),Z1362,Z1362⟩,⟨(R u109 Z2322 109),Z5737,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3452,Z6674,Z3452,Z3452⟩⟩,⟨⟨Z671,Z4926,Z671,Z671⟩,⟨(R u29 Z1510 29),(R (R Z5435 u39 39) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2528 49),(R Z5839 u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3767,(R Z6851 u68 68),Z3767,Z3767⟩⟩,⟨⟨(R u20 Z996 20),(R Z5028 u102 102),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1787 u39 39),Z5536,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2791,Z6150,Z2791,Z2791⟩,⟨Z4130,Z7531,Z4130,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4202,(R Z7583 u92 92),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),Z5056,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1829 44),(R (R Z5564 u39 39) u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2859,Z6274,Z2859,Z2859⟩⟩,⟨⟨(R u72 Z328 72),Z4450,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u20 Z1206 20),Z5152,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z2186 u108 108),Z5670,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3183,(R Z6510 u92 92),Z3183,Z3183⟩⟩,⟨⟨Z547,(R (R Z4642 u39 39) u103 103),Z547,Z547⟩,⟨(R u20 Z1415 20),Z5257,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2361 109),Z5769,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3572,(R Z6767 u68 68),Z3572,Z3572⟩⟩,⟨⟨(R u16 Z781 16),Z4965,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1567 29),Z5466,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2590 49),(R Z5966 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3855,Z7083,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4234,Z7643,(R u65 Z67 65)⟩,⟨Z1120,Z5090,Z1120,Z1120⟩,⟨(R (R Z1868 u68 68) u108 108),Z5587,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2965,Z6382,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),(R Z4518 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1281 93),Z5172,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2243 44),(R Z5689 u120 120),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z6548,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R u44 Z569 44),Z4691,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1477 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,(R Z5796 u102 102),Z2435,Z2435⟩,⟨Z3633,(R Z6810 u68 68),Z3633,Z3633⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4986,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1618 16),(R (R Z5487 u39 39) u103 103),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u124 Z2668 124),(R Z6008 u68 68),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3884,(R Z7344 u92 92),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4327,(R Z7699 u92 92),(R u65 Z127 65)⟩,⟨Z1144,Z5109,Z1144,Z1144⟩,⟨Z1946,(R Z5618 u102 102),Z1946,Z1946⟩,⟨Z2997,Z6420,Z2997,Z2997⟩⟩,⟨⟨Z491,Z4570,Z491,Z491⟩,⟨Z1333,Z5211,Z1333,Z1333⟩,⟨(R u45 Z2305 45),(R Z5723 u102 102),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3351,Z6608,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z612 u68 68) u80 80) u92 92),Z4911,(R (R (R Z612 u68 68) u80 80) u92 92),(R (R (R Z612 u68 68) u80 80) u92 92)⟩,⟨(R u93 Z1498 93),(R Z5308 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2512 113),(R (R Z5821 u39 39) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3726,(R (R Z6833 u68 68) u92 92),Z3726,Z3726⟩⟩,⟨⟨Z980,Z5007,Z980,Z980⟩,⟨Z1733,(R (R Z5513 u39 39) u103 103),Z1733,Z1733⟩,⟨Z2752,Z6070,Z2752,Z2752⟩,⟨(R (R Z4091 u39 39) u103 103),Z7506,(R (R Z4091 u39 39) u103 103),(R (R Z4091 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨Z267,Z4364,Z7754,Z267⟩,⟨Z1179,(R (R Z5130 u39 39) u103 103),Z1179,Z1179⟩,⟨(R u109 Z2122 109),Z5645,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3080 124),Z6470,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z510,(R Z4616 u102 102),Z510,Z510⟩,⟨Z1370,(R Z5231 u120 120),Z1370,Z1370⟩,⟨(R u109 Z2326 109),(R Z5743 u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3462,Z6682,Z3462,Z3462⟩⟩,⟨⟨Z715,Z4930,Z715,Z715⟩,⟨(R u93 Z1530 93),Z5444,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2549 113),Z5846,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3794,(R Z6859 u68 68),Z3794,Z3794⟩⟩,⟨⟨(R u20 Z1000 20),(R (R (R Z5032 u39 39) u103 103) u120 120),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1800,(R Z5542 u102 102),Z1800,Z1800⟩,⟨Z2828,Z6186,Z2828,Z2828⟩,⟨Z4148,Z7543,Z4148,Z4148⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4170,Z7559,(R u1 Z5 1)⟩,⟨(R u20 Z1005 20),Z5040,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1815,Z5549,Z1815,Z1815⟩,⟨(R (R Z2837 u103 103) u120 120),Z6212,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z281,Z4378,Z7782,Z281⟩,⟨Z1193,Z5137,Z1193,Z1193⟩,⟨(R u44 Z2152 44),(R (R Z5655 u39 39) u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6476,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z522,(R (R Z4623 u39 39) u103 103),Z522,Z522⟩,⟨Z1400,Z5242,Z1400,Z1400⟩,⟨(R u45 Z2332 45),(R Z5754 u102 102),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3512,Z6704,Z3512,Z3512⟩⟩,⟨⟨Z722,Z4936,Z722,Z722⟩,⟨(R u93 Z1535 93),Z5452,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2554 113),(R Z5858 u120 120),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3821,(R Z6876 u68 68),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4211,Z7619,(R u65 Z34 65)⟩,⟨Z1091,Z5062,Z1091,Z1091⟩,⟨Z1834,Z5570,Z1834,Z1834⟩,⟨(R Z2866 u64 64),Z6354,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z352 u103 103),Z4467,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1216,(R Z5159 u102 102),Z1216,Z1216⟩,⟨(R u44 Z2199 44),(R (R Z5676 u102 102) u120 120),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3233 u64 64),(R Z6520 u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z555,(R (R Z4648 u39 39) u103 103),Z555,Z555⟩,⟨(R u20 Z1424 20),Z5263,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2385 45),Z5781,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3593,(R (R Z6795 u68 68) u92 92),Z3593,Z3593⟩⟩,⟨⟨(R u16 Z790 16),Z4972,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1582 93),(R (R (R Z5473 u39 39) u102 102) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2605 113),(R Z5980 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3873,Z7215,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4246,Z7654,(R Z87 u68 68)⟩,⟨Z1128,Z5097,Z1128,Z1128⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5599 u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u124 Z2973 124),Z6392,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z455,Z4527,Z455,Z455⟩,⟨Z1304,(R Z5179 u120 120),Z1304,Z1304⟩,⟨(R u44 Z2253 44),Z5701,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3318,Z6562,Z3318,Z3318⟩⟩,⟨⟨(R u44 Z574 44),Z4706,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1487 93),Z5292,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u128 Z2475 128),(R (R Z5803 u102 102) u120 120),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3642,(R (R Z6818 u68 68) u92 92),Z3642,Z3642⟩⟩,⟨⟨Z908,(R (R Z4994 u39 39) u103 103),Z908,Z908⟩,⟨(R (R Z1653 u80 80) u92 92),(R Z5495 u120 120),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2708 113),(R Z6018 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z4052,Z7489,Z4052,Z4052⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4338 u39 39) u103 103),(R Z7723 u92 92),(R u20 Z161 20)⟩,⟨Z1154,Z5116,Z1154,Z1154⟩,⟨Z2041,(R (R Z5626 u39 39) u103 103),Z2041,Z2041⟩,⟨(R u124 Z3028 124),Z6432,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z499,(R (R (R Z4590 u39 39) u102 102) u103 103),Z499,Z499⟩,⟨(R Z1354 u92 92),Z5217,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2315 109),(R (R (R Z5728 u39 39) u103 103) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3373,Z6624,Z3373,Z3373⟩⟩,⟨⟨(R (R (R (R Z617 u68 68) u80 80) u92 92) u108 108),Z4916,(R (R (R (R Z617 u68 68) u80 80) u92 92) u108 108),(R (R (R (R Z617 u68 68) u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1503 29),(R (R Z5423 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2517 113),(R (R Z5827 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3733,(R Z6840 u68 68),Z3733,Z3733⟩⟩,⟨⟨Z988,Z5016,Z988,Z988⟩,⟨Z1758,Z5525,Z1758,Z1758⟩,⟨(R (R Z2781 u102 102) u120 120),Z6088,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,⟨(R Z4106 u120 120),(R Z7512 u92 92),(R Z4106 u120 120),(R Z4106 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4176 u120 120),Z7573,(R u65 Z21 65)⟩,⟨(R u20 Z1009 20),Z5045,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1821,(R (R Z5555 u102 102) u120 120),Z1821,Z1821⟩,⟨Z2844,Z6238,Z2844,Z2844⟩⟩,⟨⟨Z290,Z4414,Z7803,Z290⟩,⟨Z1198,Z5142,Z1198,Z1198⟩,⟨Z2171,Z5661,Z2171,Z2171⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6484,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z539,(R (R Z4628 u39 39) u103 103),Z539,Z539⟩,⟨(R Z1407 u92 92),Z5247,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2336 45),(R Z5760 u102 102),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3530,(R Z6750 u68 68),Z3530,Z3530⟩⟩,⟨⟨(R Z771 u80 80),Z4955,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1554 29),Z5457,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2558 113),Z5868,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3827,(R Z6971 u92 92),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4223 u39 39) u103 103),(R Z7633 u92 92),(R u1 Z38 1)⟩,⟨Z1108,Z5066,Z1108,Z1108⟩,⟨Z1845,Z5576,Z1845,Z1845⟩,⟨(R u113 Z2928 113),Z6362,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z395 72),(R (R Z4483 u39 39) u103 103),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u72 Z1235 72),(R Z5164 u102 102),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2233,(R (R Z5681 u39 39) u103 103),Z2233,Z2233⟩,⟨(R u128 Z3242 128),(R Z6528 u92 92),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z559,Z4668,Z559,Z559⟩,⟨(R Z1436 u60 60),(R Z5278 u102 102),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u45 Z2398 45),Z5788,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3613,(R Z6801 u68 68),Z3613,Z3613⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4977,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u93 Z1592 93),(R Z5479 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2615 113),(R (R Z5988 u68 68) u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3877,(R Z7243 u92 92),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4251,Z7678,(R u1 Z91 1)⟩,⟨Z1134,Z5102,Z1134,Z1134⟩,⟨Z1931,Z5603,Z1931,Z1931⟩,⟨(R u124 Z2984 124),Z6404,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z475,Z4534,Z475,Z475⟩,⟨Z1315,Z5185,Z1315,Z1315⟩,⟨(R (R u44 Z2263 44) u60 60),(R (R Z5709 u39 39) u103 103),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3325,Z6580,Z3325,Z3325⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4730,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u93 Z1491 93),Z5297,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2505 49),(R Z5809 u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3649,(R Z6823 u68 68),Z3649,Z3649⟩⟩,⟨⟨(R Z931 u84 84),(R Z4998 u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5501,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2720 113),Z6046,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z4063,Z7495,Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4346,Z7735,(R u65 Z221 65)⟩,⟨Z1167,Z5122,Z1167,Z1167⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5631 u39 39) u103 103),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u124 Z3033 124),(R Z6452 u92 92),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z503,(R Z4595 u102 102),Z503,Z503⟩,⟨Z1358,Z5223,Z1358,Z1358⟩,⟨(R u109 Z2319 109),Z5733,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3385,Z6664,Z3385,Z3385⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4922,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),Z5429,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2523 49),(R (R (R Z5833 u39 39) u103 103) u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3756,(R Z6845 u68 68),Z3756,Z3756⟩⟩,⟨⟨(R u20 Z993 20),(R Z5022 u102 102),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1762,(R Z5533 u102 102),Z1762,Z1762⟩,⟨(R (R Z2786 u102 102) u120 120),Z6132,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,⟨Z4119,(R Z7518 u92 92),Z4119,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4198,(R Z7579 u92 92),(R u65 Z25 65)⟩,⟨(R u29 Z1057 29),Z5050,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u44 Z1826 44),(R (R Z5560 u39 39) u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2852,Z6256,Z2852,Z2852⟩⟩,⟨⟨Z317,Z4427,Z7835,Z317⟩,⟨(R u20 Z1202 20),Z5147,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z2183 u108 108),Z5666,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3180 u64 64),(R Z6498 u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z544,(R (R (R Z4634 u39 39) u103 103) u120 120),Z544,Z544⟩,⟨(R Z1411 u92 92),Z5253,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2356 109),(R (R Z5766 u39 39) u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3540,(R Z6755 u68 68),Z3540,Z3540⟩⟩,⟨⟨Z776,Z4961,Z776,Z776⟩,⟨(R u29 Z1564 29),Z5462,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2586 49),(R Z5958 u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3848,Z7022,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4230,(R Z7639 u92 92),(R u1 Z44 1)⟩,⟨Z1117,Z5071,Z1117,Z1117⟩,⟨(R Z1865 u108 108),(R Z5582 u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2946,Z6378,Z2946,Z2946⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4510,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u29 Z1255 29),(R (R (R Z5168 u39 39) u103 103) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2238 u108 108),(R (R Z5686 u39 39) u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u128 Z3293 128),Z6538,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z563,(R Z4679 u120 120),Z563,Z563⟩,⟨(R u29 Z1472 29),(R Z5283 u102 102),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2420 109),(R (R (R (R Z5792 u39 39) u102 102) u103 103) u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3619,(R (R Z6807 u68 68) u92 92),Z3619,Z3619⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4983 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1604,(R (R Z5483 u39 39) u103 103),Z1604,Z1604⟩,⟨(R u20 Z2647 20),(R Z5996 u68 68),(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3881,(R Z7332 u92 92),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4318,(R Z7689 u92 92),(R u1 Z104 1)⟩,⟨Z1140,(R Z5106 u102 102),Z1140,Z1140⟩,⟨Z1940,(R Z5613 u120 120),Z1940,Z1940⟩,⟨(R u124 Z2988 124),Z6412,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z486,(R Z4556 u102 102),Z486,Z486⟩,⟨Z1329,Z5192,Z1329,Z1329⟩,⟨(R u45 Z2297 45),(R Z5718 u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3335,Z6588,Z3335,Z3335⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4907,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u93 Z1495 93),(R Z5303 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2509 113),(R (R Z5817 u39 39) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3677,(R (R Z6829 u68 68) u92 92),Z3677,Z3677⟩⟩,⟨⟨Z936,(R (R Z5004 u39 39) u103 103),Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5508,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2748,(R Z6060 u92 92),Z2748,Z2748⟩,⟨Z4080,Z7502,Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4355 u120 120),Z7742,(R u65 Z233 65)⟩,⟨Z1172,Z5127,Z1172,Z1172⟩,⟨(R u109 Z2110 109),Z5637,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3044,Z6460,Z3044,Z3044⟩⟩,⟨⟨Z507,(R (R Z4606 u102 102) u120 120),Z507,Z507⟩,⟨Z1364,Z5228,Z1364,Z1364⟩,⟨(R u109 Z2323 109),Z5738,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3456,Z6676,Z3456,Z3456⟩⟩,⟨⟨(R u16 Z682 16),Z4927,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1527 93),Z5438,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2530 49),Z5841,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3769,(R Z6852 u68 68),Z3769,Z3769⟩⟩,⟨⟨(R u20 Z997 20),(R (R Z5029 u39 39) u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1788 u39 39),Z5537,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2794,Z6154,Z2794,Z2794⟩,⟨Z4134,Z7534,Z4134,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4203,(R Z7584 u92 92),(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),Z5058,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,(R (R Z5565 u39 39) u103 103),Z1830,Z1830⟩,⟨(R Z2861 u64 64),Z6282,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4454 u120 120),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u20 Z1208 20),(R Z5153 u120 120),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R Z2188 u108 108),Z5671,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u128 Z3195 128),(R Z6512 u92 92),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z548,(R (R Z4643 u39 39) u103 103),Z548,Z548⟩,⟨Z1416,Z5258,Z1416,Z1416⟩,⟨(R u109 Z2362 109),(R Z5770 u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3575,(R (R Z6768 u68 68) u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u16 Z783 16),Z4967,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1568 29),Z5468,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2591 49),(R Z5968 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3856,Z7087,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4236,Z7644,(R u65 Z68 65)⟩,⟨Z1121,Z5091,Z1121,Z1121⟩,⟨(R (R Z1869 u68 68) u108 108),Z5588,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R Z2967 u60 60),Z6384,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4519 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),Z5173,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2244 44),Z5691,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z6550,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4694 u120 120),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1483 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u44 (R u16 Z2442 16) 44),(R Z5797 u102 102),(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3635,(R Z6812 u68 68),Z3635,Z3635⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4987 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1623 16),Z5488,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6010 u68 68),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3885,(R Z7347 u92 92),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4332,(R Z7700 u92 92),(R u65 Z128 65)⟩,⟨Z1145,Z5110,Z1145,Z1145⟩,⟨Z1947,(R Z5620 u102 102),Z1947,Z1947⟩,⟨Z2999,Z6426,Z2999,Z2999⟩⟩,⟨⟨Z492,Z4572,Z492,Z492⟩,⟨Z1341,(R Z5213 u102 102),Z1341,Z1341⟩,⟨(R u45 Z2309 45),(R Z5724 u102 102),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3352,Z6610,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R Z4912 u102 102),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1499 93),(R Z5309 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2513 113),(R (R Z5822 u39 39) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3727,(R (R Z6834 u68 68) u92 92),Z3727,Z3727⟩⟩,⟨⟨(R Z983 u84 84),(R Z5008 u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1734,Z5516,Z1734,Z1734⟩,⟨Z2754,Z6072,Z2754,Z2754⟩,⟨(R (R Z4092 u39 39) u103 103),Z7507,(R (R Z4092 u39 39) u103 103),(R (R Z4092 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4366,Z7755,(R Z269 u8 8)⟩,⟨Z1180,Z5131,Z1180,Z1180⟩,⟨Z2133,Z5646,Z2133,Z2133⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6472,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z511,(R Z4618 u102 102),Z511,Z511⟩,⟨Z1375,Z5233,Z1375,Z1375⟩,⟨(R u109 Z2328 109),Z5745,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3465,Z6684,Z3465,Z3465⟩⟩,⟨⟨(R Z718 u80 80),Z4931,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),(R Z5848 u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3799,(R Z6869 u68 68),Z3799,Z3799⟩⟩,⟨⟨(R u20 Z1001 20),(R (R Z5034 u39 39) u103 103),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1811,(R (R Z5543 u39 39) u103 103),Z1811,Z1811⟩,⟨Z2831,(R Z6192 u92 92),Z2831,Z2831⟩,⟨(R Z4156 u102 102),Z7544,(R Z4156 u102 102),(R Z4156 u102 102)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4172,(R Z7567 u92 92),(R u1 Z18 1)⟩,⟨(R u20 Z1006 20),Z5041,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1817 u103 103),(R (R (R Z5551 u39 39) u102 102) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6214,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4390 u39 39) u103 103),Z7783,(R u72 Z284 72)⟩,⟨Z1195,Z5138,Z1195,Z1195⟩,⟨Z2156,Z5656,Z2156,Z2156⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6478,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z525,(R (R Z4624 u39 39) u103 103),Z525,Z525⟩,⟨Z1402,(R Z5243 u120 120),Z1402,Z1402⟩,⟨(R u45 Z2333 45),(R Z5756 u102 102),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3521,(R Z6726 u68 68),Z3521,Z3521⟩⟩,⟨⟨Z724,Z4952,Z724,Z724⟩,⟨(R u93 Z1536 93),Z5453,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2555 113),(R Z5859 u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3823,(R Z6906 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z35,Z4212,Z7623,Z35⟩,⟨Z1095,Z5063,Z1095,Z1095⟩,⟨(R u44 Z1835 44),Z5571,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2893,Z6356,Z2893,Z2893⟩⟩,⟨⟨(R u72 Z382 72),Z4470,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u20 Z1219 20),(R Z5160 u102 102),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2229,(R Z5678 u102 102),Z2229,Z2229⟩,⟨(R Z3234 u64 64),(R Z6522 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z556,Z4652,Z556,Z556⟩,⟨Z1425,(R Z5264 u120 120),Z1425,Z1425⟩,⟨(R u45 Z2386 45),Z5782,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3594,(R Z6796 u68 68),Z3594,Z3594⟩⟩,⟨⟨(R u16 Z793 16),Z4973,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1583 93),(R Z5474 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2612 113),(R Z5982 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3874,(R Z7216 u92 92),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z88,Z4247,Z7655,Z88⟩,⟨Z1131,(R Z5098 u120 120),Z1131,Z1131⟩,⟨Z1927,(R (R Z5600 u39 39) u103 103),Z1927,Z1927⟩,⟨(R u124 Z2975 124),Z6394,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z459,Z4528,Z459,Z459⟩,⟨Z1307,Z5181,Z1307,Z1307⟩,⟨(R u44 Z2255 44),(R Z5703 u120 120),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3319,Z6564,Z3319,Z3319⟩⟩,⟨⟨(R u44 Z575 44),(R Z4714 u120 120),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1488 93),Z5293,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z5805 u102 102),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3644,(R Z6819 u68 68),Z3644,Z3644⟩⟩,⟨⟨Z926,Z4995,Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5497,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2713 113),(R Z6020 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z4054,(R Z7490 u92 92),Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4339 u39 39) u103 103),(R Z7725 u92 92),(R Z163 u8 8)⟩,⟨Z1155,(R Z5118 u102 102),Z1155,Z1155⟩,⟨Z2042,(R (R Z5627 u39 39) u103 103),Z2042,Z2042⟩,⟨(R u124 Z3029 124),Z6434,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z500,(R (R (R Z4591 u39 39) u102 102) u103 103),Z500,Z500⟩,⟨(R Z1355 u92 92),(R Z5218 u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2316 109),(R (R Z5730 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3375,Z6654,Z3375,Z3375⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4917 u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1504 29),Z5425,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2519 113),(R (R (R Z5828 u39 39) u103 103) u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3735,(R Z6842 u68 68),Z3735,Z3735⟩⟩,⟨⟨(R u20 Z990 20),(R Z5017 u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1759 u102 102),Z5527,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2782 u120 120),Z6114,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨(R Z4107 u120 120),(R Z7514 u92 92),(R Z4107 u120 120),(R Z4107 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4182,Z7574,(R u65 Z22 65)⟩,⟨(R u20 Z1011 20),Z5046,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1822,(R Z5557 u102 102),Z1822,Z1822⟩,⟨Z2846,Z6246,Z2846,Z2846⟩⟩,⟨⟨(R Z298 u102 102),Z4418,Z7808,(R Z298 u102 102)⟩,⟨Z1199,Z5143,Z1199,Z1199⟩,⟨Z2179,Z5662,Z2179,Z2179⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6486,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z541,(R (R Z4630 u39 39) u103 103),Z541,Z541⟩,⟨(R Z1408 u92 92),(R Z5249 u102 102),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2337 45),(R (R Z5762 u39 39) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3531,(R Z6751 u68 68),Z3531,Z3531⟩⟩,⟨⟨(R Z772 u80 80),(R Z4957 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1555 29),Z5458,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,(R Z5871 u120 120),Z2575,Z2575⟩,⟨Z3829,(R Z6982 u92 92),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4224 u39 39) u103 103),(R Z7634 u92 92),(R u1 Z39 1)⟩,⟨Z1111,Z5067,Z1111,Z1111⟩,⟨Z1847,(R Z5577 u120 120),Z1847,Z1847⟩,⟨(R u113 Z2933 113),Z6364,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z4494,(R (R u72 (R Z400 u68 68) 72) u80 80),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨(R u72 Z1241 72),(R (R Z5165 u39 39) u103 103),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2235,(R (R Z5682 u39 39) u103 103),Z2235,Z2235⟩,⟨(R u128 Z3246 128),Z6533,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z560,Z4671,Z560,Z560⟩,⟨(R u29 Z1469 29),(R Z5279 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2409 109),(R (R (R Z5789 u39 39) u102 102) u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3614,(R Z6802 u68 68),Z3614,Z3614⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4978,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u93 Z1593 93),(R Z5480 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2616 113),(R Z5990 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3878,(R Z7244 u92 92),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4252,Z7680,(R u1 Z92 1)⟩,⟨Z1136,Z5103,Z1136,Z1136⟩,⟨Z1934,(R (R Z5609 u39 39) u103 103),Z1934,Z1934⟩,⟨(R u124 Z2985 124),(R Z6406 u92 92),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z478,Z4536,Z478,Z478⟩,⟨Z1316,Z5186,Z1316,Z1316⟩,⟨(R (R u44 Z2266 44) u60 60),Z5712,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3326,Z6582,Z3326,Z3326⟩⟩,⟨⟨(R u44 Z580 44),Z4732,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1492 93),Z5298,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2506 113),(R Z5810 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3651,(R Z6824 u68 68),Z3651,Z3651⟩⟩,⟨⟨(R Z932 u84 84),Z5001,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5502,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2731,Z6050,Z2731,Z2731⟩,⟨Z4074,Z7496,Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4347,Z7736,(R u65 Z226 65)⟩,⟨Z1169,(R Z5123 u120 120),Z1169,Z1169⟩,⟨(R u72 Z2074 72),Z5632,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 Z3034 124),Z6454,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z504,(R Z4596 u102 102),Z504,Z504⟩,⟨(R Z1359 u92 92),Z5224,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2320 109),(R Z5734 u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3413,Z6668,Z3413,Z3413⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4923,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),Z5433,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2524 49),(R (R (R Z5834 u39 39) u103 103) u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3763,(R Z6848 u68 68),Z3763,Z3763⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z5025 u102 102) u120 120),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1763 u102 102),(R (R Z5534 u39 39) u103 103),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2787,Z6146,Z2787,Z2787⟩,⟨Z4122,(R Z7519 u92 92),Z4122,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4199,(R Z7580 u92 92),(R u65 Z26 65)⟩,⟨Z1065,(R Z5052 u120 120),Z1065,Z1065⟩,⟨(R u44 Z1827 44),(R (R Z5561 u39 39) u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2853,Z6258,Z2853,Z2853⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4435 u102 102),Z7844,(R (R Z322 u8 8) u39 39)⟩,⟨Z1203,(R Z5148 u102 102),Z1203,Z1203⟩,⟨(R Z2184 u108 108),Z5667,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3181 u64 64),(R Z6500 u92 92),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z545,(R (R (R Z4635 u39 39) u103 103) u120 120),Z545,Z545⟩,⟨Z1412,(R Z5254 u120 120),Z1412,Z1412⟩,⟨(R u109 Z2358 109),(R (R Z5767 u39 39) u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3564,(R Z6758 u68 68),Z3564,Z3564⟩⟩,⟨⟨(R u16 Z778 16),(R Z4962 u120 120),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1565 29),(R Z5464 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2587 49),(R Z5962 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3849,Z7028,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4231,(R Z7640 u92 92),(R u1 Z45 1)⟩,⟨Z1118,Z5072,Z1118,Z1118⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5583 u120 120),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2952,Z6380,Z2952,Z2952⟩⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),Z4515,(R (R u72 (R Z404 u68 68) 72) u80 80),(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨(R u29 Z1266 29),(R (R Z5170 u39 39) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2239 u108 108),Z5687,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z6540,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z564,(R Z4680 u120 120),Z564,Z564⟩,⟨(R u29 Z1473 29),(R Z5284 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2421 109),(R (R (R Z5794 u39 39) u102 102) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3620,(R Z6808 u68 68),Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4984,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,(R (R (R Z5484 u39 39) u103 103) u120 120),Z1606,Z1606⟩,⟨(R Z2649 u60 60),(R Z6000 u68 68),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3882,Z7338,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4322,(R Z7691 u92 92),(R u65 Z125 65)⟩,⟨Z1142,(R (R Z5107 u39 39) u103 103),Z1142,Z1142⟩,⟨Z1943,Z5616,Z1943,Z1943⟩,⟨Z2990,Z6414,Z2990,Z2990⟩⟩,⟨⟨Z488,(R (R Z4559 u39 39) u103 103),Z488,Z488⟩,⟨Z1330,Z5208,Z1330,Z1330⟩,⟨(R u45 Z2299 45),(R Z5719 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3337,Z6590,Z3337,Z3337⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4909,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u93 Z1496 93),Z5305,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2510 113),(R (R Z5818 u39 39) u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3691,(R (R Z6830 u68 68) u92 92),Z3691,Z3691⟩⟩,⟨⟨(R u20 Z941 20),Z5005,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1712,Z5510,Z1712,Z1712⟩,⟨Z2749,Z6062,Z2749,Z2749⟩,⟨(R Z4087 u102 102),Z7503,(R Z4087 u102 102),(R Z4087 u102 102)⟩⟩⟩,⟨⟨⟨Z244,(R Z4356 u120 120),Z7743,Z244⟩,⟨Z1173,Z5128,Z1173,Z1173⟩,⟨(R u109 Z2116 109),Z5638,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3051,Z6462,Z3051,Z3051⟩⟩,⟨⟨Z508,(R (R Z4608 u102 102) u120 120),Z508,Z508⟩,⟨Z1368,Z5229,Z1368,Z1368⟩,⟨(R u109 Z2324 109),(R Z5739 u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3458,Z6678,Z3458,Z3458⟩⟩,⟨⟨Z696,(R Z4928 u102 102),Z696,Z696⟩,⟨(R u93 Z1528 93),(R Z5439 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2531 49),Z5842,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3773,(R Z6853 u68 68),Z3773,Z3773⟩⟩,⟨⟨(R u20 Z998 20),(R (R Z5030 u39 39) u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1789,(R Z5538 u120 120),Z1789,Z1789⟩,⟨Z2796,Z6156,Z2796,Z2796⟩,⟨Z4136,Z7540,Z4136,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4206,(R Z7585 u92 92),(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),Z5059,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,Z5566,Z1831,Z1831⟩,⟨(R Z2862 u64 64),Z6286,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4455 u120 120),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1210,Z5155,Z1210,Z1210⟩,⟨Z2189,(R (R (R Z5672 u39 39) u102 102) u103 103),Z2189,Z2189⟩,⟨(R u128 Z3198 128),(R Z6514 u92 92),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z550,(R (R Z4644 u39 39) u103 103),Z550,Z550⟩,⟨(R u20 Z1418 20),(R Z5259 u102 102),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2365 109),Z5773,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3585,(R Z6775 u68 68),Z3585,Z3585⟩⟩,⟨⟨(R u16 Z784 16),Z4968,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1569 29),(R Z5469 u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2602 113),(R Z5974 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3861,(R Z7107 u92 92),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4238 u120 120),Z7646,(R u65 Z69 65)⟩,⟨Z1122,Z5092,Z1122,Z1122⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z5590 u39 39) u103 103),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R Z2969 u60 60),Z6386,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4522 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),(R Z5174 u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2246 44),Z5693,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u128 Z3306 128),Z6552,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4696 u120 120),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1484 93),(R (R (R Z5288 u39 39) u103 103) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 (R u16 Z2448 16) 44),(R (R Z5798 u102 102) u120 120),(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨Z3637,(R Z6813 u68 68),Z3637,Z3637⟩⟩,⟨⟨Z883,Z4990,Z883,Z883⟩,⟨(R Z1628 u64 64),Z5489,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2681,(R Z6012 u68 68),Z2681,Z2681⟩,⟨Z3886,(R Z7349 u92 92),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4333 u102 102),(R Z7702 u92 92),(R u65 Z129 65)⟩,⟨Z1146,(R Z5111 u120 120),Z1146,Z1146⟩,⟨Z1948,(R (R Z5621 u102 102) u120 120),Z1948,Z1948⟩,⟨Z3018,Z6428,Z3018,Z3018⟩⟩,⟨⟨Z496,(R Z4576 u120 120),Z496,Z496⟩,⟨Z1343,(R (R Z5214 u39 39) u103 103),Z1343,Z1343⟩,⟨(R u45 Z2312 45),(R (R Z5725 u39 39) u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3353,Z6612,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z4913 u39 39) u103 103),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1500,Z5312,Z1500,Z1500⟩,⟨(R u113 Z2514 113),(R (R Z5823 u39 39) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3729,(R (R Z6835 u68 68) u92 92),Z3729,Z3729⟩⟩,⟨⟨(R Z984 u84 84),Z5011,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1735,Z5521,Z1735,Z1735⟩,⟨Z2757,Z6078,Z2757,Z2757⟩,⟨Z4098,Z7508,Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4367,Z7761,(R Z270 u8 8)⟩,⟨Z1181,Z5132,Z1181,Z1181⟩,⟨Z2136,(R Z5648 u120 120),Z2136,Z2136⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6473,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z512,(R Z4619 u102 102),Z512,Z512⟩,⟨Z1381,Z5234,Z1381,Z1381⟩,⟨Z2329,(R Z5748 u120 120),Z2329,Z2329⟩,⟨Z3470,Z6690,Z3470,Z3470⟩⟩,⟨⟨(R Z719 u80 80),Z4932,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1532 93),Z5447,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2551 113),(R Z5849 u120 120),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3801,(R Z6870 u68 68),Z3801,Z3801⟩⟩,⟨⟨(R u20 Z1002 20),(R (R Z5035 u39 39) u103 103),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1812 u103 103),Z5544,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6193,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨(R (R Z4158 u39 39) u103 103),Z7552,(R (R Z4158 u39 39) u103 103),(R (R Z4158 u39 39) u103 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4174 u120 120),Z7568,(R u65 Z19 65)⟩,⟨(R u20 Z1007 20),Z5042,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1818,(R Z5553 u102 102),Z1818,Z1818⟩,⟨Z2841,Z6216,Z2841,Z2841⟩⟩,⟨⟨(R u72 Z285 72),Z4402,Z7787,(R u72 Z285 72)⟩,⟨Z1196,(R Z5139 u102 102),Z1196,Z1196⟩,⟨Z2161,Z5658,Z2161,Z2161⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6480,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z531,(R (R Z4626 u39 39) u103 103),Z531,Z531⟩,⟨Z1403,Z5245,Z1403,Z1403⟩,⟨(R u45 Z2334 45),(R (R Z5757 u102 102) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3527,(R Z6739 u68 68),Z3527,Z3527⟩⟩,⟨⟨(R u16 Z729 16),Z4953,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1552,(R Z5455 u102 102),Z1552,Z1552⟩,⟨(R u113 Z2556 113),Z5862,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3824,(R Z6948 u92 92),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4219 u102 102),Z7625,(R u1 Z36 1)⟩,⟨Z1101,(R Z5064 u102 102),Z1101,Z1101⟩,⟨(R u44 Z1836 44),Z5572,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2895 49),(R Z6358 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4478 u102 102),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1229,(R (R Z5161 u102 102) u120 120),Z1229,Z1229⟩,⟨Z2230,(R Z5679 u102 102),Z2230,Z2230⟩,⟨(R Z3235 u64 64),(R Z6524 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z557,(R Z4659 u120 120),Z557,Z557⟩,⟨(R u20 Z1427 20),(R (R Z5269 u39 39) u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2394 45),(R Z5784 u120 120),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3595,(R Z6798 u68 68),Z3595,Z3595⟩⟩,⟨⟨(R u16 Z796 16),Z4974,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1590 93),(R Z5475 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2613 113),(R Z5984 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3875,(R Z7227 u92 92),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4248,Z7662,(R u1 Z89 1)⟩,⟨Z1132,Z5100,Z1132,Z1132⟩,⟨Z1928,Z5601,Z1928,Z1928⟩,⟨(R u124 Z2976 124),Z6402,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z466,Z4531,Z466,Z466⟩,⟨Z1309,Z5182,Z1309,Z1309⟩,⟨(R u44 Z2257 44),(R Z5704 u120 120),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3320,Z6572,Z3320,Z3320⟩⟩,⟨⟨(R u16 Z576 16),(R Z4716 u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1489 93),(R Z5294 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2492 49),(R Z5806 u102 102),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3645,(R Z6820 u68 68),Z3645,Z3645⟩⟩,⟨⟨Z927,Z4996,Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5498,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2714 113),(R Z6022 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z4056,Z7491,Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4340 u39 39) u103 103),(R Z7728 u92 92),Z194⟩,⟨Z1158,(R (R Z5119 u39 39) u103 103),Z1158,Z1158⟩,⟨Z2044,(R (R (R Z5628 u39 39) u103 103) u120 120),Z2044,Z2044⟩,⟨(R u124 Z3031 124),Z6436,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z501,(R (R (R Z4592 u39 39) u102 102) u103 103),Z501,Z501⟩,⟨(R Z1356 u92 92),Z5220,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2317 109),(R (R Z5731 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3382,Z6656,Z3382,Z3382⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4919,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),Z5426,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2521 113),(R (R Z5830 u39 39) u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3738,(R Z6843 u68 68),Z3738,Z3738⟩⟩,⟨⟨(R u20 Z991 20),Z5020,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1760 u102 102),Z5530,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6118,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,⟨Z4114,(R Z7516 u92 92),Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4194,Z7575,(R u65 Z23 65)⟩,⟨Z1042,(R Z5047 u120 120),Z1042,Z1042⟩,⟨(R u44 Z1823 44),(R Z5558 u102 102),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2847,(R Z6250 u92 92),Z2847,Z2847⟩⟩,⟨⟨Z300,Z4422,Z7810,Z300⟩,⟨Z1200,(R Z5144 u120 120),Z1200,Z1200⟩,⟨Z2180,(R (R Z5664 u39 39) u103 103),Z2180,Z2180⟩,⟨Z3158,(R Z6494 u92 92),Z3158,Z3158⟩⟩,⟨⟨Z542,(R (R Z4631 u39 39) u103 103),Z542,Z542⟩,⟨(R Z1409 u92 92),(R (R Z5250 u39 39) u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2338 45),(R (R Z5763 u39 39) u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3533,(R Z6752 u68 68),Z3533,Z3533⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4958 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1556 29),Z5459,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2576 49),(R Z5954 u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3830,(R Z6987 u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4227,(R Z7637 u92 92),(R u1 Z41 1)⟩,⟨Z1114,Z5068,Z1114,Z1114⟩,⟨Z1850,Z5579,Z1850,Z1850⟩,⟨(R u113 Z2934 113),Z6366,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),(R Z4498 u120 120),(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z5166 u39 39) u103 103),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R Z2236 u108 108),(R (R (R Z5683 u39 39) u103 103) u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3263,Z6534,Z3263,Z3263⟩⟩,⟨⟨Z561,Z4672,Z561,Z561⟩,⟨(R u29 Z1470 29),(R Z5280 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2411 109),(R (R (R Z5790 u39 39) u102 102) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3615,(R Z6803 u68 68),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4980,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2617 113),(R Z5992 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3879,Z7308,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4314,Z7683,(R u1 Z101 1)⟩,⟨Z1137,Z5104,Z1137,Z1137⟩,⟨Z1936,Z5610,Z1936,Z1936⟩,⟨(R u124 Z2986 124),(R Z6408 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z482,(R Z4538 u120 120),Z482,Z482⟩,⟨Z1322,(R Z5188 u120 120),Z1322,Z1322⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z5713 u120 120),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3328,Z6584,Z3328,Z3328⟩⟩,⟨⟨(R u44 Z581 44),Z4904,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1493 93),(R Z5299 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),(R (R Z5813 u102 102) u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3671,(R Z6825 u68 68),Z3671,Z3671⟩⟩,⟨⟨(R Z933 u84 84),Z5002,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5504 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2734,Z6054,Z2734,Z2734⟩,⟨Z4078,Z7498,Z4078,Z4078⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4350,Z7737,(R u65 Z227 65)⟩,⟨Z1170,Z5125,Z1170,Z1170⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R Z5634 u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u124 Z3035 124),Z6456,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z505,(R Z4598 u102 102),Z505,Z505⟩,⟨Z1360,(R Z5226 u102 102),Z1360,Z1360⟩,⟨(R u109 Z2321 109),Z5736,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3427,Z6673,Z3427,Z3427⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4924,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),(R Z5434 u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2525 49),(R (R Z5837 u39 39) u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3765,(R Z6850 u68 68),Z3765,Z3765⟩⟩,⟨⟨(R u20 Z995 20),(R Z5027 u102 102),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1765,Z5535,Z1765,Z1765⟩,⟨Z2789,Z6148,Z2789,Z2789⟩,⟨Z4124,Z7523,Z4124,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4200,(R Z7582 u92 92),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),(R Z5053 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,(R (R (R Z5562 u39 39) u103 103) u120 120),Z1828,Z1828⟩,⟨Z2856,Z6272,Z2856,Z2856⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4438 u39 39) u103 103),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1205,(R (R Z5149 u39 39) u103 103),Z1205,Z1205⟩,⟨(R Z2185 u108 108),(R Z5668 u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3182 u64 64),(R Z6504 u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z546,(R (R (R Z4636 u39 39) u103 103) u120 120),Z546,Z546⟩,⟨Z1414,Z5256,Z1414,Z1414⟩,⟨(R u109 Z2359 109),Z5768,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3566,(R Z6760 u68 68),Z3566,Z3566⟩⟩,⟨⟨(R u16 Z780 16),Z4964,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1566 29),(R (R Z5465 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2589 49),(R Z5964 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3854,Z7029,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4232,(R Z7641 u92 92),(R u65 Z66 65)⟩,⟨Z1119,Z5088,Z1119,Z1119⟩,⟨(R Z1867 u68 68),Z5586,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2963,Z6381,Z2963,Z2963⟩⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),Z4516,(R (R u72 (R Z405 u68 68) 72) u80 80),(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨(R u29 Z1267 29),(R (R Z5171 u39 39) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2240 u108 108),Z5688,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z6546,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z565,Z4686,Z565,Z565⟩,⟨(R u29 Z1474 29),(R (R Z5285 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2424 109),(R (R (R Z5795 u39 39) u102 102) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3632,(R Z6809 u68 68),Z3632,Z3632⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4985,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1612 16),(R (R Z5486 u39 39) u103 103),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u124 Z2662 124),(R Z6006 u68 68),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3883,Z7339,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4326,(R Z7694 u92 92),(R u65 Z126 65)⟩,⟨Z1143,Z5108,Z1143,Z1143⟩,⟨Z1945,(R (R (R Z5617 u39 39) u102 102) u103 103),Z1945,Z1945⟩,⟨Z2991,Z6416,Z2991,Z2991⟩⟩,⟨⟨Z489,(R (R Z4560 u39 39) u103 103),Z489,Z489⟩,⟨Z1332,Z5209,Z1332,Z1332⟩,⟨(R u45 Z2301 45),(R Z5720 u102 102),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3339,Z6594,Z3339,Z3339⟩⟩,⟨⟨(R u44 Z585 44),Z4910,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1497 93),Z5306,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z5819 u39 39) u103 103) u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3710,(R (R Z6831 u68 68) u92 92),Z3710,Z3710⟩⟩,⟨⟨Z979,Z5006,Z979,Z979⟩,⟨Z1723,Z5511,Z1723,Z1723⟩,⟨Z2750,Z6064,Z2750,Z2750⟩,⟨(R (R Z4090 u39 39) u103 103),Z7504,(R (R Z4090 u39 39) u103 103),(R (R Z4090 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨Z247,Z4362,Z7744,Z247⟩,⟨Z1175,(R Z5129 u102 102),Z1175,Z1175⟩,⟨(R u109 Z2121 109),(R Z5643 u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6464,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z509,(R Z4614 u102 102),Z509,Z509⟩,⟨Z1369,Z5230,Z1369,Z1369⟩,⟨(R u109 Z2325 109),Z5742,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3460,Z6680,Z3460,Z3460⟩⟩,⟨⟨Z714,(R (R Z4929 u39 39) u103 103),Z714,Z714⟩,⟨(R u93 Z1529 93),Z5441,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2532 49),Z5845,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3793,(R Z6857 u68 68),Z3793,Z3793⟩⟩,⟨⟨(R u20 Z999 20),(R (R Z5031 u39 39) u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1799,Z5541,Z1799,Z1799⟩,⟨(R Z2810 u39 39),Z6162,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z4146,Z7542,Z4146,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4208,Z7607,(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),Z5060,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1832 44),Z5567,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2864 u64 64),Z6350,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u72 Z332 72),Z4462,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u20 Z1212 20),Z5156,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u44 Z2197 44),(R Z5674 u102 102),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3209,(R Z6516 u92 92),Z3209,Z3209⟩⟩,⟨⟨Z551,(R (R Z4646 u39 39) u103 103),Z551,Z551⟩,⟨Z1419,(R (R Z5260 u39 39) u103 103),Z1419,Z1419⟩,⟨Z2382,(R Z5775 u120 120),Z2382,Z2382⟩,⟨Z3589,(R Z6793 u68 68),Z3589,Z3589⟩⟩,⟨⟨(R u16 Z787 16),(R Z4970 u102 102),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1580 93),Z5471,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2603 113),(R Z5976 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3866,Z7114,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4239 u120 120),Z7647,(R u65 Z70 65)⟩,⟨Z1124,(R Z5093 u102 102),Z1124,Z1124⟩,⟨(R u45 Z1879 45),Z5593,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2970 u60 60),Z6388,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4523 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),Z5177,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2249 44),Z5697,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z6554,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4702,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u93 Z1485 93),(R (R Z5290 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),(R Z5800 u102 102),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3639,(R Z6814 u68 68),Z3639,Z3639⟩⟩,⟨⟨(R u20 Z894 20),Z4991,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u128 Z1641 128),(R Z5490 u120 120),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u49 Z2682 49),(R Z6014 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨(R (R Z3942 u39 39) u103 103),(R Z7351 u92 92),(R (R Z3942 u39 39) u103 103),(R (R Z3942 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4334 u102 102),(R Z7703 u92 92),(R u65 Z130 65)⟩,⟨Z1147,Z5113,Z1147,Z1147⟩,⟨Z1950,(R Z5623 u102 102),Z1950,Z1950⟩,⟨(R Z3023 u60 60),Z6429,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z497,Z4587,Z497,Z497⟩,⟨Z1352,Z5215,Z1352,Z1352⟩,⟨(R u109 Z2313 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3355,Z6616,Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),Z4914,(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨(R u29 Z1501 29),Z5420,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2515 113),(R (R (R Z5824 u39 39) u103 103) u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3730,(R (R Z6836 u68 68) u92 92),Z3730,Z3730⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z5013 u39 39) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1736,Z5522,Z1736,Z1736⟩,⟨Z2769,Z6082,Z2769,Z2769⟩,⟨Z4102,Z7509,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u72 Z275 72),Z4370,Z7770,(R u72 Z275 72)⟩,⟨Z1183,Z5133,Z1183,Z1183⟩,⟨(R u44 Z2150 44),(R Z5649 u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z6474,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z518,(R Z4620 u102 102),Z518,Z518⟩,⟨Z1383,(R Z5238 u102 102),Z1383,Z1383⟩,⟨(R u45 Z2330 45),(R Z5749 u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3471,Z6694,Z3471,Z3471⟩⟩,⟨⟨(R Z720 u80 80),(R Z4933 u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1533 93),Z5448,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2552 113),Z5852,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3810,(R Z6874 u68 68),Z3810,Z3810⟩⟩,⟨⟨(R u20 Z1003 20),Z5037,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1813 u103 103),Z5546,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2835 u120 120),Z6204,(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨(R (R Z4159 u39 39) u103 103),Z7553,(R (R Z4159 u39 39) u103 103),(R (R Z4159 u39 39) u103 103)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27570 ok27570)
