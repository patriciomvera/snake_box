import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s23030 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 95667175669776) (lf 90119) (lf 90119)) (node (lf 1071961176664260750) (lf 7896071253637961613364) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 1130531063107223622) (lf 1761367) (lf 1761367)) (node (lf 65427854778423) (lf 9076861025044543668262) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1187857) (lf 9298077833243826683932) (lf 1187857) (lf 1187857)) (node (lf 135802102669491) (lf 14362001480) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 134148203610124) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 9002947965552190685254) (lf 3490077) (lf 3490077))) (node (node (lf 1286299) (lf 112160789856286) (lf 1286299) (lf 1286299)) (node (lf 8389107757) (lf 738675560569667598) (lf 8389107757) (lf 8389107757)) (node (lf 15906709733) (lf 7969885233938512265236) (lf 15906709733) (lf 15906709733)) (lf 3391835)) (node (node (lf 100616656707719) (lf 98967589650476) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162573) (lf 1130517866685792292) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855504637150434525356) (lf 936838887815643172) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 918828892922937388))) (node (node (node (lf 4764917767) (lf 123154966773776) (lf 4764917767) (lf 4764917767)) (node (lf 91882494649641645491191848) (lf 123157382692916) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8191327264458147414166) (lf 1130537660848177232) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852597305) (lf 1062963868517138480) (lf 7852597305) (lf 7852597305))) (node (node (lf 12013723795) (lf 131951865233436) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558569) (lf 14362001486) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353237) (lf 1099005860212703244) (lf 16980353237) (lf 16980353237)) (node (lf 3440941) (lf 8781695128555888640080) (lf 3440941) (lf 3440941))) (node (node (lf 999903581552459926) (lf 138549069316126) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309039) (lf 1062934733740933134) (lf 4228309039) (lf 4228309039)) (node (lf 7449927719) (lf 738672805482364950) (lf 7449927719) (lf 7449927719)) (lf 3342703)) (node (node (lf 57727649128485) (lf 8855355984270085161004) (lf 57727649128485) (lf 57727649128485)) (node (lf 100948774286038799349235726) (lf 1130517866820010022) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1974385) (lf 8560181053094384680996) (lf 1974385) (lf 1974385)) (lf 1135006073083625524))) (node (node (node (lf 1376390) (lf 756690504137375772) (lf 1376390) (lf 1376390)) (node (lf 64325255864357) (lf 123157516910646) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288969) (lf 1130538761970434152) (lf 6510288969) (lf 6510288969)) (node (lf 114852565098911132447113276) (lf 1099008059235991600) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 116560313417877) (lf 8855211861385427648542) (lf 116560313417877) (lf 116560313417877)) (node (lf 864792845495992488) (lf 138553498501216) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 123710025179345) (lf 7969741115451901263886) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408183) (lf 1153051261475323992) (lf 3408183) (lf 3408183))) (node (node (lf 532497) (lf 7084360464600666636328) (lf 532497) (lf 532497)) (node (lf 140750441922748) (lf 1130522263658627092) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258185) (lf 1062931982679670806) (lf 7047258185) (lf 7047258185)) (lf 3441021)) (node (node (lf 11611234443) (lf 819750794525327406) (lf 11611234443) (lf 11611234443)) (node (lf 53331750363153) (lf 138002668585008) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363565) (lf 1153040262869221412) (lf 141303419363565) (lf 141303419363565)) (lf 15033720928))) (node (node (node (lf 43433863553039) (lf 8264952078723155656732) (lf 43433863553039) (lf 43433863553039)) (node (lf 9002857885867424759956) (lf 9298167925027583557696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 104576584825608356753915930) (lf 1062930883167813644) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195139) (lf 9076770962947600744504) (lf 3195139) (lf 3195139))) (node (node (lf 963870385950048390) (lf 7527136360068471586846) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564827) (lf 138002668584972) (lf 1564827) (lf 1564827)) (node (lf 1925349) (lf 7674584206371291693076) (lf 1925349) (lf 1925349)) (lf 3342663)) (node (node (lf 125906229502117) (lf 8855446054063609479208) (lf 125906229502117) (lf 125906229502117)) (node (lf 15436792007) (lf 972862741730230294) (lf 15436792007) (lf 15436792007)) (node (lf 16040943819) (lf 9076770944255903072278) (lf 16040943819) (lf 16040943819)) (lf 1134996726765027356)) (node (node (lf 129753983303844) (lf 963865983540903982) (lf 129753983303844) (lf 129753983303844)) (node (lf 1744981) (lf 1130512370469748792) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 8560118003799113007142) (lf 16577880275) (lf 16577880275)) (lf 711647911196475408)))) (node (node (node (node (lf 1335431) (lf 105562780467216) (lf 1335431) (lf 1335431)) (node (lf 26941189365777) (lf 98961281581108) (lf 26941189365777) (lf 26941189365777)) (node (lf 65426780905495) (lf 1130534361642156102) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805928259766) (lf 1062950674377408560) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5435957263) (lf 1080949679992717340) (lf 5435957263) (lf 5435957263)) (node (lf 135802102669463) (lf 1008918473160114252) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321693) (lf 1062958370958917644) (lf 6510321693) (lf 6510321693)) (node (lf 3490079) (lf 8707836089169320017990) (lf 3490079) (lf 3490079))) (node (node (lf 1286173) (lf 10603839518) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 85221681004558) (lf 12953559197) (lf 12953559197)) (node (lf 16443613413) (lf 9002947938064399990804) (lf 16443613413) (lf 16443613413)) (lf 3440993)) (node (node (lf 8486322024707362447522) (lf 7527136367765052981292) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100344827939109294114947084) (lf 1062939682415673380) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 1071946878650023972) (lf 1957999) (lf 1957999)) (lf 1135001675037114412))) (node (node (node (lf 1368199) (lf 6346391615862070296604) (lf 1368199) (lf 1368199)) (node (lf 91882494649641645356941328) (lf 8265006136212335362102) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 9076798001593970114710) (lf 1130531064315183192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693418338862694456) (lf 1044953867785797680) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 3557007381) (lf 756691604051656734) (lf 3557007381) (lf 3557007381)) (node (lf 4362543157) (lf 117661971955796) (lf 4362543157) (lf 4362543157)) (node (lf 16980353181) (lf 6051198666989325418510) (lf 16980353181) (lf 16980353181)) (node (lf 3408175) (lf 1153051260938453072) (lf 3408175) (lf 3408175))) (node (node (lf 4362330141) (lf 774711500119310376) (lf 4362330141) (lf 4362330141)) (node (lf 12953575599) (lf 1130538755930636302) (lf 12953575599) (lf 12953575599)) (node (lf 16040927463) (lf 7969732112650693017622) (lf 16040927463) (lf 16040927463)) (lf 3457393)) (node (node (lf 11342766245) (lf 9298113870836938735660) (lf 11342766245) (lf 11342766245)) (node (lf 44535523156041) (lf 1130531060959739942) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856913489) (lf 9076689887159191650340) (lf 62129856913489) (lf 62129856913489)) (lf 1008911880586788928))) (node (node (node (lf 13624270987) (lf 92369446043676) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 12885491776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622509781) (lf 1130537662861443182) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445872513899808129212) (lf 1108016358136594480) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5838921751) (lf 8264925058224903012382) (lf 5838921751) (lf 5838921751)) (node (lf 105565532881064) (lf 137998641561612) (lf 105565532881064) (lf 105565532881064)) (node (lf 141302345474265) (lf 9076689875064563744782) (lf 141302345474265) (lf 141302345474265)) (node (lf 3473723) (lf 1153056759033544792) (lf 3473723) (lf 3473723))) (node (node (lf 303139) (lf 7896026211044618059816) (lf 303139) (lf 303139)) (node (lf 15369674957) (lf 1130537656821645332) (lf 15369674957) (lf 15369674957)) (node (lf 108807456308923179341512744) (lf 8781478923887937257494) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3383707)) (node (node (lf 1417261) (lf 8855256906177794457646) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461164236816) (lf 138004279394352) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303419363537) (lf 1153049058962374692) (lf 141303419363537) (lf 141303419363537)) (lf 5829873768000938803216))) (node (node (node (lf 81605370723237347941498886) (lf 7527136358968959959068) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1499191) (lf 138551351017536) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 891802890870751244) (lf 2056413) (lf 2056413)) (node (lf 3514795) (lf 9003056044246666379320) (lf 3514795) (lf 3514795))) (node (node (lf 5972877333) (lf 8265006123018195828766) (lf 5972877333) (lf 5972877333)) (node (lf 2056371) (lf 138004279394316) (lf 2056371) (lf 2056371)) (node (lf 1990887) (lf 9076536755975767752724) (lf 1990887) (lf 1990887)) (lf 3490125)) (node (node (lf 1026919682362613922) (lf 138549740404776) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 126458200121478) (lf 1062934734277804054) (lf 126458200121478) (lf 126458200121478)) (node (lf 62129722466349) (lf 9076870023447705403414) (lf 62129722466349) (lf 62129722466349)) (lf 1134996726899245086)) (node (node (lf 26941189316623) (lf 8265096203806836424750) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308438262711230484) (lf 1130533261190987832) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 8389566549) (lf 1153022670817132582) (lf 8389566549) (lf 8389566549)) (lf 6420223621556246741008)))) (node (node (node (node (lf 1409392645) (lf 9664266256) (lf 1409392645) (lf 1409392645)) (node (lf 35737416622097) (lf 8265060178308352278580) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311441748119) (lf 140754334302278) (lf 119311441748119) (lf 119311441748119)) (node (lf 1112522164304265398) (lf 140749836845104) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5436219409) (lf 116558702215196) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 117661435084876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369933) (lf 972891874627551244) (lf 8389369933) (lf 8389369933)) (node (lf 3260709) (lf 9076843028238220197958) (lf 3260709) (lf 3260709))) (node (node (lf 120956816408724) (lf 8265105202209998159902) (lf 120956816408724) (lf 120956816408724)) (node (lf 16980091061) (lf 1130512367651176462) (lf 16980091061) (lf 16980091061)) (node (lf 16443547813) (lf 9076843000750429503508) (lf 16443547813) (lf 16443547813)) (lf 3178857)) (node (node (lf 1384489) (lf 105564659515436) (lf 1384489) (lf 1384489)) (node (lf 15906513101) (lf 1130538757407031332) (lf 15906513101) (lf 15906513101)) (node (lf 132507192090799) (lf 7305739405685070168100) (lf 132507192090799) (lf 132507192090799)) (lf 11678277678))) (node (node (node (lf 13355835527) (lf 7526983236581629083676) (lf 13355835527) (lf 13355835527)) (node (lf 16308936883) (lf 12214403126) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348809) (lf 1130537661385048152) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072827) (lf 1108004263508508720) (lf 2072827) (lf 2072827))) (node (node (lf 83418980840616371454885892) (lf 92369580261406) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 466997) (lf 9298239993616737894484) (lf 466997) (lf 466997)) (node (lf 6376054863) (lf 6789140487533087719438) (lf 6376054863) (lf 6376054863)) (node (lf 3211569) (lf 1153055658985029712) (lf 3211569) (lf 3211569))) (node (node (lf 794655) (lf 94569274638376) (lf 794655) (lf 794655)) (node (lf 12819226783) (lf 738675560972320788) (lf 12819226783) (lf 12819226783)) (node (lf 16577847527) (lf 1153011674626949142) (lf 16577847527) (lf 16577847527)) (lf 3408249)) (node (node (lf 12416524453) (lf 8855446056262632734764) (lf 12416524453) (lf 12416524453)) (node (lf 62127843434569) (lf 1130537658029604902) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695729) (lf 8707800041680603316260) (lf 62129722695729) (lf 62129722695729)) (lf 1335368))) (node (node (node (lf 42334217707533) (lf 8264916049926136627228) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573461) (lf 1008911876090347584) (lf 134702322573461) (lf 134702322573461)) (node (lf 15034163412) (lf 140754334679156) (lf 15034163412) (lf 15034163412)) (node (lf 141304224555201) (lf 9076689898154307928120) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 118209782145171) (lf 7822230222052832739358) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178124558540946620442) (lf 91269867290636) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1013431976714764496) (lf 9076770939857856561166) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375425) (lf 1153051262549065832) (lf 3375425) (lf 3375425))) (node (node (lf 1400995) (lf 11274879016) (lf 1400995) (lf 1400995)) (node (lf 1867988) (lf 747682760361295894) (lf 1867988) (lf 1867988)) (node (lf 1080992019110461608) (lf 7969885235038023893014) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 810737552788455440)) (node (node (lf 59926672416805) (lf 8265006131814288850990) (lf 59926672416805) (lf 59926672416805)) (node (lf 132506252353681) (lf 130850138996784) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419314385) (lf 828753594659766310) (lf 141303419314385) (lf 141303419314385)) (lf 8264843985735028801552))) (node (node (node (lf 87420906365063) (lf 8265006121918684200988) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424633258023) (lf 123151745400904) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056415) (lf 1098968476816801804) (lf 2056415) (lf 2056415)) (node (lf 3244301) (lf 9003083065844430651448) (lf 3244301) (lf 3244301))) (node (node (lf 466965) (lf 86866653675550) (lf 466965) (lf 466965)) (node (lf 9224227824150015983770) (lf 138004682096652) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990819) (lf 891794094777827348) (lf 1990819) (lf 1990819)) (lf 3178833)) (node (node (lf 88858040197222780681601030) (lf 7895990184446622285868) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333810761) (lf 747687708499165220) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507057823949) (lf 7305658340891777351716) (lf 132507057823949) (lf 132507057823949)) (lf 810740302842593320)) (node (node (lf 91277957943850287122169894) (lf 9298167915131978907694) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916693) (lf 1130538758749208632) (lf 14295916693) (lf 14295916693)) (node (lf 139104664330421) (lf 9076734924254977064998) (lf 139104664330421) (lf 139104664330421)) (lf 7084324422609508073488)))) (node (node (node (node (lf 1543626759) (lf 1080943082922950672) (lf 1543626759) (lf 1543626759)) (node (lf 35737416605713) (lf 12080234548) (lf 35737416605713) (lf 35737416605713)) (node (lf 135804250415255) (lf 1130522267685158992) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986815065) (lf 1071965570347876400) (lf 7986815065) (lf 7986815065))) (node (node (lf 1543675923) (lf 8855446047466539712540) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 131955086458956) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 1107999865461932044) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 1153056757825585222) (lf 3227943) (lf 3227943))) (node (node (lf 2080563215) (lf 9298167906335885885470) (lf 2080563215) (lf 2080563215)) (node (lf 1564735) (lf 1130522263255973902) (lf 1564735) (lf 1564735)) (node (lf 7986815079) (lf 9076870022348193775636) (lf 7986815079) (lf 7986815079)) (lf 3342697)) (node (node (lf 31339370061863) (lf 1008900880974020652) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535523106831) (lf 1130504672680280102) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080995317913796782) (lf 8707691955289546227748) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 98966985883700))) (node (node (node (lf 11342585991) (lf 8855148809891132719132) (lf 11342585991) (lf 11342585991)) (node (lf 8929043885775664726162) (lf 12214452278) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 729175) (lf 1130533264412213352) (lf 729175) (lf 729175)) (node (lf 14020088513050675347548) (lf 1099005860212703280) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 117110136348821) (lf 7527046288075924013086) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288719541) (lf 131955757547606) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967038111) (lf 8560027918612425900046) (lf 14967038111) (lf 14967038111)) (node (lf 3391797) (lf 9076843038133824847960) (lf 3391797) (lf 3391797))) (node (node (lf 237585) (lf 7895990182247599030312) (lf 237585) (lf 237585)) (node (lf 141300197744825) (lf 137998641790996) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577781927) (lf 828744798566744086) (lf 16577781927) (lf 16577781927)) (lf 3219847)) (node (node (lf 1044936279962468516) (lf 138550008840236) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 62127843418185) (lf 138001057775664) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510795824) (lf 1153035864822644772) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 13691543628))) (node (node (node (lf 81000834017453136398098436) (lf 8264925057125391384604) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 134702591025317) (lf 116561118134336) (lf 134702591025317) (lf 134702591025317)) (node (lf 778323) (lf 891790796242665484) (lf 778323) (lf 778323)) (node (lf 141304157438144) (lf 8560262128882793775160) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 118209782145159) (lf 9297969747952281223198) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548443) (lf 138001057775628) (lf 1548443) (lf 1548443)) (node (lf 1153045214430691536) (lf 6051207677487115059220) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3547567) (lf 1153056760107286632) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414894044227608610) (lf 11274928168) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 56630687948871) (lf 828744803063103510) (lf 56630687948871) (lf 56630687948871)) (node (lf 131957033566376) (lf 7969930271034297679894) (lf 131957033566376) (lf 131957033566376)) (lf 810737553593761820)) (node (node (lf 90673421238059478307651596) (lf 963865983540854830) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430150867) (lf 135250333057072) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731804368) (lf 1071947978161651750) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 6420178585559972954128))) (node (node (node (lf 711647915559436422) (lf 954848888547246108) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93696104703966975552176150) (lf 1135023662652096584) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728667) (lf 101158828245004) (lf 1728667) (lf 1728667)) (node (lf 3326223) (lf 1153056756886061112) (lf 3326223) (lf 3326223))) (node (node (lf 1261056277933637652) (lf 7896125284738862252062) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4094074925) (lf 17181138956) (lf 4094074925) (lf 4094074925)) (node (lf 7852597349) (lf 1098959680723877908) (lf 7852597349) (lf 7852597349)) (lf 3490133)) (node (node (lf 88859811120685952352403462) (lf 95669054717996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772262603) (lf 1130504672546062372) (lf 15772262603) (lf 15772262603)) (node (lf 132507057627309) (lf 9002758795676143108132) (lf 132507057627309) (lf 132507057627309)) (lf 810742501865848876)) (node (node (lf 131403384938639) (lf 7084369478396991160372) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564368533) (lf 1130517868967493702) (lf 14564368533) (lf 14564368533)) (node (lf 1103514964915290292) (lf 1153040263003439142) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 783705504831881232))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 98965710602256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176664227982) (lf 8265006135112823734324) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254343) (lf 1062958374113345606) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805995245751) (lf 1153052357631524902) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1140973581) (lf 112160655638556) (lf 1140973581) (lf 1140973581)) (node (lf 135802505339063) (lf 15033172040) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321749) (lf 17180262412) (lf 6510321749) (lf 6510321749)) (node (lf 3359007) (lf 9076734941847163109446) (lf 3359007) (lf 3359007))) (node (node (lf 1302683) (lf 963857187447881758) (lf 1302683) (lf 1302683)) (node (lf 8389107741) (lf 1130493675953225742) (lf 8389107741) (lf 8389107741)) (node (lf 16443580645) (lf 9002902902068126203924) (lf 16443580645) (lf 16443580645)) (lf 3318163)) (node (node (lf 100617059360903) (lf 7084369473998944649260) (lf 100617059360903) (lf 100617059360903)) (node (lf 12249124504285802504266) (lf 1130522264732368932) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 9298240007368015970476) (lf 972867685371478052) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 94568939372588))) (node (node (node (lf 4765048839) (lf 131951059927056) (lf 4765048839) (lf 4765048839)) (node (lf 91882494582086001678942224) (lf 9298239976024551850036) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798002144061571222) (lf 1130538760359821392) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852466233) (lf 1071971067906097200) (lf 7852466233) (lf 7852466233))) (node (node (lf 14161207443) (lf 138548935098396) (lf 14161207443) (lf 14161207443)) (node (lf 4362543159) (lf 15033172046) (lf 4362543159) (lf 4362543159)) (node (lf 14832803997) (lf 140753058463756) (lf 14832803997) (lf 14832803997)) (node (lf 3457325) (lf 9076843033735778336848) (lf 3457325) (lf 3457325))) (node (node (lf 999903581552459918) (lf 6420241649148895789096) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309023) (lf 1130533258372415502) (lf 4228309023) (lf 4228309023)) (node (lf 7986798663) (lf 6789140491931134230550) (lf 7986798663) (lf 7986798663)) (lf 3375473)) (node (node (lf 57728185999397) (lf 112161729380396) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465358) (lf 972868789379727398) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946281) (lf 8707755005684329529380) (lf 62129856946281) (lf 62129856946281)) (lf 12080930868))) (node (node (node (lf 1376400) (lf 7527028272577902870556) (lf 1376400) (lf 1376400)) (node (lf 64325255864341) (lf 131953610063926) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288969) (lf 140754334580840) (lf 6510288969) (lf 6510288969)) (node (lf 141304224719085) (lf 1108015258624950320) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1237015) (lf 9297933719155262193694) (lf 1237015) (lf 1237015)) (node (lf 105565532897460) (lf 138554572243056) (lf 105565532897460) (lf 105565532897460)) (node (lf 141302345490649) (lf 1153012773601722382) (lf 141302345490649) (lf 141302345490649)) (node (lf 3359035) (lf 9076870059731589120088) (lf 3359035) (lf 3359035))) (node (node (lf 794641) (lf 8264952085320225423400) (lf 794641) (lf 794641)) (node (lf 140750441922744) (lf 1044920335634071572) (lf 140750441922744) (lf 140750441922744)) (node (lf 7584161865) (lf 1107967979624464406) (lf 7584161865) (lf 7584161865)) (lf 3473789)) (node (node (lf 15772000427) (lf 819750794927980590) (lf 15772000427) (lf 15772000427)) (node (lf 101553901283135817486237712) (lf 118757658394672) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192107217) (lf 8707908128071660404772) (lf 132507192107217) (lf 132507192107217)) (lf 1135039058432458864))) (node (node (node (lf 43433863536651) (lf 9297969746852769595420) (lf 43433863536651) (lf 43433863536651)) (node (lf 9002839869819446395028) (lf 123158187999296) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827037) (lf 1098959680723648524) (lf 1827037) (lf 1827037)) (node (lf 3219847) (lf 1153040264211398712) (lf 3219847) (lf 3219847))) (node (node (lf 963870386419851398) (lf 864777995108745246) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056383) (lf 118757658394636) (lf 2056383) (lf 2056383)) (node (lf 1990885) (lf 8560027921910960783380) (lf 1990885) (lf 1990885)) (lf 3375433)) (node (node (lf 810742502202319010) (lf 9298167911833444024360) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14362927238) (lf 1130522263792844822) (lf 14362927238) (lf 14362927238)) (node (lf 1941613) (lf 9076843001849941131286) (lf 1941613) (lf 1941613)) (lf 10940022812)) (node (node (lf 129754989961386) (lf 1008901980485697582) (lf 129754989961386) (lf 129754989961386)) (node (lf 12544308438262711230546) (lf 1130517868027969592) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16577880243) (lf 8707691956389057855526) (lf 16577880243) (lf 16577880243)) (lf 8264852992934283558928)))) (node (node (node (node (lf 1204363) (lf 79170072281104) (lf 1204363) (lf 1204363)) (node (lf 62125695688749) (lf 954862082686779444) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151126) (lf 1130537660177088582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805928128694) (lf 1071957873766367280) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 44533509398543) (lf 10469621788) (lf 44533509398543) (lf 44533509398543)) (node (lf 135801968320663) (lf 1080976068271784012) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820749) (lf 1098987168514752524) (lf 6241820749) (lf 6241820749)) (node (lf 3178789) (lf 8781623065464292442182) (lf 3178789) (lf 3178789))) (node (node (lf 1946329101) (lf 8855392005370522796062) (lf 1946329101) (lf 1946329101)) (node (lf 16980123837) (lf 137998239137806) (lf 16980123837) (lf 16980123837)) (node (lf 1941733) (lf 9076734914359372414996) (lf 1941733) (lf 1941733)) (lf 3473761)) (node (node (lf 8486285992611741450374) (lf 7896071249239915102252) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124504285802504204) (lf 1130533259848810532) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 62129856700463) (lf 1098968476816900132) (lf 62129856700463) (lf 62129856700463)) (lf 11544059948))) (node (node (node (lf 1630343) (lf 6420178592157042720796) (lf 1630343) (lf 1630343)) (node (lf 3691421747) (lf 8855301946572114755638) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 1062968269717995608) (lf 1777753) (lf 1777753)) (node (lf 1693418338057388088) (lf 1062968266563715120) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 5704491029) (lf 8264898036627138740254) (lf 5704491029) (lf 5704491029)) (node (lf 4362543157) (lf 8855446078252865290324) (lf 4362543157) (lf 4362543157)) (node (lf 6510338135) (lf 6051207674188580175886) (lf 6510338135) (lf 6510338135)) (node (lf 3457327) (lf 9076870055333542608976) (lf 3457327) (lf 3457327))) (node (node (lf 6509813789) (lf 7895981175048344272936) (lf 6509813789) (lf 6509813789)) (node (lf 12953575583) (lf 140747018035214) (lf 12953575583) (lf 12953575583)) (node (lf 16577798375) (lf 8560027923010472411158) (lf 16577798375) (lf 16577798375)) (lf 3482023)) (node (node (lf 12416524455) (lf 116559775957036) (lf 12416524455) (lf 12416524455)) (node (lf 53331750412365) (lf 1062940781927301158) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913457) (lf 1153030367264423972) (lf 62129856913457) (lf 62129856913457)) (lf 1135012670153392192))) (node (node (node (lf 909820593553129611) (lf 774704902646890524) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 93091568025198314593222676) (lf 8265060184905422045248) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159866687700) (lf 1130538762373087342) (lf 123159866687700) (lf 123159866687700)) (node (lf 9335178535360133824700) (lf 140753461166128) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 47832447049751) (lf 95668115193886) (lf 47832447049751) (lf 47832447049751)) (node (lf 499739) (lf 137998775795724) (lf 499739) (lf 499739)) (node (lf 141302345474257) (lf 9076734911060837531662) (lf 141302345474257) (lf 141302345474257)) (node (lf 3506491) (lf 8781713156148537688168) (lf 3506491) (lf 3506491))) (node (node (lf 319523) (lf 8264961092519480180776) (lf 319523) (lf 319523)) (node (lf 15302557900) (lf 1130538756333289492) (lf 15302557900) (lf 15302557900)) (node (lf 132506789404841) (lf 9076626829067826954262) (lf 132506789404841) (lf 132506789404841)) (lf 734172510832263184)) (node (node (lf 59926403964965) (lf 100067235512366) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353741) (lf 129752774836272) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347177) (lf 9076861023945032040484) (lf 141303419347177) (lf 141303419347177)) (lf 6346382602065745772560))) (node (node (node (lf 81605370723245044590043142) (lf 864776895597117468) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 31339772698647) (lf 112155421147208) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810587) (lf 936838887815544844) (lf 1810587) (lf 1810587)) (node (lf 3547567) (lf 9076843020541638803512) (lf 3547567) (lf 3547567))) (node (node (lf 466967) (lf 8855301933377975222302) (lf 466967) (lf 466967)) (node (lf 1400987) (lf 129752774836236) (lf 1400987) (lf 1400987)) (node (lf 1892515) (lf 1153011674492731412) (lf 1892515) (lf 1892515)) (lf 3359055)) (node (node (lf 1026919682631049378) (lf 7084333445201925619756) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852103) (lf 1130534358420930582) (lf 48933703852103) (lf 48933703852103)) (node (lf 68726792233005) (lf 1153056754604359702) (lf 68726792233005) (lf 68726792233005)) (lf 10940039198)) (node (node (lf 61026184060967) (lf 116559910174766) (lf 61026184060967) (lf 61026184060967)) (node (lf 14564368595) (lf 1130534360702631992) (lf 14564368595) (lf 14564368595)) (node (lf 8389566517) (lf 7969885243834116915238) (lf 8389566517) (lf 8389566517)) (lf 6715371526736136437776)))) (node (node (node (node (lf 2483134469) (lf 918813494055895056) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446959) (lf 8855355988668131672116) (lf 62126769446959) (lf 62126769446959)) (node (lf 122610110881943) (lf 972891874627551259) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913385) (lf 936857579513495600) (lf 7986913385) (lf 7986913385))) (node (node (lf 14026940559) (lf 8855401011470265925660) (lf 14026940559) (lf 14026940559)) (node (lf 9076626847213796245654) (lf 8855446073854818779212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241755165) (lf 1062963868517138444) (lf 6241755165) (lf 6241755165)) (node (lf 3309861) (lf 9076861042636729712710) (lf 3309861) (lf 3309861))) (node (node (lf 990895282651873428) (lf 9298122870339612098590) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12684992669) (lf 936833944174329870) (lf 12684992669) (lf 12684992669)) (node (lf 1876133) (lf 9003074038853966594068) (lf 1876133) (lf 1876133)) (lf 3211625)) (node (node (lf 26940786663461) (lf 918828887084433452) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906611405) (lf 140754334023716) (lf 15906611405) (lf 15906611405)) (node (lf 132507192058031) (lf 7674674287159932289060) (lf 132507192058031) (lf 132507192058031)) (lf 864790095440904244))) (node (node (node (lf 11208417415) (lf 711654508266242076) (lf 11208417415) (lf 11208417415)) (node (lf 12282388627) (lf 8265060179407863906358) (lf 12282388627) (lf 12282388627)) (node (lf 6510288983) (lf 1130538760896692312) (lf 6510288983) (lf 6510288983)) (node (lf 2056435) (lf 140751984590896) (lf 2056435) (lf 2056435))) (node (node (lf 99516339626131) (lf 6420241643651337650206) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543145) (lf 131955623329876) (lf 4362543145) (lf 4362543145)) (node (lf 6375989279) (lf 7305649321597894688782) (lf 6375989279) (lf 6375989279)) (node (lf 3244337) (lf 8707908156658962727000) (lf 3244337) (lf 3244337))) (node (node (lf 4362330129) (lf 6715398561528040243240) (lf 4362330129) (lf 4362330129)) (node (lf 1581121) (lf 1130493676355878932) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 747680004737122326) (lf 16040911047) (lf 16040911047)) (lf 3424633)) (node (node (lf 128105521160357) (lf 9298167914032467279916) (lf 128105521160357) (lf 128105521160357)) (node (lf 62128917192783) (lf 1130538757541249062) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 8781587017975575740452) (lf 62129722499121) (lf 62129722499121)) (lf 1008918477656555596))) (node (node (node (lf 42334217805837) (lf 8855211860285916020764) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447589) (lf 12885540928) (lf 103916265447589) (lf 103916265447589)) (node (lf 761939) (lf 140754334695542) (lf 761939) (lf 761939)) (node (lf 141303419248833) (lf 1153030368606601272) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 100615985488007) (lf 7896017198347805163550) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564861) (lf 137999849668620) (lf 1564861) (lf 1564861)) (node (lf 1153045214564942040) (lf 8707908115977032499214) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408193) (lf 1153052362060709992) (lf 3408193) (lf 3408193))) (node (node (lf 1466531) (lf 8265060171711282511912) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 1130494776001740822) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461608) (lf 8560181045397803286550) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 1134996725959720976)) (node (node (lf 59926672416781) (lf 8855301942174068244526) (lf 59926672416781) (lf 59926672416781)) (node (lf 131956429430988) (lf 138004682096688) (lf 131956429430988) (lf 131956429430988)) (node (lf 1153054011731837160) (lf 936839987327270950) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 8855139796094808195088))) (node (node (node (lf 96216999387271) (lf 8855301932278463594524) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424633159703) (lf 639048) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826971) (lf 891803990382395404) (lf 1826971) (lf 1826971)) (node (lf 3293453) (lf 1153052358839484472) (lf 3293453) (lf 3293453))) (node (node (lf 729109) (lf 1080950779504295966) (lf 729109) (lf 729109)) (node (lf 1548349) (lf 134150821412876) (lf 1548349) (lf 1548349)) (node (lf 1089999768121016482) (lf 936830091722620948) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3244369)) (node (node (lf 88859811120685952419553314) (lf 8264925065921484406828) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1477237858288345158) (lf 1130494776941264932) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 132507057823917) (lf 7674593222366639472676) (lf 132507057823917) (lf 132507057823917)) (lf 1134999476013858856)) (node (node (lf 91277957943850287122169870) (lf 123156980039726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832836821) (lf 140749837656120) (lf 14832836821) (lf 14832836821)) (node (lf 1135041812513980628) (lf 8560262118987189125158) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 8855211853688846254096)))) (node (node (node (node (lf 2617368583) (lf 9664315408) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446957) (lf 8265096207105371308084) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976533143) (lf 1130531063778312272) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986815033) (lf 1098987168514752560) (lf 7986815033) (lf 7986815033))) (node (node (lf 10134659219) (lf 9298167905236374257692) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 138552156323916) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 1044953867785797644) (lf 16980386013) (lf 16980386013)) (node (lf 3309863) (lf 8781623070961850581072) (lf 3309863) (lf 3309863))) (node (node (lf 86441664369572064459407374) (lf 123155906297886) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 1044920335231418382) (lf 4362592311) (lf 4362592311)) (node (lf 7047274567) (lf 9076897043945958047764) (lf 7047274567) (lf 7047274567)) (lf 3195245)) (node (node (lf 57727649128487) (lf 1080958476085690412) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028331806735) (lf 891803996086911014) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957436268718) (lf 9002839860469435924516) (lf 131957436268718) (lf 131957436268718)) (lf 954862087988478004))) (node (node (node (lf 11275468934) (lf 9297870667660967264284) (lf 11275468934) (lf 11275468934)) (node (lf 1482805) (lf 8265096208204882935862) (lf 1482805) (lf 1482805)) (node (lf 6510288981) (lf 1130534363923857512) (lf 6510288981) (lf 6510288981)) (node (lf 14020088513050675347516) (lf 1108013059601662000) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 98966516703378) (lf 774706002561171486) (lf 98966516703378) (lf 98966516703378)) (node (lf 101717107974313) (lf 138552827412566) (lf 101717107974313) (lf 101717107974313)) (node (lf 1843297) (lf 8781388847497343172622) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 1153049062452035672) (lf 3424565) (lf 3424565))) (node (node (lf 532509) (lf 8264925063722461151272) (lf 532509) (lf 532509)) (node (lf 141300197728441) (lf 1130504671472320532) (lf 141300197728441) (lf 141300197728441)) (node (lf 15503777959) (lf 891795194289455126) (lf 15503777959) (lf 15503777959)) (lf 3375485)) (node (node (lf 1400875) (lf 8264952088618760306734) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 108862053597232) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488242360368) (lf 8560262117887677497380) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 1135023665269669972))) (node (node (node (lf 1171471) (lf 8855220867485170778140) (lf 1171471) (lf 1171471)) (node (lf 134702591025301) (lf 8265105220901695832128) (lf 134702591025301) (lf 134702591025301)) (node (lf 680011) (lf 1062927584632881164) (lf 680011) (lf 680011)) (node (lf 1157563658807279808) (lf 8707836081472738623544) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 819742003734659206) (lf 98966650126366) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056381) (lf 108862053597196) (lf 2056381) (lf 2056381)) (node (lf 843877) (lf 738671705970737172) (lf 843877) (lf 843877)) (node (lf 3162439) (lf 9076870070726705397868) (lf 3162439) (lf 3162439))) (node (node (lf 88255274378863047984037892) (lf 8265096200508301541416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 1130504671606538262) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449976939) (lf 9076734915458884042774) (lf 7449976939) (lf 7449976939)) (lf 89620667236380)) (node (node (lf 130303739125925) (lf 1080959575597318190) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916691) (lf 138005219033136) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011597586640) (lf 1107976775717486630) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 7084261372214724771856))) (node (node (node (lf 783713206245908618) (lf 1080949679992668188) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93696104730989123407757334) (lf 14227767368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056395) (lf 108856349163532) (lf 2056395) (lf 2056395)) (node (lf 3277077) (lf 7969930297422576746566) (lf 3277077) (lf 3277077))) (node (node (lf 237595) (lf 8265060166213724373022) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 17181925388) (lf 4094074909) (lf 4094074909)) (node (lf 7047258149) (lf 140747420860436) (lf 7047258149) (lf 7047258149)) (lf 3359063)) (node (node (lf 100617059377319) (lf 7527082324569524437036) (lf 100617059377319) (lf 100617059377319)) (node (lf 13758980235) (lf 891802896575283236) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 1153012775078117412) (lf 139104127393965) (lf 139104127393965)) (lf 819749701120606252)) (node (node (lf 855780147877691534) (lf 8264961099116549947444) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771093) (lf 972886381565771846) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041811574325428) (lf 8707908129171172032550) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 783705505234534416))))) (node (node (node (node (node (lf 1138823) (lf 8265006115321614434320) (lf 1138823) (lf 1138823)) (node (lf 26941189365801) (lf 9298023803242437673012) (lf 26941189365801) (lf 26941189365801)) (node (lf 48934106488855) (lf 1130533262130511942) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805189939383) (lf 1153055656166457382) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 26939175854093) (lf 963856087936253980) (lf 26939175854093) (lf 26939175854093)) (node (lf 101717107859607) (lf 16107044936) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321741) (lf 1062950674377408524) (lf 6510321741) (lf 6510321741)) (node (lf 3440927) (lf 1153035867104346182) (lf 3440927) (lf 3440927))) (node (node (lf 1269907) (lf 1008893184392675358) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 747682759824424974) (lf 12953559221) (lf 12953559221)) (node (lf 1908965) (lf 9076689878363098628116) (lf 1908965) (lf 1908965)) (lf 3375457)) (node (node (lf 127005875364007) (lf 8264961094718503436332) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249052440094493458444) (lf 1044925283906158628) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 9298226494919463764140) (lf 1044925280483147812) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 1008900885470511148))) (node (node (node (lf 1171591) (lf 138548129792016) (lf 1171591) (lf 1171591)) (node (lf 91882494649641645491191824) (lf 131953475846196) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9076770979996205891734) (lf 140754334384208) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7047159865) (lf 1098992666072973360) (lf 7047159865) (lf 7047159865))) (node (node (lf 7748434236364146507923) (lf 6715371534432717832222) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 16107044942) (lf 4362543159) (lf 4362543159)) (node (lf 16980353229) (lf 1108015258624950284) (lf 16980353229) (lf 16980353229)) (node (lf 3506477) (lf 8781713142954398154832) (lf 3506477) (lf 3506477))) (node (node (lf 8191210140077751713934) (lf 7084324435803647606824) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 1071941932995690510) (lf 4228243487) (lf 4228243487)) (node (lf 7986798631) (lf 7305649325995941199894) (lf 7986798631) (lf 7986798631)) (lf 3408241)) (node (node (lf 57728186064937) (lf 1080958476085739564) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644899552838074382) (lf 1130522264866586662) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856946257) (lf 8781541981979301953572) (lf 62129856946257) (lf 62129856946257)) (lf 12215148598))) (node (node (node (lf 1006739467) (lf 8264898035527627112476) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 138550679928886) (lf 64324987297813) (lf 64324987297813)) (node (lf 794713) (lf 1130534364192292972) (lf 794713) (lf 794713)) (node (lf 9445872513900345131228) (lf 140753326932016) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3691241495) (lf 94568603549726) (lf 3691241495) (lf 3691241495)) (node (lf 101717040857256) (lf 85221680726028) (lf 101717040857256) (lf 101717040857256)) (node (lf 141302345490641) (lf 972855590743572494) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391803) (lf 9076897081329353392216) (lf 3391803) (lf 3391803))) (node (node (lf 794689) (lf 98967321215016) (lf 794689) (lf 794689)) (node (lf 140750441906360) (lf 1130531059751780372) (lf 140750441906360) (lf 140750441906360)) (node (lf 7584161833) (lf 7305739397988488773654) (lf 7584161833) (lf 7584161833)) (lf 3506557)) (node (node (lf 11745452171) (lf 7896026214343152943150) (lf 11745452171) (lf 11745452171)) (node (lf 101553901350691461298487312) (lf 138003205521456) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 141303419363561) (lf 9003056033251550101540) (lf 141303419363561) (lf 141303419363561)) (lf 16107462768))) (node (node (node (lf 43433863667727) (lf 98966515908636) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857884217955877012) (lf 9298239982621621616704) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 1107966880112607244) (lf 1810643) (lf 1810643)) (node (lf 3449251) (lf 8707908139066776682552) (lf 3449251) (lf 3449251))) (node (node (lf 188437) (lf 7822284265248361283614) (lf 188437) (lf 188437)) (node (lf 1466539) (lf 138003205521420) (lf 1466539) (lf 1466539)) (node (lf 1876131) (lf 8707601874500905631764) (lf 1876131) (lf 1876131)) (lf 3440973)) (node (node (lf 8412526040113757855906) (lf 123156577386536) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15436669062) (lf 1044920335768289302) (lf 15436669062) (lf 15436669062)) (node (lf 68727060930637) (lf 1153049058022850582) (lf 68727060930637) (lf 68727060930637)) (lf 774708756708950046)) (node (node (lf 129754989961380) (lf 1080959575597367342) (lf 129754989961380) (lf 129754989961380)) (node (lf 102762974726248130400632852) (lf 1130522266074546232) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 9002839861568947552294) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 8855148803294062952464)))) (node (node (node (node (lf 1335443) (lf 954842291477479440) (lf 1335443) (lf 1335443)) (node (lf 35737416622121) (lf 1135006070465953844) (lf 35737416622121) (lf 35737416622121)) (node (lf 103367511405016791359471638) (lf 1107994370387132486) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1112522164304265398) (lf 1098979471933243440) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3288473613) (lf 8265096193911231774748) (lf 3288473613) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 13690847308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369941) (lf 1107994367903711244) (lf 8389369941) (lf 8389369941)) (node (lf 3195173) (lf 9076770970644182138950) (lf 3195173) (lf 3195173))) (node (node (lf 85837127663780156267462668) (lf 9298113863140357341214) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058221) (lf 1130504671069667342) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 9002983966861419020308) (lf 15906676901) (lf 15906676901)) (lf 3490145)) (node (node (lf 8486322021408760414342) (lf 8265006130714777223212) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027432139) (lf 1130534359360454692) (lf 14027432139) (lf 14027432139)) (node (lf 61030076637231) (lf 1107975676205858852) (lf 61030076637231) (lf 61030076637231)) (lf 95668450951214))) (node (node (node (lf 10134610055) (lf 6641539521041959993372) (lf 10134610055) (lf 10134610055)) (node (lf 12282405043) (lf 105565330604086) (lf 12282405043) (lf 12282405043)) (node (lf 5973401685) (lf 1130533263338471512) (lf 5973401685) (lf 5973401685)) (node (lf 1693417238545760312) (lf 1071975465952673840) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 5704687637) (lf 8855193846986918133790) (lf 5704687637) (lf 5704687637)) (node (lf 3825639465) (lf 9298167936022699835476) (lf 3825639465) (lf 3825639465)) (node (lf 6510338127) (lf 6125057700878335901710) (lf 6510338127) (lf 6510338127)) (node (lf 3522863) (lf 1153052360450097232) (lf 3522863) (lf 3522863))) (node (node (lf 253969) (lf 8264916056523206393896) (lf 253969) (lf 253969)) (node (lf 12819292335) (lf 140747891392526) (lf 12819292335) (lf 12819292335)) (node (lf 15638257863) (lf 8707601875600417259542) (lf 15638257863) (lf 15638257863)) (lf 3252619)) (node (node (lf 128105521160359) (lf 8855401020266358947884) (lf 128105521160359) (lf 128105521160359)) (node (lf 62127843434573) (lf 1071947981182058534) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856716849) (lf 7969930278730879074340) (lf 62129856716849) (lf 62129856716849)) (lf 12886237248))) (node (node (node (lf 24740957921293) (lf 7527046286976412385308) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716973740197) (lf 9298077853035035983936) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564376788) (lf 140754334629998) (lf 14564376788) (lf 14564376788)) (node (lf 141304224686305) (lf 140753863868464) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 100615985488019) (lf 7084360459103108497438) (lf 100615985488019) (lf 100615985488019)) (node (lf 516147) (lf 90170355646476) (lf 516147) (lf 516147)) (node (lf 141302345441489) (lf 8560262105793049591822) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522875) (lf 9003074085033454960744) (lf 3522875) (lf 3522875))) (node (node (lf 1351843) (lf 8265006128515753967656) (lf 1351843) (lf 1351843)) (node (lf 1736908) (lf 140754333892628) (lf 1736908) (lf 1736908)) (node (lf 132506789388457) (lf 1153022669743390742) (lf 132506789388457) (lf 132506789388457)) (lf 756694357259911184)) (node (node (lf 33538393350181) (lf 864786790799114286) (lf 33538393350181) (lf 33538393350181)) (node (lf 123709085556881) (lf 138004547862576) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057856721) (lf 1153052357497307172) (lf 132507057856721) (lf 132507057856721)) (lf 7084252365015470014480))) (node (node (node (lf 87420906365067) (lf 7822284264148849655836) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424767508519) (lf 13690830920) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827027) (lf 972867685371379724) (lf 1827027) (lf 1827027)) (node (lf 3178765) (lf 9003074058645175894072) (lf 3178765) (lf 3178765))) (node (node (lf 729111) (lf 9298023791147809767454) (lf 729111) (lf 729111)) (node (lf 2056363) (lf 138004547862540) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 8781397857995132813332) (lf 1990891) (lf 1990891)) (lf 3457359)) (node (node (lf 1368103) (lf 783720897994670124) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 1130537656955863062) (lf 57729796874311) (lf 57729796874311)) (node (lf 110016382146554406048989228) (lf 747687701318516772) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 774711505823563816)) (node (node (lf 61026184060943) (lf 117659421818926) (lf 61026184060943) (lf 61026184060943)) (node (lf 134704738771155) (lf 1098979471933243419) (lf 134704738771155) (lf 134704738771155)) (node (lf 7852433461) (lf 9076689888258703278118) (lf 7852433461) (lf 7852433461)) (lf 92368640737296)))) (node (node (node (node (lf 2483200005) (lf 8855355968876922372112) (lf 2483200005) (lf 2483200005)) (node (lf 35737416605737) (lf 9298077846437966217268) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804250415303) (lf 972891879123910736) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913369) (lf 972886377069330480) (lf 7986913369) (lf 7986913369))) (node (node (lf 13959831694) (lf 9298122869240100470812) (lf 13959831694) (lf 13959831694)) (node (lf 9076653869361651826838) (lf 9298167931624653324364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369885) (lf 1071971067906097164) (lf 8389369885) (lf 8389369885)) (node (lf 3162407) (lf 1153051260267364422) (lf 3162407) (lf 3162407))) (node (node (lf 120958896808090) (lf 117658348077086) (lf 120958896808090) (lf 120958896808090)) (node (lf 16980091053) (lf 1130517865209397262) (lf 16980091053) (lf 16980091053)) (node (lf 1892455) (lf 9076861015148939018260) (lf 1892455) (lf 1892455)) (lf 3228009)) (node (node (lf 31338833174565) (lf 94563235069996) (lf 31338833174565) (lf 31338833174565)) (node (lf 1062970472298815690) (lf 91269867372582) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 131957436268774) (lf 7969822192339821985828) (lf 131957436268774) (lf 131957436268774)) (lf 98966985834548))) (node (node (node (lf 13355901063) (lf 7895918118056491204636) (lf 13355901063) (lf 13355901063)) (node (lf 16308953267) (lf 112162400469046) (lf 16308953267) (lf 16308953267)) (node (lf 5973401673) (lf 140754334449752) (lf 5973401673) (lf 5973401673)) (node (lf 2056427) (lf 1062977062656868400) (lf 2056427) (lf 2056427))) (node (node (lf 117108525670547) (lf 6641602572536254922782) (lf 117108525670547) (lf 117108525670547)) (node (lf 532537) (lf 138552693194836) (lf 532537) (lf 532537)) (node (lf 15101321431) (lf 7674584203072756809742) (lf 15101321431) (lf 15101321431)) (node (lf 3309873) (lf 8781695132953935151192) (lf 3309873) (lf 3309873))) (node (node (lf 6509813777) (lf 783718698971414568) (lf 6509813777) (lf 6509813777)) (node (lf 4362543153) (lf 1130494775867523092) (lf 4362543153) (lf 4362543153)) (node (lf 16040911015) (lf 6789149499130388987926) (lf 16040911015) (lf 16040911015)) (lf 3449251)) (node (node (lf 15637749925) (lf 123156845821996) (lf 15637749925) (lf 15637749925)) (node (lf 53331750412305) (lf 140754334040102) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129454063665) (lf 9002947946860493013028) (lf 62129454063665) (lf 62129454063665)) (lf 1080976071694614604))) (node (node (node (lf 80999653353768227677749252) (lf 94568469331996) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103916265447573) (lf 8265096213702441074752) (lf 103916265447573) (lf 103916265447573)) (node (lf 761931) (lf 747675606019325964) (lf 761931) (lf 761931)) (node (lf 141304157569248) (lf 7969930289725995352120) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 118208171532423) (lf 8264952079822667284510) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 10402267148) (lf 1548467) (lf 1548467)) (node (lf 1153045214564942032) (lf 9076861011850404134926) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440961) (lf 9076897090125446414440) (lf 3440961) (lf 3440961))) (node (node (lf 1351717) (lf 112161460944936) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 85222217875478) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108541542568) (lf 9076689879462610255894) (lf 128108541542568) (lf 128108541542568)) (lf 10939924496)) (node (node (lf 59926403915789) (lf 105564793733166) (lf 59926403915789) (lf 59926403915789)) (node (lf 1080987069898653840) (lf 134150821412912) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1085498367919587536) (lf 972868784883105830) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 85771570872336))) (node (node (node (lf 96217938927759) (lf 105563585773596) (lf 96217938927759) (lf 96217938927759)) (node (lf 93694038668630720082395158) (lf 1008922871206674504) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728715) (lf 1062940778772611084) (lf 1728715) (lf 1728715)) (node (lf 3244303) (lf 9076897063737167347768) (lf 3244303) (lf 3244303))) (node (node (lf 5973155861) (lf 10603790366) (lf 5973155861) (lf 5973155861)) (node (lf 4362575917) (lf 138005084798988) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 1044916484390125588) (lf 1876069) (lf 1876069)) (lf 3391829)) (node (node (lf 88859811084653856798556166) (lf 8855220876281263800364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 90170355744804) (lf 1663051) (lf 1663051)) (node (lf 139104396091597) (lf 8560036937906308562980) (lf 139104396091597) (lf 139104396091597)) (lf 11275624488)) (node (node (lf 96218744414351) (lf 131953073193006) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510599237781) (lf 140754334187576) (lf 121510599237781) (lf 121510599237781)) (node (lf 1135041812513980596) (lf 8781623047872106397734) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 94567664025616)))) (node (node (node (node (lf 4764852231) (lf 116557896908816) (lf 4764852231) (lf 4764852231)) (node (lf 35737416572945) (lf 117659824472116) (lf 35737416572945) (lf 35737416572945)) (node (lf 135804116066455) (lf 1130533262801600592) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986683961) (lf 1107994367903711280) (lf 7986683961) (lf 7986683961))) (node (node (lf 12013707411) (lf 123155772080156) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 1080980466318344270) (lf 3825655861) (lf 3825655861)) (node (lf 15101304989) (lf 1062968266563715084) (lf 15101304989) (lf 15101304989)) (node (lf 3326247) (lf 9076770976141740277840) (lf 3326247) (lf 3326247))) (node (node (lf 855771350710796430) (lf 9298239963929923944478) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592303) (lf 1130531059349127182) (lf 4362592303) (lf 4362592303)) (node (lf 7047274535) (lf 1153056754470141972) (lf 7047274535) (lf 7047274535)) (lf 3244399)) (node (node (lf 57728185999399) (lf 11543314476) (lf 57728185999399) (lf 57728185999399)) (node (lf 61028197523471) (lf 1130512369261789222) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957436235950) (lf 7674737337554715590692) (lf 131957436235950) (lf 131957436235950)) (lf 1008905283517022260))) (node (node (node (lf 1179782) (lf 86871887822876) (lf 1179782) (lf 1179782)) (node (lf 64324987412517) (lf 8265105215404137693238) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288981) (lf 1099005862830047336) (lf 6510288981) (lf 6510288981)) (node (lf 14020088513050675216444) (lf 140753058463792) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 116558702747794) (lf 7895981169550786134046) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115288719529) (lf 9298240000213807661152) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288977) (lf 9002749776382260445198) (lf 6510288977) (lf 6510288977)) (node (lf 3506485) (lf 8781713147352444665944) (lf 3506485) (lf 3506485))) (node (node (lf 794653) (lf 95668786282536) (lf 794653) (lf 794653)) (node (lf 106115624304824) (lf 1130512368053829652) (lf 106115624304824) (lf 106115624304824)) (node (lf 9076870068535266164902) (lf 972859988790083606) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391869)) (node (node (lf 3154485291) (lf 98967723868206) (lf 3154485291) (lf 3154485291)) (node (lf 53331750395921) (lf 138001997414448) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312604388730732592) (lf 8707836070477622345764) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 14228414548))) (node (node (node (lf 25840603766799) (lf 95667980976156) (lf 25840603766799) (lf 25840603766799)) (node (lf 6936804533563976614036) (lf 117660629778496) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1007699) (lf 1071934784021839884) (lf 1007699) (lf 1007699)) (node (lf 141303352131776) (lf 8781623057767711047736) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 963857191810515078) (lf 8264961087021922041886) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564851) (lf 138001997414412) (lf 1564851) (lf 1564851)) (node (lf 876647) (lf 6789140490831622602772) (lf 876647) (lf 876647)) (node (lf 3227975) (lf 1153052362329145452) (lf 3227975) (lf 3227975))) (node (node (lf 88255274414891845003001860) (lf 116559507521576) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 936833944711200790) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 8560262110191096102934) (lf 16040960235) (lf 16040960235)) (lf 918823944650850332)) (node (node (lf 103365704237220) (lf 11677532206) (lf 103365704237220) (lf 103365704237220)) (node (lf 14430134419) (lf 17181138992) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 140748628820006) (lf 16577896691) (lf 16577896691)) (lf 711647910793822224))) (node (node (node (lf 783713206245908614) (lf 10469572636) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101717107957927) (lf 1008923970718318664) (lf 101717107957927) (lf 101717107957927)) (node (lf 1663131) (lf 114354578391052) (lf 1663131) (lf 1663131)) (node (lf 3424537) (lf 8560226107782356140102) (lf 3424537) (lf 3424537))) (node (node (lf 253979) (lf 8855355976573503766558) (lf 253979) (lf 253979)) (node (lf 8389107765) (lf 698140415144149006) (lf 8389107765) (lf 8389107765)) (node (lf 7315693605) (lf 8707691946493453205524) (lf 7315693605) (lf 7315693605)) (lf 3473751)) (node (node (lf 96218610196615) (lf 8855247897879028072492) (lf 96218610196615) (lf 96218610196615)) (node (lf 128656552321162) (lf 1130512369127571492) (lf 128656552321162) (lf 128656552321162)) (node (lf 9298240007368016167116) (lf 828752495148138532) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 864785697394393132)) (node (node (lf 1071961176664260774) (lf 8855256909476329340980) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443416725) (lf 1130522267014070342) (lf 16443416725) (lf 16443416725)) (node (lf 2023543) (lf 8781695105466144456742) (lf 2023543) (lf 2023543)) (lf 7895990169053459496976))))) (node (node (node (node (node (lf 1204359) (lf 8855301925681393827856) (lf 1204359) (lf 1204359)) (node (lf 35737416622125) (lf 105565196386356) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426915254295) (lf 1071965573368102982) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805928259798) (lf 1044936275599491120) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 3288473615) (lf 1008892084881047580) (lf 3288473615) (lf 3288473615)) (node (lf 135802102669479) (lf 16912449608) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389402717) (lf 972886377069330444) (lf 8389402717) (lf 8389402717)) (node (lf 3473695) (lf 8560262136579375169606) (lf 3473695) (lf 3473695))) (node (node (lf 1269899) (lf 1134993975838097438) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 1130494775464869902) (lf 12953559213) (lf 12953559213)) (node (lf 15638241445) (lf 1153030366190682132) (lf 15638241445) (lf 15638241445)) (lf 3408225)) (node (node (lf 6715398561535624495238) (lf 100067101294636) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12249124497688531386380) (lf 1130531060825522212) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9298240007367613317292) (lf 1062939679261065252) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 1080958479508570156))) (node (node (node (lf 1237127) (lf 6198817663272125448220) (lf 1237127) (lf 1237127)) (node (lf 91882494649641645491159056) (lf 138550545711156) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9076798002144061472918) (lf 1044953871208480856) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693418338862825528) (lf 1107999865461932080) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1220629) (lf 756691603649003550) (lf 1220629) (lf 1220629)) (node (lf 466999) (lf 16912449614) (lf 466999) (lf 466999)) (node (lf 14832738461) (lf 140753863868428) (lf 14832738461) (lf 14832738461)) (node (lf 3359023) (lf 9076861048134287851600) (lf 3359023) (lf 3359023))) (node (node (lf 253981) (lf 774711499716657192) (lf 253981) (lf 253981)) (node (lf 12953575607) (lf 1130534357884059662) (lf 12953575607) (lf 12953575607)) (node (lf 6912794663) (lf 7674584207470803320854) (lf 6912794663) (lf 6912794663)) (lf 3441009)) (node (node (lf 101716168335525) (lf 11543363628) (lf 101716168335525) (lf 101716168335525)) (node (lf 1712209) (lf 1044926383417786406) (lf 1712209) (lf 1712209)) (node (lf 62129856946225) (lf 9002902910864219226148) (lf 62129856946225) (lf 62129856946225)) (lf 918839888039215168))) (node (node (node (lf 11476787339) (lf 8855193845887406506012) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 105558351347776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 729161) (lf 140754334613612) (lf 729161) (lf 729161)) (node (lf 9445872513900345000124) (lf 1099009158747635760) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5838725143) (lf 783713201815928862) (lf 5838725143) (lf 5838725143)) (node (lf 105565532897448) (lf 85222083428364) (lf 105565532897448) (lf 105565532897448)) (node (lf 123709890961617) (lf 140747018207246) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440955) (lf 1153055659521900632) (lf 3440955) (lf 3440955))) (node (node (lf 6510092305) (lf 7084369471799921393704) (lf 6510092305) (lf 6510092305)) (node (lf 581699) (lf 1062934734143586324) (lf 581699) (lf 581699)) (node (lf 7047028777) (lf 7969822184643240591382) (lf 7047028777) (lf 7047028777)) (lf 3539325)) (node (node (lf 15772016811) (lf 8264961095818015064110) (lf 15772016811) (lf 15772016811)) (node (lf 101553901350691461298454544) (lf 127553751547952) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192074449) (lf 9076843009546522525732) (lf 132507192074449) (lf 132507192074449)) (lf 16912769148))) (node (node (node (lf 81604190059559036492267526) (lf 100066027552796) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857885867424645268) (lf 131954281152576) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810635) (lf 828752495148040204) (lf 1810635) (lf 1810635)) (node (lf 3482023) (lf 8781695115361749106744) (lf 3482023) (lf 3482023))) (node (node (lf 3825393685) (lf 7896071241543333707806) (lf 3825393685) (lf 3825393685)) (node (lf 1466523) (lf 127553751547916) (lf 1466523) (lf 1466523)) (node (lf 1925351) (lf 9002749779680795328532) (lf 1925351) (lf 1925351)) (lf 3457357)) (node (node (lf 1026915284316102818) (lf 131952670539816) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 126458200121478) (lf 1130531059885998102) (lf 126458200121478) (lf 126458200121478)) (node (lf 68727060930605) (lf 9076861016248450646038) (lf 68727060930605) (lf 68727060930605)) (lf 810737553727979550)) (node (node (lf 1433647) (lf 11677581358) (lf 1433647) (lf 1433647)) (node (lf 12544308436063486623764) (lf 1130531062167699512) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007157) (lf 9076626837863919976486) (lf 2007157) (lf 2007157)) (lf 86871082516496)))) (node (node (node (node (lf 89070240874630) (lf 963849490866438160) (lf 89070240874630) (lf 89070240874630)) (node (lf 62125695688745) (lf 12080185396) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038939215052822) (lf 1130538759688732742) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135805122822326) (lf 1107986671322202160) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 44533509398541) (lf 8855392004271011168284) (lf 44533509398541) (lf 44533509398541)) (node (lf 9076653869361651925158) (lf 116561923440716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820701) (lf 140750776483852) (lf 6241820701) (lf 6241820701)) (node (lf 3227941) (lf 8781695123058330501190) (lf 3227941) (lf 3227941))) (node (node (lf 103364630364308) (lf 116558836432926) (lf 103364630364308) (lf 103364630364308)) (node (lf 12685058205) (lf 891797947900542990) (lf 12685058205) (lf 12685058205)) (node (lf 2007269) (lf 9003056024455457079316) (lf 2007269) (lf 2007269)) (lf 3514795)) (node (node (lf 8486322024707295297670) (lf 8855301941074556616748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906480331) (lf 1130537657895387172) (lf 15906480331) (lf 15906480331)) (node (lf 110620845065368920025317422) (lf 140748494602276) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 95668451000366))) (node (node (node (lf 11208351879) (lf 7084261378811794538524) (lf 11208351879) (lf 11208351879)) (node (lf 12148170899) (lf 100060793208886) (lf 12148170899) (lf 12148170899)) (node (lf 5973401685) (lf 1130534362850115672) (lf 5973401685) (lf 5973401685)) (node (lf 1024123) (lf 1098997064119550000) (lf 1024123) (lf 1024123))) (node (node (lf 46732801187861) (lf 9297915704756752678942) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639465) (lf 123159530176596) (lf 3825639465) (lf 3825639465)) (node (lf 6510338079) (lf 738668407435853838) (lf 6510338079) (lf 6510338079)) (node (lf 3178801) (lf 9076897076931306881104) (lf 3178801) (lf 3178801))) (node (node (lf 532511) (lf 8855211866882985787432) (lf 532511) (lf 532511)) (node (lf 12819292319) (lf 140754333843470) (lf 12819292319) (lf 12819292319)) (node (lf 15638257831) (lf 9002749780780306956310) (lf 15638257831) (lf 15638257831)) (lf 3375481)) (node (node (lf 15637749927) (lf 117659287601196) (lf 15637749927) (lf 15637749927)) (node (lf 53331750412361) (lf 1130534359494672422) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695761) (lf 8560226089090658467876) (lf 62129722695761) (lf 62129722695761)) (lf 123156241842248))) (node (node (node (lf 42333143965709) (lf 7895981168451274506268) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716973740181) (lf 112163071557696) (lf 101716973740181) (lf 101716973740181)) (node (lf 15034163414) (lf 1130538762775740532) (lf 15034163414) (lf 15034163414)) (node (lf 141304224686273) (lf 7969885253729721565240) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 118208171532435) (lf 810734799580200990) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 137999715434508) (lf 417835) (lf 417835)) (node (lf 9445746397716005191888) (lf 8781623034677966864398) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3350935) (lf 9076861061328427384936) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 92364211814440) (lf 1368227) (lf 1368227)) (node (lf 1867980) (lf 738675561106538518) (lf 1867980) (lf 1867980)) (node (lf 131957033582820) (lf 7674737329858134196246) (lf 131957033582820) (lf 131957033582820)) (lf 774708755769425936)) (node (node (lf 26941055082509) (lf 864786791201767470) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579089) (lf 130852286480432) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419347153) (lf 1153055656032239652) (lf 141303419347153) (lf 141303419347153)) (lf 702640711941718032))) (node (node (node (lf 96216999387275) (lf 7896071240443822080028) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424767508503) (lf 117653516173384) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827019) (lf 1062939679260966924) (lf 1827019) (lf 1827019)) (node (lf 3195149) (lf 9076861034940148318264) (lf 3195149) (lf 3195149))) (node (node (lf 5973155863) (lf 105563719991326) (lf 5973155863) (lf 5973155863)) (node (lf 2056347) (lf 130852286480396) (lf 2056347) (lf 2056347)) (node (lf 1925283) (lf 828743699055116308) (lf 1925283) (lf 1925283)) (lf 3539279)) (node (node (lf 30239724216359) (lf 783720898397323308) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745223) (lf 140754333909014) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507057873101) (lf 6789149506826970382372) (lf 132507057873101) (lf 132507057873101)) (lf 783718705078321192)) (node (node (lf 61026049777679) (lf 8855446057362144362542) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311307530389) (lf 1130537659237564472) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727329169461) (lf 7969930279830390702118) (lf 68727329169461) (lf 68727329169461)) (lf 6420241635954756255760)))) (node (node (node (node (lf 1105927) (lf 112159850332176) (lf 1105927) (lf 1105927)) (node (lf 62125695672361) (lf 112162266251316) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441649815) (lf 972891876976427088) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913337) (lf 1062958370958917680) (lf 7986913337) (lf 7986913337))) (node (node (lf 1204243) (lf 117658213859356) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 123158993305676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 1098992666072973324) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 9076897071433748742214) (lf 3211559) (lf 3211559))) (node (node (lf 1302559) (lf 8855446048566051340318) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 972862741193359374) (lf 16980091037) (lf 16980091037)) (node (lf 7449944167) (lf 9003083046053221351444) (lf 7449944167) (lf 7449944167)) (lf 3309929)) (node (node (lf 57727112241189) (lf 963864884029227052) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028331806791) (lf 137999849750566) (lf 61028331806791) (lf 61028331806791)) (node (lf 1080995317913796782) (lf 8560118002699601379364) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 918833290969448500))) (node (node (node (lf 13356032135) (lf 8264852999531353325596) (lf 13356032135) (lf 13356032135)) (node (lf 16308920467) (lf 1008906378532208694) (lf 16308920467) (lf 16308920467)) (node (lf 5973401673) (lf 1062977065811017832) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 1071984262045827120) (lf 2072701) (lf 2072701))) (node (node (lf 117110136283283) (lf 7084324430306089467934) (lf 117110136283283) (lf 117110136283283)) (node (lf 466985) (lf 123159664394326) (lf 466985) (lf 466985)) (node (lf 15101321375) (lf 7969732108252646506510) (lf 15101321375) (lf 15101321375)) (node (lf 3375413) (lf 9003056061838852423768) (lf 3375413) (lf 3375413))) (node (node (lf 6510092319) (lf 783718699374067752) (lf 6510092319) (lf 6510092319)) (node (lf 11806208975238779568176) (lf 85222083657748) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577781959) (lf 7969741119849947774998) (lf 16577781959) (lf 16577781959)) (lf 3187075)) (node (node (lf 15637881001) (lf 131952938975276) (lf 15637881001) (lf 15637881001)) (node (lf 53331750395977) (lf 101163324604464) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510992464) (lf 9076734923155465437220) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1135019267223158860))) (node (node (node (lf 81000834017446539126980612) (lf 783712101901647900) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973625493) (lf 9298113881832055013440) (lf 101716973625493) (lf 101716973625493)) (node (lf 761883) (lf 78068546912268) (lf 761883) (lf 761883)) (node (lf 141304157569216) (lf 9076734934150581715000) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 118209782210711) (lf 8855247890182446678046) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548459) (lf 16844718092) (lf 1548459) (lf 1548459)) (node (lf 1153045214564909264) (lf 1153052356020912142) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3473729) (lf 1153055660595642472) (lf 3473729) (lf 3473729))) (node (node (lf 29140078370853) (lf 1008898681950814248) (lf 29140078370853) (lf 29140078370853)) (node (lf 47833655336967) (lf 137998776008726) (lf 47833655336967) (lf 47833655336967)) (node (lf 131957033582760) (lf 1153030366324899862) (lf 131957033582760) (lf 131957033582760)) (lf 774708756574732316)) (node (node (lf 90673421238059478307651620) (lf 95662746697774) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839167571) (lf 138005084799024) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731837136) (lf 1044926379994775590) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 6346391609265000529936))) (node (node (node (lf 96217938911367) (lf 85767142047772) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855638) (lf 1080980466318344264) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056403) (lf 140748628738060) (lf 2056403) (lf 2056403)) (node (lf 3293455) (lf 1153055657374416952) (lf 3293455) (lf 3293455))) (node (node (lf 729145) (lf 7822338308443889827870) (lf 729145) (lf 729145)) (node (lf 8389140541) (lf 138005219033100) (lf 8389140541) (lf 8389140541)) (node (lf 7315726437) (lf 1062930883168043028) (lf 7315726437) (lf 7315726437)) (lf 3424597)) (node (node (lf 88859811120682653817520134) (lf 9297942734051098345516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302231115) (lf 137999715532836) (lf 5302231115) (lf 5302231115)) (node (lf 139104396091565) (lf 8781397866791225835556) (lf 139104396091565) (lf 139104396091565)) (lf 783720904101576748)) (node (node (lf 105015105872015) (lf 138550143057966) (lf 105015105872015) (lf 105015105872015)) (node (lf 16443449557) (lf 936857584546742342) (lf 16443449557) (lf 16443449557)) (node (lf 1135041812513849524) (lf 9076770953051996094502) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 7084333429808762830864)))) (node (node (node (node (lf 2617434119) (lf 117657408552976) (lf 2617434119) (lf 2617434119)) (node (lf 62126769446953) (lf 9298167918430513791028) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002144061571270) (lf 1130534362313244752) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852597337) (lf 1044949469739221040) (lf 7852597337) (lf 7852597337))) (node (node (lf 14161191059) (lf 9298239962830412316700) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 14227767374) (lf 3825655861) (lf 3825655861)) (node (lf 14832804045) (lf 140751984590860) (lf 14832804045) (lf 14832804045)) (node (lf 3391789) (lf 8707908152260916215888) (lf 3391789) (lf 3391789))) (node (node (lf 999886538786652302) (lf 131951999451166) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592287) (lf 1062927584632987662) (lf 4362592287) (lf 4362592287)) (node (lf 7449927751) (lf 6125057705276382412822) (lf 7449927751) (lf 7449927751)) (lf 3285391)) (node (node (lf 31339370061861) (lf 8265060173910305767468) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644900102929465414) (lf 936839992360697894) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131407344877742) (lf 7969885242734605287460) (lf 131407344877742) (lf 131407344877742)) (lf 1080962877555081268))) (node (node (node (lf 11275468934) (lf 6346436651858344083484) (lf 11275468934) (lf 11275468934)) (node (lf 31339638464533) (lf 117659958689846) (lf 31339638464533) (lf 31339638464533)) (node (lf 729173) (lf 1108013062084804712) (lf 729173) (lf 729173)) (node (lf 14020088513050138345532) (lf 1071986461069115440) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 116560313360530) (lf 8264916051025648255006) (lf 116560313360530) (lf 116560313360530)) (node (lf 106115288703145) (lf 131956428636256) (lf 106115288703145) (lf 106115288703145)) (node (lf 12986944728738600517712) (lf 9076536752677232869390) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359031) (lf 9076861052532334362712) (lf 3359031) (lf 3359031))) (node (node (lf 6509797393) (lf 6715425583125804515368) (lf 6509797393) (lf 6509797393)) (node (lf 1153027620231151800) (lf 936833944576983060) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 1044917583901753366) (lf 1908841) (lf 1908841)) (lf 3416479)) (node (node (lf 11745468587) (lf 7084369475098456277038) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192777) (lf 114359611818032) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 9076770951952484466724) (lf 132507192107241) (lf 132507192107241)) (lf 1135030262339436640))) (node (node (node (lf 43432789811215) (lf 810733699665920028) (lf 43432789811215) (lf 43432789811215)) (node (lf 9002857885867424759972) (lf 8855446067257749012544) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 679963) (lf 140747017928716) (lf 679963) (lf 679963)) (node (lf 1157563658807279808) (lf 9002983986652628320312) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 963870386419851410) (lf 100066161770526) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564843) (lf 114359611817996) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 7305649324896429572116) (lf 1892581) (lf 1892581)) (node (lf 3293511) (lf 9076897092324469669996) (lf 3293511) (lf 3293511))) (node (node (lf 99517413531813) (lf 117659019165736) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821735768159698950) (lf 1130517865746268182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726091) (lf 8781623039076013375510) (lf 15906726091) (lf 15906726091)) (lf 1008895937198424092)) (node (node (lf 1062952877763674276) (lf 112161863598126) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309182611) (lf 17181925424) (lf 16309182611) (lf 16309182611)) (node (lf 16443662515) (lf 7969822193439333613606) (lf 16443662515) (lf 16443662515)) (lf 7526983229984559317008))) (node (node (node (lf 783713206178758790) (lf 8855355975473992138780) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101717107957911) (lf 1080981565829988424) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956932425629850) (lf 118753161773068) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473693) (lf 8781587036667273412678) (lf 3473693) (lf 3473693))) (node (node (lf 221195) (lf 9298077834343338311710) (lf 221195) (lf 221195)) (node (lf 4094009373) (lf 1130485979371716622) (lf 4094009373) (lf 4094009373)) (node (lf 7852564517) (lf 9002839851673342902292) (lf 7852564517) (lf 7852564517)) (lf 3359067)) (node (node (lf 127005338443943) (lf 9297969755648862617644) (lf 127005338443943) (lf 127005338443943)) (node (lf 1679437) (lf 936838892849070116) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167084) (lf 891802890870849572) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 94568939323436)) (node (node (lf 1071952929991475342) (lf 7822284277342989189172) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002018649834406036) (lf 1044943975603830854) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986667575) (lf 1153049059096592422) (lf 7986667575) (lf 7986667575)) (lf 8855220860888101011472))))))
set_option maxRecDepth 524288 in
private def p23030 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14b4071503387f20d42818cd2701d6364a817c5010aba16fc2c0502d8a3e0e741ad502b84d63fba814c30703b9409e0db8040a04b039467050238b7e36c2810c0f119c1401e7f78f9b04d2401c6db501f87f2113280ec4a30221406e17281faa03305d41138f879f0e1a5280bc2d703f540562aa901389c6181a808c327051a0b5419e500f8a5e06bc80042c984d605da12ac2550591093e12a824f05e13e6e0a58f9aa01b13ac007500b84fe0bc2804c34704e60d9c7f78fdd9fba1b7a803c41901c140167a68db2a007053c0c650018a0a15527cdc5251f353ffe143818c9ffb16fc29485989ff716fc2cc4ff98a02153a7fbc52f0a9d3fd62ee86430be53fce2ee86069fe317142a74fef8296149c0bb41ad8a5e06b27f0cfe106b93fb620c860a9fd714141a84fe987f211527f3cdb30b8a36e27f2c1e700fd3f8e36f8fdd02e93f86200860a9fbf0fe405e4fdd8e061a6a7e8c14b02ee3f440ba82691b6e079c2988f1309da165a7edc5310c22104e276859e8823104c208847e9fb31b6c3884fd783d605d2213c6231b691096212846d084d3f5601b8f489fa7143c1fb83509fa309cc7e445238c4a187c6c9825b1b690d9e291840906b90b760138040852b14dc015836685270a4c16e82949ee305247b84fc982963f227e7c14b03d205d40338fcd8d323f2e39686749f93147400f817684cf06dc021426384ce0b541314fc7892e12d426846fb806e1bea7e2c41506c1038e282854e81bf038c00380de8bf7026c05d45f78bf6138c2fb458780163bca2c1c58709c2160a7e1c64d09a93f063a186a38e561a8a52bc5eb0bda295a7dfc65709ad3ef60de81f28e7b144c0b546a983e61cf439f86a89f7717747dcc50f0be93ede2cf85d482470b6416984b70245063e1978331031d3ed6196828c9c47026c06e415b8292004c0ea815a9c43026c05f460f8c621962305c60b09d2183a70fce211c46168c70f4fb38272050c44e40a38206028c23f4fb1829e3ebe29c818e8cc704e43314fad86523cea7d5c1430db3050453144d982863eaa26bc4d908c6135a366c2d10db21b327d5c12d027220da7d4c6090c0e0a2c2104fa7851210827d2c3290b2d3e8e25b84d09f4305040968139105d3e7e0a881c1001d3e7677080ba9f3709b40bb4f9986520cf27cbc00909e53e56293835b868e0d6a73ace750c42187c7304e759cea18947624f93868e008c1ae46158c2e185472c4f91829e14d42794f8f812a010a7c6c0410086009404a46b38e5a1aca7c5c54902ea3e262cd87109f0f1cdc35746f18db61bc27c2cbd70c262f6a7c1c1bf03f53e065f7823f16913dfe3a086f78e6a1bda392c62f0e49178627986330bc211fa7bec31d066d1cce3a086290ccb19943994f7b85ee18ea31cc4870c711b6e39b86da9ef305240ad463b8c5e18ea7bbc027007918e631786389eeb18bc17e863a9ee714a42a74eeb8b821424321857f0cae0c1c03e8f191dd63c3c0df85f504b207727b8c23f09f600540ae4f6f8be2191a22ac09b01790e2e180856b0c7d04860818120870f0e1c22a838a9edb12442b287248cc704b441c4661825a20f2324c4a50c910d160a6851104b206c40b44343868a0b4c1a140038006198c3304f6b806a3daa33ec7350cf93dae20e853706d13da6282834a835b053c14281ad03193d9e27d815a846b08d41784f65893e0e527b1c52d06cd379e6ef86191bcd3d86312861b1bed3d7e116828e9ebb002c06e4f5b813603827acc14d001d3d5e0df81dc964b2c9c592847e9eab1a343894f538a260d3a346c7390d193d462ee860c9e9f105c1b146878a5a0d92025c107009514ee299853b03f90e861d086670d0d3d362ae85949e970e84375873a9e9314ec1b24f478a7206327a2c14f031d3d0e05080da9e83026c06d4681893a1a0279fc0b5001d3cf627685f49e7706fc1004f398a760da2798c1011e613cde0a7853b031d3cd618483408ce31cb43384f2f86160d0238fc1011e5d1bae3a486ea8cf71c7c33d4f338c62192237dc53b03191bb63a486fa8ccf199c376469f8e7e1a7a795c1011e553cc62538f2f86120452796c4a719253cae2548f0c80f3040c08380789e5317ac17e863c9e4f15140ab8d849e4b040408a4f238d761cd43a04f218a62165278fc1bf03f93c76295854e9e37140c2fa84e90a9d29de26f86088ab310fc53b45578aae137c2ac4f1989d213b42ca4f1789be13842ca4f158cd21d12789c5310c1125462a289509e2314a42ab47298cce1ca277cc2ff1df13c3e183833c9e030bec7804f0d862e0452785c15102a60bc2784c1bf03c53c1e1bd847e9e0b0b5c0fe4f038c620c542bd864a8b7715142dd4eef8c5e3bba780c62f092a17ac31e4ef186363bc277fcef7066d3bf60af830d03b9028e05181208d731cfc35c4efb885a0f5c1f24ef9892a159c31f4ef79dc61b4a77ac80b00ca1f72779c11502220c3c05f4ef1845609da777c4950c791ab6281854e8b3b143c1a8459b8e6e1a5203ec59b09ce167203dc07b000a01f2335c66b0d593bb617082d302291aae39586aa9dd70ca432b46a78e921a9a774c09b001d3b9e08181229dcb0f641ff47258b7218fc3928ee38e7e1cf2341c7490d051a2638786889dc30afc64ac3050679324e080868186260452334c6690d0131f66498c7d0b4e3252089c1010225) (q (ReplayFast.packedGroup 6 0x19de38186768ce71c0c33946e78e561b9a35dc7350d751b2e39f86ca8d8b1cfc36244618e92118235fc7490d7d1bce39686f28cdf1ce433744618dfe1182365c70108c10b4636582d08d8f1b1c16846c98d920b42362c6c505a132d6276857e98d7149c011839906b52e06080901c96ff14cc1b047ed803a40b239ec49d1f451cde2248fc68e3b008c7f7418f829e063a38dc14d0e79056e27e815a8e33008c7ca46498c62192238bc1a31ee11a561948f0e8d0300d47a7464b82021a02052c1050149179631985e48317053c0c54189829e0622087c101021d0446080811082d705340b54169829a05a20b2c14d02c9059e0a68166830f053c0c346478c62191a322c6310c8908e60a9823882c705340b1411f8206047a092c10302490476081811c8b1b18c4325425586063bba0fbc0331e8d06b601981ac83eb00dc79b418d894a3c0a08ac2e505be0a3a07acb8101ea2dfc2c680270d2a367408a801d004632d46b9814f031a06440fb8d81034a07d20fbc58d004e06340c8803a831b1a546ce8115004635cc0a7801d196a16340138b7f1702063438b825503eb364c142818700ea07dc0fa8f4305e20b1418282c68e2f06346358d81011a1fb20c6c6951b3a04540118d730b1a06ac0c646cf87b2107a0c6c18d1b251a562c680270d2a3d3c6d6469d8b4216522c7c06d001d07960d586fa83c3078416b81e48b1b163c2c680291a4e00847a48d9c8b1f16340148f49022916366938d730b1a007c08a858f1b5a1a56015836501ea14dc803458f803e045407a8b7f1f8a36dc3098db501ca338412d83fb018211442fb849d1e19163607a8d93206e349c6b98d9301ea007c08a8fc51b5d15060cd8f8a8a4700ac1b3c53306c9045607a8d9d022a0d9c1b78dad1fa636d431086132076364a1b3c1151b3a03d412a8d9306ce36b430c861f1b6e36d47f382890bba3f846b9436781ea0d9c6db86130d290d9e12a8d931fda045212ac0f50c4a188434a8dac831b03d431290231b59045669390251b02349c6ce80f5022a0dbc2a385410a8636b47e983f91b6a0d441a6844d0c42184c26f84e10a160dfc2008d931b6e36c47f38d730b1a31aa08acd271b3a03d408a8d73033640246db818d09ea13e48208db51b5a0ff42ee85230bf106366ce80f5033640246db851b068e3e2c6d985310e321b3c34e8fef01920d7436f87030e2e3f4208ac0f516fe06346c981ab1fce36dc30986191b7236d46d6825507f6096c2fb80c1095204520c6c0f51b3a146c3128dad031a3f6438d80f50c42186c2c78db51b6e36e46d883fb1fe906366ce871d031a364a12ac33b04a906367f38db7035600a40a780f51b3a146c1a3835d06ce10046938285031a061c29a8fcb1b651c6e07a84f90d2b3f4c6da458d81ea146c1a381d3011a3f2434b869d0d2a1ce436787370e361b84357856d06be088c2c681e70b3e36ca7e4c0f51f9209a481f4fe7805206ac7f34fd181ea146c0cd8f8b0a9236cc2d085311fa21c64824c6cf0d39163e0d2858ea047186c6db85390832408a164c19d0591411e01390458136115400784a720870dec1ca504189ea40ca7f0c0f51e2636cc6c0814b0a360d1c0cd81eb02ea1a7436786e11fc140fe0a5817503ce07ac6d984138a62104c78947218a62181a38cc0f50a361c643904f8b82963e2a81dcfed1b6d3e2e0f585ab1f153e267c485489f97079c06f81170076020403a8cb5205a0e7436e8fcb00d540de3128dac9e8f053c1458f46a0633f642a447218e4215222c3c4a70b0d3f9e0a78fe69f8b14dc7e246f58e7e1bd2802c347200905de0a581768593052c28e82c89fc7052c81681ef1fc5408e14590229f5f00cc0a7828b1f5d408e07a86210c1a17746da4ff58a123fd237dc14f0df5401e30c8db6a00b10141ae4fd782963f5a37dc2850df53ffe01883689fdb0a247f64fe78a723ffa38ec0f50a360d1c1ae84010e3936be30d8db68e4303d42d085b10b5640146d8471d81ea188430d8db51b6e177433cc5390c0d163e2d8854881eb36bc21380f48ab7127c1ff44278a5a099e015836481eb03d400b8d9d068e36bc0138029004a349c6b98cb50296149c13385290a5636cc6db81ef073a1024139842684cf36042c78daf1b3a06dc13380810aaa14046d8855701ea009465a80291ae6009c69380171fce07a4293814b068e0e742ad871d0e421cb436786dd0d3219e41af8179019601aa2c7cd93200e163c6d6500781ea009c6938daf0a0a401c1a8458f81ea009c6938d931b5e19d481b455b873a156c2d3858ea0431ce438d442782f23f741af40f581ea409c6d743f59f0e088a07ac3f51b5e36b428283511b26109c6d68d9301ea338280cc14b2031401e0738ce1084f0ff421343f587ea367233ac50520650fd66d78505207640c46b98d931b020664293802302960d1c6d783f5196a07a40ba869d0d2a1a6436787370e5a1b843578675200e40fc2a785291b660e741af806b0802045c7119020a00f021463543f5a07640c46b98d931b0206646d78b8116fe410404d803d200e1a5439b86af2046153c275800f009201b4711841107ea36e42648450a00f008c803504199c203c46c9503f8b4240f619a8226a04716840cc808118d60cd4113822903d6074c8118db2a07736bc81cc1af008140de0738ce08d871d2436182d0a06b) (ReplayFast.packedGroup 6 0x7ac7498edb082e2dfa349c0931eed12f625e80ef0cea03c468a46878b8e153a25ec0ef1d9e188425e4673a0620d6a212c01b084919b600981cf1ef1163e00f826b02ed136e07784f9097b3f4c76f4425808a02147a441e589be0d92077c0ef03c90d16012804081df03bc6e581b51d7e03b416e8d6683cb3b3c0778dcb1d7e187c76f8625068a39ba0aac68d0e261522077cebf01de07940498ea702aa07847218ca5039e136c749836b097a0094212877f1332359c0798d150b1e1cdc823834c89b700941b386871c863a9c76d85ad1d9e17541b8899a83cb03bc0408e4319aa347c6b3802719b2329400981cf09b63a4c3438ecf19520524345868f0b361acc77c82291c020cd40f244db99aa03bc65280451c86073c0098d1f1ace336401380811d7e00744cb8ecf19be0dfc02b866d0ce6166c3498f7909b60a5465c8040932f052428d836f0d161b6c21c835c83cb0794737442581863afc7498425080a0dac4cb4d2588da134268fc0ed1d7d338e0d5804099b306840c9819f1d9e38040d68e6e81df3ddc0774ca98b5632a265fc191008503be0778ca4997b14a47f84cb9835e3802077c0ef19aa32de012803c807f009401f40ef9c86021407747dd901e031c3ee40ef9d7e32dc0778439101d03be0218d671ec23a4c1b780ef1d9e06dc7374cb7884a00ac01e4cb3860e0cf4658c2df03c532b628981669957009c01d4ca986ce3b6a4a4c299052609ac4a446e18d8209da36ec527004607ac1cb86e08787146c1b6835b0dba1b6c3798711078531ae0fc85351e89163e04d858f1c45178e1ef85e3014900860109004945f071c279472b89ce15f238cc1990e550f1e1958340878b126c32242c985ae3c9213fc27f01c1022600f82c880d736bc044806b19563e3c0d583c680d702246db80890052010407a8daf00d602241e280291e7206ac5178fcc8de302dc05243c58052010469580291e72349428d801d07320d6c36e86f303563ea4690808b0b6a338a044cdaf01120f1465580e501da32a433a8cb6878f03ac65843c580d636bc07a871907320f141e38d1e878b1c6407a8daf00d6022437883c5145f03d41cc83c6878b31ac36e86f30732010c0408d290aae113c2d083c48e3303d46d7806b01121bc47a78cd901123d3c6d7806b078e3492378c191036e1bc41cc8fc90e3206dc6b74719803a379c38c8d7c8de306dc7a78d9101d634921e3ca6f0192031c5178f8b11e102260448daf195603940768ca9203e32da044c0891f1d0f1625d83c681133d840358daf01110f0e1e1854906fe3f1a044c0f5078a064404486f1073236846b88d7f0a3a046463480451a4d1bc607a8089012a202a1e2cd2507323e5214ac1e902e901ae07a806b052a32b40148f3920723bba14acdaf00d632ac6c080f5003e0a547a78cb30a4e141466f837f1972010c0408d95089e155c8008cbf09761684294840919760d7c37883c4997336bc0358cab01ea360414a8675195206dc0738cb0852b3bbc65c82951fa632fc3098cbc80d701ac6d58db7835e3e3a6d5c06b005236bc02081ab01ea3ce47948ef09b4b0b4c14b406b80d63e3a66fc505069d33666d28db71b5501ae07a8daf1ec2337c6c0808919b206dc0358d6f81d635ba035ccd9036e01ac1cc8fcc80d733640db81911f9a149c0758d7d1e1a01aa7e6c0eb1b2133660db8d230cea03c466c4f2981d63ca266fcf6101ea36046d78f29203e039466f4f4983d201a26cac52b0aa936066ca80f51ec236040db8f8e9b2b03d46d78f611b2a03ac7a44fcb8612044a779c32b023934a61cc8d291a3e12f47798c6a9f9300746918d1f1a4206646f34fc789ea0d3a7d4cd291a4618946954f959a3e006c6928d2b1a42066c6f34f8b865e047238cc26b0e313dc611780a49edf14ac80a49c393c2032c4e14d97846602926bacd751b2e35bc0cd8d7c9edb129c0884f6788de134204cc34f069a143c1ff4011896e047a001c099002201140014da587360e646d2459d87fa16727b0c02b06c53d3e0158f629b2b36441b58d949e9334a41b58d249e8f0dec0254f3796f62df423f4f299a560db46924f0d8232348a781c02706c53bce2ab86dd0b423bca77cc01b03d214740ba4ef38de60f1a778cd9706da3642777ccb906da32ca035c01b03d205d47e6806a8e331c64775cfdd0e39379e29381e90dc31b8438c4dc38a160d3a6dcc5b50b66370a6dbc5c50aad36d604a803c9b673c5c7b94db19e321c826d7c0951eed29c63298342948f0cbc504c4b71dcd21de523813b028a0aa443b8a71141236b624e8d9d861e3c926c9c49d022132ee1cc8397197501a60348fcd02e936066c08d9f06da36ea370c6e1209205d26bacd931b0a06646ba4d93833a06946b64ce3878e12ec2274cdf99c60db466f4d8186e20dac6d04d738a723ea2693c01b1f9d33863178f6c8e93040477945418a3a150239fc51f1fc51ce62ae8eea8e6b3d846f3472d80464022395c023205518563098614829305247b3438b8c5e0e2a387c6311edd1906317864082b305240ac415d82920572086c0fb02191c3614d8ef0823703f408d4179829605e20b8c14b02e10d761a3835c82eb052c0ba4173829605ca381c62f1df11c063178f288c7b18bc31e435f868e0d7a31fc62f0c7d1bfe387870c8df31c3c37c46e98e1e1ba236fc7030dbd))) (q (ReplayFast.packedGroup 6 0x12443204fcf862e3cca7e6c49107151a860ec82490d761a827e4c2cd048d0e261bb83889f8f0f5c216840a9f8311347d4c4b509a93e5637b83e49f1b17dc7634ee98bd63ba27a4c5e91e9218e27c5c2bd06793d9e2a285bc9e931d043a286f70dfe0f9422c84be9e8b0f3424c84d09e730f342bd8d709e5311bc1ca4f0d8a160d42386c6bf0bfe1c3277fceff0c7906060c0828c9de308ac2f78e6e925f1234314892f0c793bbe19b8ef70c7d11d623a839487070ddc1c14ee9845639be17e8e6e9dbf143c1a741898a6a062276dc3db01493b3e0c18ebf80e607ea75dc64d07a2135a753c4b300ca046a749c1dd02d314340b44e6f84921aec3a0863c9cb70c1c6064e4389ae032e1e880ca9b5f0ddc1d14d719ece0e526b7c5450c4d359e2f485eb141527d6012807e90b71d1437f84be908f06c4020470f8af2078a2afc48d0e01132e7e081d687430c2c60643878662359a065c85b1486157c5598387060e0e84265870f074e30341e38341063235c466c8aa506ee247c065806513e9032e54280cb1571157e1c383070742157c1a0870f8ca22b0a2afc3e109960e841c38307079a0e9c18c832906562a645618a85154a247c4fa83770ca2191c79980650bce158c065855f1571132e1d0849b15850e861c3830710b61c3c24084cb092e12741a1834105320b7c1d08a251142290c559822b05fa17bc05782490d761d0432085598ac6078a1d0c3870e1e132c1a18307078e127424b84c7057e156442340cb8966032c1aa83a1023534a67918248953b2284093891e908f155c4238eba8e1f35c41c383a7079a2a941838f2511420c0c1bb84911ea61c3c37387430c7e158c0f0470f87da158c1c143ed9ea607821c3c3cd074e0fb4387865109962b0c1c38a98951712342f4863c870f0c142488387017226dc1c587430dce2a942b5849106ee35ba1c3cf25070e0ddc69489b6870f269454e8a8b0ad60c041c3490b8bd20952387c3ed060a0f3448584970e1e2a646d78ac2817302e40894daf879a242c24b83ed060a1c3c2c18cd910b6182c55c89b7148615ac2ff801892170f341a646e5824e242a2fcc56b113d0e1e24885e90c821d0c37383868abf12d4269842b154a2a64559837709160e0c37286f707d2029c055811311410fb642d8a43079a216c6d7849b0ca20c2c3238f330a121604276855f09ce18c42fc860919b22a945428ab906c217fc1f64c0d86520d021f6c355181a0fb42608e01886a3a326f3c32904010fb626983ed08fd36be1e68daf1531372e24e8fca9b5f36bc5614db7819209da6d7caa5136e2894180856b09220ddc1d38d150bd619043a186e71adf35bc1c44cd9896a33626d5c0af0219359e03a8a088cff19fc0864cd98892134a666c07504011bbe29781888cd719ac3774a7f8c4e24be332874090b70f341938d670126282442d84cd06820d0c183830906160af4497467f8dce19fa497c583125e211c53f887f024e23f253fca7f1da124be42988d7824e230242dc327012628246c08d67079a24bc328885b067a0c1c1848a990b06235c66c8ccd136d33661588a24999b396c53fc56b1b5523ce29b826690b70f346b38093125e132c1938a090676216c79288d7888e23ca42dc3cd1ace024c497833b057a0a642658651064e28246c08a7f1e4a36ac4238e2910b620e446b8f010bd630a63a086650c59216e6668db718520a140df8df303d2049c42d484791e6151c4238127115923ce43d812711e529fe1e68d67012624bc19d82bd099619441938a091b020ccc0408f250b0636ac53f8cd9199a38a46db8285051237cc75c801b0a4a07a480c819302c636ea66cccd9024e211a614cc29184e402c6db492f864e28241a08343060e0c2418582bd125e134c24b85591b5e36ae6d5891c9b5f160c6d78a7e9b6f333408c8d5c94ff23f445688f31182151c2b58eb2925f160c50484b514fe36bc47e892f123936be2c18dab125e2a626d5c127113d24be75d8ec10ad624ba6d0c56b0716014c6c8c7430dce0e222acc4470ab129fe21c844714fd360619382b9192935c61e68a989adf014c4504d67879a337a695c17b03f534a62b584910716266e3a186e7070524be49785471335347e28381649a2b127438f4a8b934a2a2c029888899b3151c093887a99ab12747924cb9805a3ba2654c52702e9329604e823898d700bc6354b7f89720482364c1f30d561b224ccc51d09f616d42a4499780620d9a2a9c5c70aa51dfe184833c8d6b144c1a846938b8e038a33bc4b91dcd177e2ef82388ce700cc14290028837106c1b444db89f619b225ec6b30445105e27d85170b560554336422587f20d320a4c5170b520e5c33940ef8a423f5a033c0290081006600c8191097a39bc0d58e011c8603bc6b3801f036e3b3c28e81b11b96329400981cf02921a2c2cd829519aa00940ba81eb1db61a3438984db06ce3a4c0338ea702f3024c01e40678b6a0db42a4401981de359c65284bd1cde390c20b8ea7008602040498cd5008a006408c8041005600a47498e0103d2149c0338d270cee064c0cd869b0d6a372c76781790a0e155c13481670b420b1c0e483330449105e1d38f8c81df329416e84bd1cde03bc7218191036206dc0d58dcb1d9e380427d81cf0a3a19b4345868f0d1a166c35987131df233543498ea70b6a023c2a4822306da) (q (ReplayFast.packedGroup 6 0x2efc5848bbb172a2f3c5ec8ad503de10244f04083a0920d4c01281911f1d01e603c8083004a2c82041c07915e6020c2a9811915d6040408187c902162d1c40280ed1855154e2a9803900f1154e02d8b0117560bac16c82e102062f2c0fd81e303d232b408c85531165020e0418aea960300a403c4af3804e2da2034c1ef0a420e6c034486b95e621ac097883295e704ec09388e295df1f8c09387d0929f1254181863e914f253c49a8065114d2b561cd8399180d2b3635186d6958f10dc0638b60958b0e6449b41358206040409a4805820a04047ef47f389b61dde2b8822287eb07ac1fa80ee8d170d4c3458ad501060094584468b811a021c0128ac486a701e482483528abb0cf43f94135826a201223ec7d7024e1f2a1a9d03f0aba1a2c2ae8b89206e0b6417581dd06a630dc4cb846b88fa11cc235847915b6073c79b455d86a60bac81b8b8900f20b840fd8ac70eee2c142ae8acd0026073c56884db0d1e19c4285834f06fe02143c78b0e95a32c6c0f48ba6959b2dc40f48b008abb15747fe477797122b1c17082eb03f60d4c16c903703ba2b342758777039e0d945bd4acd820a041c0074ac786a62b6c3c7d04706c90d4e6018b8905d60414170810706a607ec5638ad1158a0e640f4878f001d2b1e175835305b240dc0ee8c03171201e417082eb03f62b1c0828107208e003c277878d0b3e2c12563c105020e411c00784ef159a3fec58287770f1e073c65d435385b20bac81b81dd18062e2403c83530d162b1c0828107001e2c94566c2d905ce0db41b58f0d170a309c1fb83f9039e30f45a18265048a1de2563c0790a02410481d468b85d60b84345435386a6041416c82e7020e2b44566800f1eb22b9c592836b15c619d47e9896d158e2bcc1328aef048a1e627acc1930a4e008c083810306da2664388859b1fca05d2601c105020e3d6456f8b8905d6041416c810703ba03d40e78c02a09f073c3f74aef95de2b6a02bc66f00ad25b6280896c95df0e5c5774bf38a5e15424b6c5bf1ee5201e0e7896c8d1707f434547ff866a2fca3f9c7ff0fe61fc410588068fe7081c10987f28fff1fbc82787fe9e7b3cf42bf504f84361fda7c8c4ed0b09150601185409e9b17042988f4c89b7068426d4bd58aba3e425c4cb89178e01e45ea8b2506e241245df504d850e1822825c0e516a92f565e18bd500f241262858391069d2f565c48bc715aa01e40828107177e003c0a6814f16ea2e5400984fb0a3a065c824904b0a921c4c346815d1e1a0fe41fb8b37048a2f52825c4e506da0d445dd83f71f8a2f543098bd8a0932e245e3854316492e2682380790a022e22823c105020e4032820c2eb05c2041c08185290a5e07f403f4b899712153a81dc5bf0a9d2e262e58bdc964b040c47a4085808a021402b4687836e155a2b8c68d0d61062e297818a80f304140838f5900f1154e592857115d501e62a9807905b20bac0f1810505c2041c007814f03fa1a2c582903b164a1a1c5754b25839e074c5c44b05960a07b40f48bac960b11f4239846b08f22c143c1c1eb16491a2e083810300fd154e03c82d905d6078c08282e1020e040c5e58ad5179e2dd40ea800f029e07f45ca903b03de01fc584407985b20bac0f1847d020a11ac083810300f22f2c56a903716ea07548208395001e053c2758765172a154c0c8836502b62eec34585270046166c0ba81e700fe1e0c0328b088aa7053c5ca84eb09ca1db40cb8553178d41060828107001e13941a75037820a041c7ac468795a22b1456681e903a240ea03cc687020a041c03c81d103a63d645664c37820a041c601c00f165b04040818765024e1d5a03cc2d905d6078c0838105001e139423e846b069e01e41ca412b82561e1203cc107020a003c08187650f0613bc27582e100f240dc2cc903b0b9201945964079812601e2343d03f08fa0414235810715d62eac007814d09ca13ac5c4819306ca300c1a7839520821a5c34684db0d0e30da820c1070206149c011829502ea3f94590503f820a041c0a7800ea07704140838777001d15c60e88acc8adf15bc2b884f28a7b05fc29e50398c6a158423f503782a2053c0fd50318946012423f82db1e4940ae06780d5001d3c560e282008fb70cbc25c80d702411f362558a5c8dfb199c37e413f865e034c08e4135826a1f3409587da826b04fc09a882e91eb23d40978f149f9f0c5c3234f2389523f3a75fc6d3066d1446254902a83b30bd410381d882fb0b5c169817d1d7d092e791824a840714440b541ff84060b7c0ff438b890a216c1c541d9837a07627b3c2171ecd40b61eb8460822b05ec08a81fca0570c5c0894f159e2a29227f7c5eb0602159c31d87410e861aec3518fee94f317ac2f68a789fe3126c7f85025890e1c02811c3dd01493cce1858f32a03b00bc0c35009841606f42b4805303b13e567ca8740a00f19541a1466b85f2055c157824a83e701940f9866b07453fc63288f329e2b3c5447a81311fe14016248863e9e4f085c793418382fa060c1624ff58ad229b27f8cd1515053c5647a812710f909563998254821b3f4478a810c99b3125c66c4fef842e055c0eb82cf048d3fb6053810e9fcf05ec0fe4fe3890610ec25f416582ca1ade288850d0b19117e12486b70d7a1b0c37c845f07c93f8621d83e49fb306f410581d89faf055c1234fd18ad6) (ReplayFast.packedGroup 6 0xc8c52046c5837a0be4362469f86120f1a31dc5eb0c75190617e8640847b002c05f41d78d3e1b1411e81d692db25b454a89b30ad22af24b6c9b10aca25b24d8ca9313612f2e18a82f084ef0a7413b4aad8bda2ab22f2c5e51796280a2f2c2ab053e28a2123c22b048d0f7e1ef85e4984f17bc24680ad1cdd305632a8e5a980f0c9c7c5488d815a2232601c14d029e06e25e7cbcf13e52ffe119829097f70cac5fbc30706812f7618d8a4097b317b41244bcf95e62afa5e5c2a513f5035e19780d6978f0cac25e4bc3857a0d0a5dfc2d706792eee2848f3c975b137c2fa4239814208e25d5c5030be92e9e24a8e6e974729045cfc5ff156d2e6e19484bc82cf0c440b3858c972b182c73c4b89862217c4250858c80ef0cc401d8077004e047253ac447087e29d25bdc54516f62a2a5c2cb85056a28a25c2c2a314c52dee21f85e918512a4e2b58a928397072c31d491181920314488460d8a7218325b8c03303fd2da67048d7d03aa31e25b2c4e70afd2d8606980cd001d08c6319823096bb08040fd853520052d56520896502de27ca12dc25b0ab92d462ff8db6968f0c3c1c94b43865e0a3a0c0c32f03011a8e11686a282cf097c2868166967f0cac77340d78972035c0924b2586563252590c5370c112c6e1908a408347068c6eb425b84b6144258bc4a90a22096c2c64ad195a20adc4a6424d804a00a40fd41db861a09340ed4b1381563bea017c673005e04720edc1db05e12c3e090802d1dcd2c262f9825e960b009c06d4b0185ca077257ec52b0c112bce2c58aa295d7009c0704ae786523b82571ce2d1c52168c7154adf837200a47d8418181a6060256dc0d5023d2b4615982a312952b1e0af81e08c9315e40f045758aea1922562c4631e5129f631a81c305e124be2f4843f125d28f6059800e945f40ac09042a182de0a846e849d785ca0b5c17588f0933f0b9416b825e8147048405180e0933328f406388dc82cf059c12f496d8ace267a478cf0b145e0bc2017c02f200508c611882f082c305840f048a7849a0bc2407c25703c1202e2518f248d470cbc17841d98d46076205cc30f01711ffe2b290048ffb16442e947f9861e044a2c8c5910b2613ca010c5270041020e1b680828fd30404818448389063f823eec1a113311f6624d8f38829304b40a4413589fe04d23e8c2af1fdd105e0d0841684ff028413f429580360a523c7c0231951106e299841a8e7f009c711468b86023f4205cc4a30171177e0cd8ef88b9b0cac50443479cea184c30d86191cbd094612883468b7f0c2c7f8455d89523f3a2a9c17b1f69147e5728ae308fd12f63278f2e894f12dc32984d488e70cb4695446b9dce23d21c9c4a71e4909ee1c7839308fd09e613d82cd04f1063e0c78120868f02742ef42e7804e3d6a010c0211fba163a170c447088a10e453e414b899a19520a4c12702621f4209ac24502b9020e011814880f33e240ba4069805a01fa001c003002f00941a9400385c20bac03c8003026a0d4c01481fb007200ac041801717f62f0c58b8ba3209207a45628c14802f01e409a8b2506a600a401c802700560204824847308f2000c21082e105d607ec041801717ee15745ae84051271005e00b808300f20dac1b88b0f15b62e6c5ff804512da01a46034135800601e4175847305c211e41a9868b005600a4012802703f6108409a814b068e2f1c5dd8b5517860b9c202880e868f000c1a9868b05c200a4175802503f6052c09a802b08e611e4013842100f2040c56882e70fba2d440f48afc85cf41242ae836d06e22fea0a5c02b08e611e4013842102061fe43fe8ac70fb104d61a9802b08e611e4001802708420b8401482eb004a07ec345808300f225b40a58b05026a06d43f4414b85c200a4175802503f600ac5dd8b950a3e154a09ac35300560094170802905d607ec3458b050b9a1fe43fe87fb06aa11aa001c00300561e3a08cc0870979000e1a981350232020c03c82d905ce00a401285bf00062e6c5fb8b0f1df207a42da808b0d321acc111850b1fa60d440e4846b07f2059c0b581b104c1000e08c8135004a040c0018b1306da23d2001c083023204d42df82e100520bac01281fb004e005c08180030d161cfa001c347010601e41b68b9f16ba142c1a8814b1df20fe456f869700062cfa39fc8a700723bd43fc45bf85c200a4175802503f6040c5dd8bbf16120db41cc88a713ae23c401c805d101504d68248078823304d40418bc717fe1a2c1a98ae7005200940138ba716362d9429380450232349a2b7c0230e7d15765758bbe826b01e428081351fee04d403c85011ee604d404182eb05c207f42b78353004a2c142ae85bf0b9b1a2c17582d90fde1fa40da81dc8abb1a2c16c82e10392155c01c81b70ab916fe01c85568adf0bac17081fd17762e5428f83530aa72eec0118bcf020600940138b0915e62d541ce81ef0d36231c36f80c706bd04d6041807905d60b842e685bf026a14bc295854b03fa0d4c0128027127a2c142a98b54826b0d4c03c868b05c200a401380090b96140416c82e708f23f4c1a88dc30ade17948008039036e0a3419f860b089204d43ff8bdc8a3f147c2938bac95e71484077817503de2c22575cb9f03d22c4a041c08300f12b562959000938707bc1ce88059386231a3f0c1270fc1154e23980c308f210a417082eb03f6)))) (q (q (ReplayFast.packedGroup 6 0x13e4044859b0c6619fc1ad85df02ee09a42e381750a6e107430841758db606442cd80ef02ee09a40ba81e70c1618d4200835d1ded171e134819109f2166c07786db03620b6c17184690b8e2c345f58997067a2f84797840105ce044c5248735827621f22e3c19109f2166c07786db1f362ca46258997181e3cbc20082e701e22d2a1adc67f032206a40d884f901121b6c39a8b9d06ba0d6c20085c7190631622e3cb9d004e171c5d78b07072e05e45d04c59835206c462d4735835206c45cc8f6b18b119fe33f8f6b0cfe06440d481b109f2022431a8c9f0046328c39a81eb1def31bc60447358e6a0b6c171833d139b0cd44e64ca385da0b8c0fe853118bd327e0d481b1029a327c5ce801d160e009c47a803d00da2d8264fcb9d003a2c1c65187348cff06a40d8867f0e6a327c62c4ca3804e03c459a82e71e8200f4036902a993f008c30d8c0e8e6b2f840118b988e5b2e840118bf88cff06a40d8872d0d0219fc39a4c8f89a2183a33fc681191e19fc5f84c8f8d0209b43128c328e5b0ba417181a903620a3c0c884f90112166c31a82ed0e5a07ec4e08c8f0bbe07ac6398b26991f18d458381ed18e62eba396c2e905c606a40d8828f05da1cb44e0899703f91cb60c881a9036213e4044863503ce1cb45d981eb189631ce299859e8e5b06c4340867f8c3618645f240898b3602245cb456f9772186c5ed4089977202245ab861b17b618945e28fc508322ef479c860a89f306c40da84f917922ee43108bd70c4a3f4c5e244f98e2206c40d481b503220b8c17484f917ce2ea433f8c01004615bc2fe872d1f360a3c5b3869b0dbe3cbc20082e7168b2d140788be68adf06d40d4819103621c4427c8ba90cfe30042938023188231cc0ba869b0dbe3cbc200856f190714c463b456f97520bb417181fd187615bc36e87f7963a306c0498ae917ce0b6c171833d011a0cd43fb4c778c66181a63ac4df0c0d31ce0da8c4103522ea431a81e703d630ec637c5310b3d317e31a8633029a144c279467f836a06a40d882ee8bc3079c2cf42ef97522f9c31a82ed08f618cc177847105c611a4174814d0a2617842798c41051e14cc13681fd187607ac4e044f98c6a11ec177847108d2053427c85130bc219fa27ccc5f09f1146e28d851d1739317e31a8633029a144c27985310cfd316e5cc8c598c362eca33fc67f17df189430c8bf08cff19fc5f28bf11fa62fa63098bee8cff188433f8af98c3630ca33fcfd30c36313a27cc2ed05c607f427c8be10c4218946058fd317f913e627c8beb0c4231247e98625185d13e628d85ab0a9213d427b84f90b5619fc01186dd03d603bc34d86df1e5e10044ca86250fda3f4c1a789db18420f2c227499597d241245f147ed985a412460c467f97322ec43128fd31749171e36d859b0bbe2ebc3f68b9c8a470c2c77b41558b92171c65183d1196e05521c2c1d11ef1055633f852307a20f2c64185c30b9205542918c8f06de0e1208cc5df03d2046434c4385869e0d34270849715f62be464f84c1007a0fac23f800506f905561e583a70b4226540d084fb02aa1474425854918b61c4c0e8868d0709055627d81a118ea31cc0e8851b02aa0e124cac3cb132a3d4c63749958b4213dc4ca8c7318b2212e00d884a932b317c27b85a1003a31dc425c19b03d201e233fc3d11f110e164c9884b132a05647bc837709260bec00a867f070931b60e88c6c8ae315c41144f89805200f2641c5c919053e1e2878ee49ee70c2408740798a3a01e27acc12111e93d4625b832b024100860ca80209e7b0a5404286710d313ce6134871c8443008c0f580ef1f0e0882797c5271f2516661c385989e53055c1568d7c9df70c244054ef9800e02f2517c32b145d3bde32886469dcb125c2248ee49bab0c2c328834087c710ec2f4849107ae12ac7f187070dea0f8a667c7290e15331610d8336891312243ea45758616193c2ba45878abe17bc7ca441b8202161a09ac01502690f7e11b83de806b00d420d42d985d6000c2b182d903c525260618948998304f441e4827826204f44134b09863a0c6c4e5480d901a330466781eb19892036584880d1ba93bd6180863c9ceb181c1494443895e12ac48a443d888610f2188c3110b19388e0a68e229cdf12a42c6414989760522117c3db045d1a8e08186a29cbf18242144e2382a2077a6efc817076e2042283c5030a0e097a58bc311162d375e15f86589b6f351c73082731bbd05260a484bb09b204f43e44dab82621f9a695c4e31f21063e29c8faf031d1bc60278828845f08bc3784c7f89ca13bc2c248a781be0292417c131028a04f4417434b8a160d2a026c051009a20c2129c253114d2936243848514992c260f681e91be920360f78e2c843b05340a984f109ca2c2210ccc7f03aa360a108c21904220874491443d887a2032497c301125d34a62518c9283e308140f8416982d2078a0f8c1bd03e12e9e5cf8e3a955b049c45f4a939236049c44e49998bd62e9a13ec2f104fa07ea488c911133117762ee85f509be3d4250fca93155a287a549c5eb152532a6286816a992b003407046d98db23254096869f1235325609c889c986f0bec61b4c3d82ae253261bc48f1b5530ae77b8f7c945f12e4517488d81522232549c5e9143518ee2b3863a936707bc6ee49b185ee18fa320cd290c81178629b85e08647) (q (ReplayFast.packedGroup 6 0x1ca42db4b2785620952590c20f0b752c36182834095ff16ac1fa4af99c62102469e456d89be139c2c044dd852a13742b64af784da07ac0b94aef89f61522572c309181918fe1808567090e18fa4fec1d30b1d13fe27f81cf0eee19b22b8c4ff04820cd42b88158915b151c2a188ac93c33b7c1ff452386860cf41858654834b126c291419d834a2e5c0ce8bb893872ef45ed8403178906960cd81a5173126fe625861b17d520162388469191d1fee23882e3132e11aa2efc1e70bbd171e7ea85c68fef14d42cf453995ea184c57b41e38c6614e4826408983c6022436dc47105c6144e16e8f5889b3310c3098c50829718c40a5439994e6162c542414989b2052457741e383c626fc3fb8089195a144c62f8f530db6010a045c39901161fea36dc1c905c60bb4012802903f6009c16d80810e1e01f436d8bf916222e745de8c090736270a36dc2e305da07ec03e86db100a2d4c5ab8b5f15fe2dac1cc89c38b5a07a44f2480588e20b8c17681fb00fa04941748477100a2f245858b9717a614ac14b84291385201603e880517422c1c5d783990b5a07b44f2480588e201f41718125100a2c5459385ad03d60e5c4f2480580fa11c417182e908ee07a44f08c3b183e14ac1cc8297085220124f0c1e908e211dc1ce88c713ca031c2d689e11836365421446db86da2f0458a8ba10db6307a0f1c08903c5066617182e9052e11c409289fd16a62dac5ad8aff03d20e740cc893693fb2b945838b0d13fa2ca2572cae517322ecc5d7840904de07b44e24ae593862fac62589fd833210244a449bf811201024c1c37106d630023fbc08900560102396cc4b0c2631220f1c1e319591b7e0408c19185e024c58c8bc5174a1b6e2d5819b00360fd20f2c02b03c91a6e0f689748d030b6c171867f899a0cf430746798b6a16a45e94611883219e2145c6330a720a2c30846798c6619e220ac633082918963098bb08be718d42cf45e18c662c8220ac537082a181a0f1c2ed05b6078a2efc63518e5171e31a82ed05c614cc4cb81fb0b3d163e2d383f483c741240f145598c66181c304840104d2149e7758f2e883b1064303435d87ee17ca177c2db05c618c419e865682e318cc57e4089835206c4044817105de0d74479841d05d20b8c146847108ee1084305441d85b60ba47e285130d6a3f4c1fc826102d6149c20e8be08a4f0fe47e982ed05b60db429385591329149e3108b4901ce2db21afc3fb0be50d760b8808903620d741af8fd30a2b14545f88621189d145630d8be8883b1884605435f86be2fbc5fe435d85de11c423b835d08463d821aec2ef03620b6c23882e308d20d7419e81210a260d4428a8113005620bc1b1873708391456289903286bb00ac01e81b106ba05c227cc82f083b1074097812710e11076474813b106d0d7616d82e3067a10741e8860f06b9107616d82e3067a18c432b835d97ea186c62942ef85de1a041ae435b97de0d6a1aec1b105de3dac0b8835b05de06c47b58bef02e10bbe0b88089036206a40c8847108ee0bbc62f841d083e14c427c835d17fa0dc45fc435d86de0d745e244f983520b8c0d8808902e206441778c5f08e211dc20e841f0c0a144c1a7802705b611a419e8f25007a18c428a83cf079a195c4178b8517e9107617786b508320fe427c42ef85c60ba4177828f05ce13e420e451588e20b8c0498ee689f30bb416d82e90a260d3c7e9826102d61c3c0f18563209213e41b68c230c36265227cc2db05d20984171828f17c22ef45ce8c0f167a302c5fc826d048616d44fe441d85d20b8c14782ed05b60d7c5f08bbd173a303c5fe826d06e22fe4824833d180a078c56e833503a6260a1afc36f06b72be45f242ef85de317c1ad8bbd06de2f121adc53106b60d7617682e303fa0b6c1b7836d174a2f9460c8c2f03d641243f6833d03c62b9419a81d312d50d6e5f0862517f90bbe28d8f7701020bbc5f08bbd173a31dc2988c090b5607ac305826902e61a64359903c85df18cc1b686071eee020416d82e909be14c4227844d05de0d6c3968ba1183e16ac7e983f907ea09840e4816a86b73ddc1e68f5285df2f041e6834e82e306c40d481b503220bb41718be717522f240b88c010046149c177835b04d209b46208c5f0a6207f461d81eb01de1a6c36f860b179210041af8397073a1fda1adcbc917ce0b6c171835b067a0cd4516435b97523004293802305c60ba41478c5f0a6230ec5e48be705b60b8c19e833506b602047bb435b8c6207ac80c85a10cae310a177c1b503622d9c0758be682e306d45e481a9175206c4177817117522f9c5b3826b05d20b8c14682ed06ba265c0fe835a86bb2ea45f38b6704d60ba4171828d05da1072177c1b503522ea40d88be705da0b8c1748f6b18820a3c13682ef06ba10760fd835b97922f9c16d82e306b50d7617781b503522ea40d88be71ed6310413682e905c60a3c5e482ed05b6265c0fe835b867a0cd44df42ef836a2f240d48ba902e307ac0f48c3b132e2c72044c1b5011205c41778c0082e302240da819109f2166c0d88be703522ea45e4817116ce1b6c01185270f1e1c7479780ef052a079c13485c708023f6c61d42ef836a06a40d8808905de2f220b8c635003e163c13580ef0a2a05c42f08c3a82ef048403d4089811205d623882e31eb10226044851518bd02260c881a90362) (ReplayFast.packedGroup 6 0xd9c2928041007a02040c8847b0c6611c4234863108ee13444028333057a19542d085d51e26107c11486b10d1a13d47ad8395013113d6234847109a21494639847b05b60b8c09083951e4a0d3c41484f5122219b456545258ab207444c18c2c813311a423b809886cf0d9c020439b97420dc45d2436789ee31cc17682e303560e6c60d8c39175207442d98367132e175461d81fd0a810d9e60d8c390b6607445d482ed05c62c740fd81e912ea0d9c2ea439b83560e6c5d08371174a10547e9862517650e6e27b81ab18e60bb4171869303f60d9c2ea85df0d361c644ba89e50a4a07441cd8b228e3311ec238846908ee07a43c1469b8ab2307c34d8b148d270bb417189970baa07f41c0c3810bbf19e42d88c1c870311ec2348395083a26844ba81eb188a307c1c08af089ef31cc044847b08e211a423b80f5170e177c79b84f706e22e0c2e9c4151fa62e443098b8e89ef11dc23d808908e211a45c385df1e6e2e2c27b80f51b720bb417186db03562dcc4258b03132e174c2ea852503fa07ac4ed45df811203d41b6841d0ba702245c580f508f611a41ca8acf0702264a2accc77183910760448559083a2e2a2acc1d1039e2bb20adc1ab03f503be31a863302b6053c077441d83a62b3a0c5c0290315056e213815a83c71744343415b82b6078c0db808905b60b8c17486751fa60b7413282970589078e010815b03c606dc20e44d9954227b42c58ab887330e644ee441d88ee11c420f808905da0b6c17185570b8a172c2e881fd03be136420e8ba1174a2ecc5d7836b072e100c53744d988ee11c420f8bc513862f045e9836b072e29ba20ec41d09b214940f58935126e0d5449c452581122e340e88c4489b302240c98205170603d45c8840306d6276220ec08906be064c5c18b8d1722100c0f5897086bf24a449383551255078e0db815d973a02245be82ed05b60b8c2ab8bbd0b8a172c0c981fd1812077c60281eb03a2248a0adc1b715a9008653c802102ba310c0db815d1886056c608850508e211dc6ca8c5305ba2dbc214840912bd067e319852b0c0d05760ae8c35033e00840f18bb502b630441af8c4d02ba30d41b78089172613ec26c435f82b630440ae8c350c6611c423b835f176a35cc0ae819f18690d7e0cf80891726065c1b78cc682bb056c6088089172613ec29f802105da18cc16d8631083a0d7c0f18bb50a4a0db46128fd3209231445ef8c4703be16c40e885591e2609a438e86970d1a05740ac8b4d0bd617b41fc89a88ab302245c98bdf188e074417682db03be2ed41718c4d03fa174c2a0c1eb12e91496010835f03c62ed420e8089172613ec0ad8c110ab214c462684d98a822f7a211c1ab00cd10760448b9303422f7a0adc02102b6310c29681b72001056e0ad8c3511e60d7e629853f1fa613620aec08917260054319863102ba04d411d8fb918a105c60f5808d0fe5056e479815b0a5a05c20cfc61918a505c60b88c5282b723cc629815b02e31864621415b8c6a18cc2828f9706c900865fa808917260bb423882e305d211dc5ef819f00420094014802b004e2cbc0fd8bb518222dbc14681e904d61e3c629842908122712010c02102b605c4807833f8c660b8c174828f051a14ac20e428b811218cc16d863105d20a2a0b8c15b0042022416d86330c620ba40b8828b8a060d7c5d5417182e2314c5fa861718a105d649f82a51281056e0108fd318862fd43108c50804300845da8fd50c6611c423b815b1ae6107a0adcc351822056c0ba8bf50516177a0adc14f0c6a18cc1b78c4301df14bc28284f2804330d40448b9317ea2f7c0cf80ef16de0cfc608871900421a5c346815a867f0b8c174816d051a17845b7816d186a02245c98bf517be067c238847718a6108c2038f6303722522077cc3517ea03bc7b585de81df2fd45ef8c3501de1a5c346816d01122e4c0cf82db05c60cfc1768c110d26149462681fd03d627340adc08917260dac612904915f6056c623478f811218cc4998afd15bd1a4e61a8bf50bbf1874629452581122e4c5ef819f0a621564298836b06de30943498c4281df02245c9819f0c6a149460880230f1e03bc7cd81e7189a31bc629452581122e4c0cf8f6b18a614941368af702e6177c6264cc78a62156253ccbdf032202245c9819300ce2ed2506ca791ace2832086c30300a60432656c2e505ae09723f9c1a1039e1fca286c50d17a920a6098813d1051328e03a83311e75327e1988ccc993b12e45944c8f85723d7a4d9ccc71366392a641c3291e3d317e22284be8d3f0ac431641a38caa1a7a0cacd75032a067c0d081931bc1065662f8195034531ee23882e308d531de04480f503a22f02339c1ab0ce5161e24683d7015a161a639c2db05da02240ee4c5f9ba2065c70340d780ea035a1afc35f04b9316e18283c698b337240cd8d7a989f07442b84b2980ea2ca2611c2d7050a07ea1fdc55d07f6144260ccdcf1c9a064c7024bf9875a0ddc6c84bf19a5202fc087480f901e32ca1c4c3ad071115de32785771e652fbe2a28e6684c30c141304be98bd22ec236cc65d0db12ec617b8efe84c308b415c826096db0eac1c54af995f2385233bc32b0ced2dae318865696a7385c6bf81d518f52d2e1948f82969306dc2aa44d3896e1274269438589fa0e1259ec1cf19392ca61988ee6933712544cd894e8b6f))) (q (ReplayFast.packedGroup 6 0x2f246008089170e0bb416d847105c611a43188b1d003a011402a8ae903ba3c9477381cf01160f441e685831872108c5d481fb02b2163c03e8c3a80ab2f240228b1d01122e1c17682db05c6010c0d58ba903f607a457481dd209d01160438b1c8037008c0778001011a2c7400d80871791006e01180ef0002023458e85c7187602245c383a705da0b8c5e48fd503fa056420f8ba91792148414a86970cde006c0448b8705da0b6c3188ae903ba004c0228425039e02144fe837700aa266c4bb40238046008400085c7010601e404482ed05b611c417184690c620774792808d1dce023c04c8fa10cae173c1e8841d08f9026632980cb0cc61f9409387d2811f0bb416d808903ba18c432a8099011502360158178811720a4556885080f316ac2d890491889008e0108001010601e463984230116022417682e3011a0d741b783c903fa023c5d98b911866312c1af802303d613342d58aff12e6051c110408f8042000404680790106108c0458c7306ba0dbc1e483a70c6605c4304860b09be052c20c808f0dbe3dda0a5c2e308e211dc09084210296133422882db08d20fe41a78113079e05220b8c0210002023403c80830846022c639835d06de0f241d381710296133430782bd0042173c16d84691e4a107441f813d125905c617682e303fa0dbc0458ba5011e30bc0f5817112450f26319847108ee17240a58c331e263e9c390435d8c6611c423b8c0f06ba1724789872102963e9a1aec35d173a0bb417181fd181207ac49181710c1611c4171844717fa133420c8973024204c4459417188e20b8c14482bd0242177c4b5408d80420004041807918e6108c17682e302e202341ae83c90b9207f460481eb12f10f260a5861917f90d760448b7d039e2b72046c08300020e9c010836f011a0d74047c089170607443f6408d86de0004041842302e231cc28d808b0112023c5c186130119023e01080010106108c0b88c73011602240a584cd0b421724307808f066608845c6435f874e07443f6835d829602662e7841c811f0dbc01080010106108c0b8851b0116150c309808d029613342e4860f066608840478c48811b11ec16d847108d211dc618859d0132044c5a0837f0a3e005479e808d02162c6404987ca82e32e741b78ba5011e189203cc0790001022e04481a103362dca041c001004201e4045808302e22f142278451011e0fe45eb8b390c262f6c20c80e516ad05c6318836f0c32187c5de8bdb17ae178415c8fba8117183c041c4cd178a0dbc30c8bbd11e62f6a03cc47105c611ac02cc02502f100de0448b76800305c4045802101de000401b8059010602245cb8bc116ee2f4c585867909f6065c0f7801b00f1020e17184711eb20094044803d172e2f045bb8bd309f6065c0418bbd11ea00940368f6106ca033c806417181de00045e4408b81de00045e4800101de022c5e083711789022e0458056811f18cc318850f06b901665e48bc100b2015c1b88bc5011710547e98f8480b32f240448b77172e065c28e8bc10c661fec5de80590e3a149c2cd84010e221c845778bdb0b5e184c5e6873917ad01665e4863304d23c4c5ed86190c262f147e98bd6806f0004077805908e20b8c045846b00ae00dc671408b88e20b8c4cb8c6b00ae0a147ac405981de000402c8bc117a6022c5de839714e5022e02c81ab08e20b8c37d8f5880b33f5402bcbc917820db45de400181de008431a863118e6022c2858f0d1b8615fc1bf85a10b820d7c211847b08e211a423b800115d22b841c083710a3e10547e985388003022423d847108d211dc1e4800101ea2e1c1b8836d1706174c79b400182b2004c0e7805918362ea404781eb07ea088c00080570d6101660e7801309b61a3c338817117420e6c04783f900b2042c59a43c99876307c1b8836d185e302420a8fd30e590e065748ae106da2b721afc08b004218d463986310a1615fc2e080ef05da0b8c1af81fd07920e04012841f13b90e06077808b004218d463986310a1615fc2e0835f07920bb417181fd0b42370c1bf8380883f07b438c8b06870300f416d847105c611a423588f51e4a01b41c043c9811230ec60f8b8d15e22ebc26d8f550fb90e0647a82e308e23d640208191007a0204044847b08d211dc1c080f516e607ac36e878d1e6e40ac7b0438187022ea457481eb100d0e0627d8517082e15245698ae10e2a07ac3798857027a0f221afc1ab0db5022e0458c73083a26720acc1a103262ea2045c02101de13dc63982ed08e20b8c0ac80290056009c01284f5024a07ec1af836703d20e042ac81d1011630121c0c96f0fde017c45943678a822c721afc4f7005600a427a819305da0b8c01281fb08e2009c639847700720d9c292842112460d7c0f48b1086cf00e427b819305da00a4171802503f600ac0138c73011218d416d82e91fa60e042cf84df0a620d4414b83f904ca0b120acc02101de13dc6398367008206440d5841f007a13d41c085f3187213f40ac45f3804203bc63984f706ce01040c881ab083e00f427a838109f605622efc12f1165150658a836d162105660408fd30c6a11ec2348395083a0d3c1a684df07f2056434786b30be6079c34e822282b319b40ac8af5048a2b221c0c2ed05c618c42ea81fd0cae0ccc1c08c1b1872300461d81d10b66088227acba9173a0db45d0441f89ee) (q (ReplayFast.packedGroup 6 0x53c0a68c1884230cec3c384e5029e13c40a685f504ee39347028dcf0b62064c76b81b70ed906563c5833d070205340a78195032208421fdc761027a1efa1cdc39b0f8615a43db439b8ad6159c3da4381860a0c243e3877518060e0427584e50a9d0e062788c03175614fc538839b0eb21d7c3ad83810882121c77a87410cca1a7a1cdc7a3001a02ec09e8365056202a467f41d5873607540e98d8a873731c40e88c80842313ac2728554833f08442f5819e833701d40fd401d80063c2c184830509d6139400e8b4903350d7e1af87568337066c137435f827a1e12137c0090081066e0018f0b060a0c241cd801d0676066c14c84ef09d6139400682bd1f3a09bc3ac87790f2a049c09e87670f3a17340ac8799012616143cb85db0752014c3cf859918f909be27284f10bea000c78582f309de0534137835f082a0e041fd80a90b0a339220ac14d1b9d09be3ab878904de1dec24a822b0bd619021afc4ef09ca0d7c1228cfb039e0e041fd858518c10fee093813d06ca05642f5876886bf139427885f509de13ac1af8cf91c8238e42bf8c7f079e38941338e1b19020db4085875a86bf139427885f5039e329a0cdc4e5001a13c40a6874b0ea21d3c1fd819b1f3a17d41af80a918c6339c0e78cf883371d44272814f09e205343a681570bea0d7c6c78dc5033635e21fdc75109ca13c40a681b70bea1d340ab835f1b9d0fd66cc84151c1100761a184ef09ca00340a683f507f6300c00e80bb1b32382467e826f082b073c64243fb86860fec27784e5029e05340ca801d1b32378c0c98e0887f70d0c27784e5029e054427887710ee617d42f58de51c1a39b42bf85c103fa39c40f5876e87eb053c0a683f518060654158877087eb0d0c27784e509e200745d584eb09ca00340a680bb01e20f243ac813d0a9e29c43ce43c999fa344c1208ce4873702041cbc00900790e062f5876086cf1e7c2f587c286cb1e742f587be86bf1d4c2f5875086bb0cac1858f0a86b70c1c0a8814d03b903860a78009001a054c06e8b4301c10cfe3d6813b0ec50c7e24c8d7085df13bc2728f2d062615f471142e3863e1daa146c2d3051e106414642db820218c418b8f0a852b13ac0a784f11ce90a2e3d185eb0f8d09de3bc85eb0f1109be3bc80a90ead097e25784b315450886795876284231e842f687ba833f17a43cd419d845609da0ccc3ad1b5d05e62968ffe82ef08045ea81fa82eb0cac6ea417186aa38020aec62f091a1b2a0acc4b70045052e19880750239051e1038f7c826f17b41f240ef837e03ba099c1bf1e7603be0fd8f090a1a077204dc4b7141232e4090409984de09ac6ed408f9a8609b4699408d9dda3b9a042c31719a9020e018836280b31c6c07a4055896a1b3a011c499079a1352010c5d10aad007e1b284e706f9006e32683fb1d75000601080010036007c011868100a9015e1fc8e2080ab022417482db0a7e3f4c31982e303720cf416e860f051a1454304860b09be1cdc1a8402380ae0154000801b003e11c41718f5900b218440148fd505ba06442b78c7b0046022423d847108d211dc4df85ab01061c4c042803d1e6e02245bc82db05c6024c19e80f5072e21da042c68d05b611a420b8ad90e2e2b247928fe8810702245778b790c362e4202bc0550042000400d801f05b60b8c33f853f1faa3f4c02b82ef0b4200a40448083010a02041c080410322023c1b68be116fa0234605408f81122f8c07a8c21011b073c2b8408588e20b8c7bb8176810700a46da40598c6a1fda02ac0210002007c00d82db05c600a43408055067a183c01e838711e9015629f802905de053c31a863300aa07e42ea850b09e605fc02040559faa0b8c29f8fd300ae0bbc2d0808905da08041b385c100ce0644043805506da2f8c07a8c210ab215c202ac08917c22df46058c4f1809008e28c85171895007e00f801b0002008c319847108ee35cc1ad40239faa007e0008089003614fc0dc802100aa016416e82e305b60cf4044853f03720674176847105d20a340908083010a2f945dc8b9916b60dc400f8be30b92173c0468c73132a008c0fe8beb0422163a042c085066a02341cd826b16c60dc45af408d81120bb416d85cf03be008c4924085972e09ac5ab408388e211a44a388a5026e04cc4a587eb07a2134202cc2e30002022400d853f037211c4289405580020bbc0104045808a01544bd856512f901562b585671425011650a897f0ad2288a00dc01b0002008404482db05c60ba419e804504be0a2c02a40458042000400d82e305b60cf4318804500b22dac32c80270c6a18cc28282dd06a2403c2a58449067e325427940458042000417182db067a015417186310c6600845d58001008a0b6c19e863516d6196433a850506a2403c77280830a961e8c279408396d617147a7819f05da0b8c0fe833f00820574012819917720adc0ba404585c60b6c19e863308d218c411d8bab008a2dac04280070105021611d80450c6a18cc16d84690082152c2a684f3001a020e79280ba80f3009c04d80e10e6e02fa02cc2e305b60cf402ac47108d218c432b860f0ba21342022c089008a2de45c78243166501167c08241048a2cea011c089083a2ddc56b81d5179900762e5857e803700045a28be705b60224174859d04be0b6c2348f250bf603ac5b3400181de0004011801b00b2) (ReplayFast.packedGroup 6 0x12e41958121019e15bc2ac851e8adf0c4c16d8f728ab312e41958121019e2c3c0818f9f0e3e3dcc234824e8a9f050c2a6c1451011152602584671925036e14e80da86bb050c09e87d485df057c77e81e10c86267a128c251194a0bbc271835c817f001c05f4137887e04da2a0c3290a73195479a452789c632d228fc32b0efd146628c8141103d146628c851e8a4b150c315452186520c1c0df900b0d29147e40f8139112d146628c8d1514b9075e771862f13623dec22b81d68a370c744f645198a322ada1c0c30107010c6615883188a33050c40f4517887e17a4614890a8a2b40740c380331de5144e19382bd0efd1436254857684b7096c1a14137815a04da285c4990796129a281c65315c913ee0e2815289ef133c77344f58aa213ce281850105dd13c625c84a3011913be189810e89d712b45b644e59f9a081c61543dd87ba033c0598f7089b70ecc25f4235846a133e038806d001d0b2609f832f09463b9c23782c9099504fe038813e899704ac5c0447780e211da257c16f04f112861e68fa288fb0de4070447b87f23db223bc06d02563db21d2c6fd074911ae000847e884b0d6c1b044218ca62fda20fc4b7093a135220ec49d09a10f9e2b2894e85770f9c22983e8830308b415d8181001d0fee1898f088737126c2c642c98592012a1cbc4b7070b054c090436585ea331208ac32d057a045219fc4070806351216dc0bb101602fa14ac07503fd0a362db874284e335146a584031a8d026e04d80a9015a21e204dc85f0156282a033c1a900cd0026004809a843b002465c4211801228ba0e6c0091479054e0048b6082a300242c8414f80121ff20a6c009205504ae0048f3e8227002482240e1801213ca007c009001d023e2318120801b042c63c4009867e10741cb808f039a0cfc00684bb001205440a6824909de139408980e1061e0e4c2c28e45070a0e6a070c4e509e217d40708e4c822712ec004865881c305141fd87aa801b003420e833f072e023e004808f04e21eb41038790801b073420e833f01c20e5c19f841d039a044c25b800907a21cf4215812b05a60bcc1878121018602041088d93014e01e4006829901f219f436a83370f5904ae66a833e82270cfc20e81cd00120b6c25b849d0cae1394277857f09aa391409583cd072d038600487a9056a139427880e108a2113c05c87db0bea0d941618e0c81c31ebc22386591c65003624e814f02a6038439b84b5001a0a34268400d801a044c10e80be81c313ac278860701c20a5220ec33f00121eb4097876a87f717ac3c9400982a205341248008867f0fec19f42e3892e1132108c7ad05c608440478754882f12dc20ac49b07a23f0a1fdc151029a40a40044385828a0e121cdc77d0f5615ac3d343858f7e1e142b587b28703159c1d984870e490d9e1808fcd0ad6132a137c33104dd0d7e252858c846708cc811435d89da16021adc4df069d0ce61c281d10eed0c6624385eb0e661c02145c2b10bd630a414542ef862e39ba11ac11f023a118c7764133862a18c419681bf05b208d409942db839a0bba086c4930219026624b809880ab112402a42d1864e323a13bc2df04ed075e17c81d681472c3c051427d865a09f2145c2f90c75076e1538b50811302240ed42538112094a13bc2ed13ad09c63c5814d02a209241ad833e833f067c66b81e91c0509be3188bca84930c4c0ee4221832606846ff41cd9e560cfc79581cd0ed6049c3b14211863a1e420e6c1030c620d720d2c1bd0b161aa43814195879a0c7a07ec4b70241036e1158c26813312d422484ce811f053c0a883310335007620c844e801306940ca801d06520c9c195831905a613ac004800d09e218243c5876b0f2203f406d814f011e0afc04c877481fb1dac07e81bd029e054c0a682050eea0afc12e82110f62029c06282a7088e34d46918d4b16b203e413881cd0cfa1b1a04cc16f018a34ca047c2210132023c69c409984e602646e842219c1e02646a142118012003406d41a5803a0c9c3d24195803a0c9c3d2821101fa06943178195003a0ca418c87a30f161e4417e822b037a0a7c36686c70e8e1aec34582490f7202a4798876284230074195876a834b0074195876b0f8e049c110419f8b1226cc0f681eb198506563c5828b09e2007419384eb0c12179c16981950c8e12843d185ed0f79065619583270652179c0d287c1063213bc275814f0c9e0ce47d287a30f4a1f143b5879105f208ac14f820b01fa12bc0de8e0f1ba2382c5db82d103de09cc344811a803b000400e412b87361e243c385650f010076004801d061604ac13b833c8257007416d815102a60c2c17880030ac616fc08181950eae04ac3b2419586160cf416d8415029a09bc001401d89ca13c400e819504220d7c1828309067617d40a681d50ac600240cf83810ad6159c1b383fb0bb600f41e780cb0f6604f43ae43fb89d613945a443818ec20fec24b8139024e1d4c3b485cd096e024c26a435f8422065400e815102a60bc41af814d02021054137c0090206003413780db070109be15e826e87030e040e88b3101ca2d3a1c0d04b166d0d7e0048277857e0102108c15102a608441828b2d05e108460ca801d02a200240a9821106a60bc2108c56309ca13c4184833b0eae08442d085f504ee0e043b681b70bb60d7c09c80cb0e9d105600680ba8703))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c1734367826200cc477421d8066077e09e8874806700cc18481310096077c0d38b9b1f320a641b3821d07563bec49088df118a16e448743ab88660d9c1848c0d1736069c09884bb1b02144c0b183ab11b222bc4618157095e174c07a44af804223d422785471b750eae0d384330c7223121b3c0751652052c23183bd05ce3f2a10ecb9b034e04c445e8913088a13ac48141df8262121410e84ab08660d9c5e381df097a12bc4fb8aa7148a0eac06485ff064212fc38286bf0dda06747e38a2701722ad2257c32b0efe0a640ef8433095e02e431283ab09d60f8c4d5462594722a7c4d385b98bfe24ba257c1df1df612ba25ec433097636042898efb089617dc25789f71372289c55a89690bda16e2257c4330956121433687450dfe12fc1d58a19076e2a7a1b3c4330262121425d83670c16037c46f80c90bfe0a9c6b08d6b0896193c312892086cf10cc2558131064e360425e892111b60d9c1db890e86cf34a46c0848506ce12fc1c587071dc61a021b3cd290a2636041d58367118d087648a8bc703be0872019c131027a012c2578b9b0c7610cc2fc80330c3518ee41a88950066111444284eb109d12be09e8485087a12ac21985f9178e0cac42e861b1116228c18383ab067a12fc14c87050e0e1afc771902510ca36047708867109203242ff84ae887b04f444b43bd859203343a4421d935e2a841de8aba83bf0cac6498f7308c62cfc090806d043900ce0a58b2908e201d4198810317f61a545a58f3b0a42077c01985932005012e025843d028618ec64e88168c7710f40988900890715a4532443d828618ec241835d1e56153477d843c8d1b0a9c17c822b015a2f6231dc63b09722ca4025468b842e055c6c34689918215ac48e468191861c0445a4185830a05fc162467f8f92014c3eb4581a05e16040e381fc8cf302d4338c06f00e6003a337cf351e5619521fdc1bf02d1069e0df825302d20ca43bf8f3506120fec0d385c1190519b67e687011301199e6c088648703162c10583808cc730a438041a5864206921dec44509d507c619081f080970ef4025813d0262050c4418901102e3cac04687db1536285c77d8a3501b62a3a0f8c16f03e116e61028e2e877b012c1de813d0262050c42e88cb10023cac04687db13ee26f477d89cb01b627aa0f9c20b037a0c941bb858b03e50ef60258663077a3bec79581430c0a120c21e43bd8b72198c02583bd1e56198a1dec131123e0eec490843b118a0ef42c589088877248448f83091a5210ec48746638b72012c09e8131107a19dc02d888b114212b42c581990cce1c2c44583ab095a121462f4647827a21722dcc04b0b722f1c31d464182861f5231dc5b91e5617e230fc131107916e6025861f0b72050c31d8efb0c0a10f621e88250fea13ac40d463b826216e44628445124218e627589088c4b128c05c8fcb11b6029c77445d38756241a1b3c5d31152233c0de820502ae0d9a30fc5b9027a111430dc8a3111613ac42a4611838201fa220c441097d16e6241804b0c22324c69484631ee616e4195808d1c4204822dccf731a5204c42dc880f0ac6186c1d589088c371114053848512423d2448745b9826211144848485095a0eac25f87071dc616e2308c04b0906183e2fc8605865612e409086770c07033c26745f9826233022f9c131027a1f6c41e45e18ad217e22efc56b158505a618481690491174e09888ba8b8f0144378457392423f3446241618ae605822dcc9210e02236a2c3c5650ad2230a2c2c209118901961d685b880bb0174032442f8b6616121cbc32f072d0ede217858685b30afc2fb42538d2a06fc19482d9060e094a0d2c20b0349012e1db8a8d076e012c1d78a6c876f012c1db83ab14e50ed61da8dde838707040e1837c8b73162c2b485b889cb0534090414785ea051a025c1450095119e25c83d909e21fa403884ca87bb0bdc27243bd8602082c670408d89720f7411a814d099e023215dc13111dd012e2dd85c7149e2934098813d009620bc47688e3088a12b425f838b0e0e22dc37a83131a52043c47280a70bd20aea025ca4d14a6111443a8a69095a12fc1c5870713223b8c64983bd08ce0f7411a84cf0095171e09e85be8b73082c2dc45bf9e5621d22ddc143101116de4db85651371156654c863f1535023677382df0ab20232032c8010fce019440d459f868e3ada0c9ce331bf2064c6e04599860e301a0d3c1a71ead067e0cf89b28467180c302823283bf06fc1838fad169617040d381de8aff17b4486425384a60772119c2810afd057e2718a7681a3138c26f8e5e80c3057c6568efc80bf0344119405d80c2017402f40619212018446545919bba38f40cb8d8e80930cac25c81030242084402484108b1f137c395458d9c3e161474f85ab1d4916162d385b11d41017e02f89e68a9307042a4457f94fa03822bec6b503c109be0df826e8ae315c41d983ab102915c640c83bb102515862b0804906f90f0615a82a7078115be2fb82cb1d8d036606c80d1001d0f0615889f88597295c50285e913fd0576165815c81ab17a41f2404b81aa05347cf804a877b281c8128a68876b0f041da83bd14d51566233804a8a9f0b7c5878f9e8a3f121c256858b097e333c2dd44838a3e050c6d5443b88760eec24285e90aca18e43a087450dee1bfc25f84591fda120a28fc35d0a9e) (q (ReplayFast.packedGroup 6 0x3902118c22b06421b14370421f864a3a9a0e5c22b05f21b4c0e586b9048d00360068cee839718bc36886d30d863b8c0e541d78abe17bc057824a826711dc27840f3865e0e12077cf65069211f205bc1d70da5022616a8da480d300b47ae8068805f00bc18a813304a2040c04481bf193e01d4198823101dd02261288103026600bc18a838b06562f1c5fd833d043e360405b80f30be22e240448b0104c903ce28a8bcf00fa2d5467680f308a237d205bc02f062a0e2c128832b067a04cc6c08bfb043e2f1c79581030c62093c12b81c1047202dc267821105ce3bca11ccbcf00fa3be40c3823916aa35dc4b281a10aae37f211ccbcf00fa2d546ec421f857e0bba0d6c1ad043e27bc1068960835b274452f820f129904ce017838b035a2e6c12881bf0206327c03a826f02963c640998238835b0e2c0d68a2104b20e2c79586051525096612c8f2b00fa182c55f889d14822adc20580a9173e032468c85fb1ad10966017838b064e09643278bf684b30e2c017831504a21f6c603807d157e27cc55b8965081610e4107844f1c5909467958a92845b096429141f380de3c520edc6131b1900be017838b035b3cac5e38a9282e30f3c04a4165842a081c49d413780ea04fc0a5816508e500be0178abe80cb151415783e2805f0e2c185806502e20cac770802f1f3232740a58d81026e259430589b51482085c2a28ba6826f3c440d68294805f0e2c032817106563b84185807d081604dc19e89b512ca2d5410b85451bb238dc297802e826f0e2c0b8806506563b8418582b9026e102c03e81db12c905c6549838b02e201946c08ae706163e64798851101662c5c2b684f5136a246c4b28a41018a085c2a28b051a7d05c64da8a9307163cc40b841db856e2fba0b8c1f3123504de15c822d0a0e15445f9852b05a1019609b8065193a076c22780830c1629045518ab715062e7c0b841db80ca052c03a810307160c2c7cc8631027e09f40b2c0cd038a003a032c9b500ca0e2c0b2813700fa28842058f3105f229044f9889d0456082c0de8b1b01f62f4436286c90d82016c0ed8677156d04de1c5813700c905961c58065094a0c2c603816500fa288420589f312ca082c1d641379e622a4a032c9b505fe01945498a210c620e2c18582ff06520404288831704a20bc40dd80a71f320a6454b82f912362904191822b1df62abc245868d087e17b435e845f0df2117409b4317862e2a4a1c4c8ab024e211218bc38b0616301c17f8329062e28844b28a970712085c0ab856909e62fcc2c08d8687132884793896485ff26d479589f3113a2a5c17f8aa283e727cc55181f3152d0bfe2b482ff0926014c35286e907110bfe17f90088877085c1d6440b95e627ca1f1ce071a3e35f21c5c38b14c50f5e0e38f2087ab10d4292437b872a0dec00743bd8a860ec42de438b82763cac44e42f585ea0e2a1ddd01b052d0c5e18b84a90d6e05aa1dac2f70536075c75f43ad82ae362210fc21f042624ea1cfc49b0ca2135206ac3d701a907662b58fcd03b21d0a1cbc4b120590e2e7ec8acd028d0d9e1578fd686c312e427243198b9202520f9c3ad096607ca0c4c1890bb10b2603683968107020c1b0427986963da42ed415d811a0572041c0830a663f540ff4033806609e40a28a4e84f300cc025813d110604c448082c9073e09e44d18a91095610cc54c8a8d07663cac54d8559090e216a164c033059205140988a4f178e2402164c145059200cc0258a91149e2a6c1848319142e04c40a180b91202205c547832b02ba360419e89a3146a0a642dc4319809600cc548843305920edc54783190262050c2ff8901102e068c51a42c9806604f444141a3827e0b2403684ca83330ab466e415d86260574649810f08c602cc267811e82bb0c4c649810f027e11a40598f9f0d4500ce0a2803280c713ec3514033806616ec019814300c61fd4025835d0a3210cc2558f2b104a0ed41c540638286012c1ae8519086612ac24284bb00c615c425f870502ba200c05c881d08960f5c40d83d506ee305c609846082bb14642558433090a15c425f87071dc61c04795882480c7050c025835d0a321214286882500c6200c05c881d076a0f8a031c43309561c043a286ff076a12fa019c04b0066018c0cc87cd14ba299c2198a53090a0eec25f870706ee05744c8838b077905767718f2b1a5229a452c87ff07ae05720ccc1991e56068a1acc0c90bfe102a0d1c4bb034506660258443090a06641dd8359086612fc3838ee3026210ec795836688773cac21d439f897608721b3c1310ae50d66098891484f30cac6498f7308c62c3c7ad812082cf0ae41168166846b01d41d5421d864e19ba0ccc131123d018e01985f9043a077c21984ab022e121402584bb065604f445083bb097e1c1438586eb0d7e1ca411a88670192018c032c07507a60252031c88b06ee2284040885d00fa01942c5885503320e7c183806306b20cf414c88670c1617fc5908e491a4e09e211ac3bb11160cac0818367046a21721b3c0650b162154183833d057a2c8442442359652052c238852110aa186c2b4830b067a0af47b38848843b012c21e4033809600cc10e8a5d06ce294c21984bb046a264427583bd9e5629a208fc2e7023d0eae1978ee7023a118c1de42359e560c4c6948c930cb2043c225846308d215bc05982350a9e) (ReplayFast.packedGroup 6 0x23522c0c02111d115fe01089168af700843f14579804229822b9c021149515c60108a108adf008450d455f8042280a2acc0211309153e01088be8a9b00844c6453b8042250a29ac021127514ce010892c8a4b00844a545218042253228fc02112c5145601088708a13008443045078042256a27dc021108913d6010895289e700844b044f18042221a275c021146d13a6010895689cb008442c44db8042278a25dc02113a112be0108898895b008455544ab80422412254c021123112860108abe8913008454b4487800e2fc2241c06f01b236c223ec873025e20e202fc0c100be113222fcfa1101204bc3f3445794d204bc09d883a88a718cc31a80e088670b4c65843f587ea07440e98c66885b12743fc43d5893212821d9c02111390e861d088d10bd223621d0c5eb0afd0d1e1d0859f068e39a430e8ed48743179c30a83471d72188c73543819fea26721afc021131a30f4501435d80422a0a1accab312ba11f44d542518636094219bc02115810aee010896484b3008448d425185fa0cdc5d884570395093e01089b481ab10b47bf80d4838300845104145804229020a1c0210db104f60108ba28267159c2b28988826300844f941258042208203bc0211545012e0108a6280672944010c145027a0084019804b00ee0d7430f8c9d024a120c44b412580ea052c1948637097619542918c0d05ae327c0fd85350ce501de09881c1024a01da025c8750067093c019804b057604cc25485ba8267012c15d85bb193a297401080331e5a299c4c882591491012e12785bb00663cb415d8081024a008431b89d50702136c52e81330fb6296406d83b28043050c010835f00663cac2ba887480430084025835f1e5621d4307889683bf180c230402186be12ac01083b31e562284219888b03be21941d0845f08a60d64376872f04a10e8679588a110ca1c24332825187aa21f2010c4e50042120c41288090aea00ca010c4e504a212241af80331e5621d4450830b0262301c6608849111612bc1d084871b0212b4010886502c63c9c42a4489904a3cac24444e589ca3cac1278a6889cb17cc44b404b8faa2024025881e876728b4127886684a309441afca69049e228a128c0331e5621d4450830b0866301c42482b70a8a222c1d9845f0e161c2439486650c5a179c0c6835f04a2215205ac1330169136e241854c89970b141a144bf8882225a25ec02701b911861958b7e83330304448884908c202b40cc43638bfe28b2018c3631e0600c408e44af890601f42578145027a10cc25d84bf097a228a25fc4010c1621742c58441089e3b0a25ec48300fa12bc09e8433097604fc323858b10ea0c2c60384bc88c3118442a44bd8802113c1b185571d163ad41aa8545108112be241813d114112b62bd83151e11121e03a80948907120c24380330262051409e80771e622d1c4664077897613e403b882c890f00cc24184a90249120e24183b7006610040988145090e3cc447780331e62296405ac39305a602d47b64487890604f40e0c487204a1d1437f888b038221f2241c13d006612b47988482895b0514534813d028a16fa254c07502e112960128170893f019c0f0423181f608c2247c071004e3bca245c9d5064228b21f4c4df09c23eda1bdc48d07d10d6621c835885f7127c1bd41d785f6075a1c4c8270711035624680d4890b1234778421d8c960872222c48f1625012e184804a87f7094c1fd4283888a29d2123c247137508ce14182328093012433b44838aea228a12cc4ab04b10ae615c88ca8433120c10c81d318d9120e6de8b3d1c5511f615781570a8a366c68f8e6888ef34ac28485f488eb15ac24144718ace2a6a1f4c5ef0abe3dfc1f4446190ca055c424445f895a136a101c2031c110f5614f85ff07a910c66ad8e9d080a3a0a12cc43104b1117638686d088870abc6b744418bfe219a1c0ca6914a6299c1c0899083bf00cc03b8b47028a077a128c5631ecd01de11d825100ee11040a58ae705b901de220823b04a22b9c03b4441849e17e221ec7331de90f8e2b1800304f50efe2db89a2875f1964731404d8b8e013445c43ad87d609ea016c02d16e10e2e2da87f2870b07140378f4686c3093402042218b2231641108590868b14ec7ff432588ca11d218bc1ff03f614a413b42ff9ab2102473d42ef85ce32b2168cae305a2169c2d58eb285a33af42d88eb484a30494128427d839a043a128c1310066094409e827c857324242c5891e84fb3cc441e426f868a0252132c9f501290966243863f077e216a128c03309762d1c27c424b8caa2c32092c125048f26f40198b470c8d08b63058ec883e313a45d64125824a08b412781f0845b04f443240b5834611dc05a8aeb023907c60928145140d059e65481b8824b051409e824704a2092c1958ee1097600cc4458849088a0adc09288a10b160ecc10785451642147c391872711461a9c33284a5045a18b442a85e703e2059c433412586563b84424888b079e3604433851502de049442a82051ba60ebc43e42518496093e7988032849700cc5a38874848f04f43208b47006508e62ff8a3880970e4c025422d831a15ec11681e0838312b41d78440824b36041958ee1079e15e40e08ac504720492121c9af0bfe261a11cc007008104962678aeb02490706186870f05be07041b0420399ee08fc1218d870406))) (q (ReplayFast.packedGroup 6 0x168401680750296009c02086550a460d040d5901680c7052c03a832b005e19542918c23068100b62d0802f0caa168403e840b006600b40178bfb0686392c0318ed300ce3b7405181b31b9a074412740a39a3e077c10740678bbe3fe2031c5b50b623ab48248edc806700bc0ba85a10cb6019c205807d00c606940d68f2d00660ec475683910b4200bc32d8e4b1dba07842d88ed3036618fc73940678b420cc403a80a31e2e3c6403381bf03f605dc24f4067805e168432d824302ea070c1d98385005e0cdc0a5815300cd090e03a8331005e05d464e80c9075604740e182e71ed9028e2d0802f0cb605d46518c9f03860b5c1c9823080cf1254051402d805e05d42d0802d0b12102c65180670cb6070c5a38230838716840e1423184620eca051c24f0096028c0a242318276012a033c331005e092a016c02f0b4200b4195824a805b00bc0ba85a10cb600b403e80670349018e7258063049d019e5a385a100fa00bc32d80671c9500ce019813b09e106962d083d3034a3ab2033c04b042604ec27240638416086c25d402d80c601d40ff83310402052c64e802d00ce01040bd81ab05dd018e0a585a102ea009c020814b165200d464e8f191e2e01d4198802f0002196c118824300c607ec23981ab0c1a18cc09e8e7880c70b5c13b80630a6204f4123ce991d920dbc76c4243835e0c5a118cc9d089d06b632d81ac841f18b429a843b048d077e107820b0a65070e31c858307a6069475441ad835a392a0d2c3b10772183a0bcc36314b905d60ba835d02f205d439a81c306ba007c4ce81bd034a28c40ba831d04263cac5a38a87141e159c1da41c3933a0d7404d85a10702070c43e81df04233cac32b41df86ba007c0ba8213070e168403e83991c95070e53681a5146205d41ae801f00a60a9417a41a586ba007c0ba831d04260e1c2d0832f14120e6402d81a5133a3ef435586d7028e04ec154887d1b5a283a0d2c17506ba05e6325873482eb0d7404d8a4881932ca42318c928147159c180831b04360a8c77740a18b62392a04dc3870b4203242a182c90656077c77085cd00da01c402d817500763d4400f84b70206024c03c809b0422133c24b80a1000205e4051830714fa0cf41c7837c813717dc03e8399141a026a0bcc87d14e62a1c4ce81a51461026e04d8d1681931734036821101920b2419581df1dc205d401d817910aa261c4c089b904860a7c2f58a7f1e0105e600f803b02ea3d44061832b03be3b8416480c90386173402d81791576225c0d28a3e82f3077c1c385a1059201f400f803b02ea3d44061832b1dc203240e1858b0416173471b81791c32182c72483550bfe28c20e1caa114722a9c4458a19134e17fc14f862f04610326164832b0b9a01c47a884b702060c1c19e80c904fe0d9424b800105e2028c0e1838f908e0e3c0f0436586560c1c19e85cd00e2211c78681e0869739242d98eaa85930b242e641df8b9a01c402041598a86254207dcb0d099503260ef85cc80ab0d2c2be401f819203ec0008159092e17340368071096e040c3ed873707b20f3423f837d003e13b4273860900a90566064832b00620e1c0ba8159079a279c4f685a113ee27741d883550a8639f42ab8ee1137a3c6c2f58e8082b303240ba85cd00b600ec1c389f713ce27b44ee84b107620d5442e89df07ce0ddc7a540fb82b218bc064803b06560e1c1b2866d07ca0e8c24689df10ba272c1bb83e701f61f6c39d839713d90f964f580db137a0a9c770893d10ba151428b436587460d94064803b070e02ac42e43a3870e27aa1b2c38713ce032401d838710ba05641c385a1121617a41b287410dee111426c87db1396277415385430a2d0d960ac848d07aa10ac06485cd00b63d44061890b0bd21cec3a086eb0cfa1bdc1f2845b08b20e8c1d88365054e03e21b2c3d5089a0e1c3ed89c082b303240ba838713ed03261c3815913d60e1c32380c91612068c32840c98c8e19bc1c389ed0ca20ad41c3864b034602e44bc89cb137a0d94064845c8cdf191c0ac838713d6119c328466d870e279a0acc15906fe0f841a64159870e168432389df02b2195c795865182762172323c38713a919063f883d1131d188e25787d10a1118160ab81c08c0700ec1d945df89be2d921dfc3bf08e3177c2b484708bbf177c54c4587909a159c44044698b0e22e42b388fe86131a2447e41cd90a6178443f40478ca6303201dcd150076049430280468077345419580470972020477d8b0f1e561f6c0a283370b7e036c0e08ee10075034e311860301b6091a023c04706560c24792864108c62c3a023c0470656034c0904047808e2cfc069c4630e3d011e7b980d31df60c2479284691c42011c0e64641821e3c947ad808e8c7f0ad40254047808e1a8a0b7c4bb02de17ca217c42f0b1a16b42da8eca85f70f3417d402180422232205c021081506b601081ac82cb00840b2402f804200ba31dc021143d0c8e01083228c7300844b6463580422f722f2c0210bc918ce0108b848c630084568462d804225ca312c0211191188e01089f08c3f008455e461b80422a5230ac0211135183e0108a888c0700844e345f9804227ea2fac021146517ce0108a288be3008451d45d3804229522e3c02113d116fe0108aae8b7b008452d45bb80422ada2dcc021106d16de01088fa8b3f008446e45918042) (q (ReplayFast.packedGroup 6 0x1a5419e83bf05aa0b5c7ba87410cca110c0bd81590aa505ee04586950652375408a81a5126102be02285eb0b42045404583291baa01946c083cd02f6060c34a8163015e36c411040af879a17ac25a87371e8a17dc0cc842b06b202bc1bd41838b4205ec04583cd093201142f582fd022a0ca46ea80651b020a64143828103ee005c10b8c8303fa0b5c1a0818303361cdc0d0889116f621220c1c5a1030508860cd81838a5607c42ef8182833716840cd4217865214c46d88f171e323ea4229833b11e107de0fd83d703fd066e7f9860709c6149c2a88183885e163471c85a91c8d05ee032832902f60af4603901105ae056623984831fcd0436054810c822b0114194808b1baa01942fe85031e621dfc28983fb053204540c185eb077e3dd43a0866502b2189a0c1c1150a260fec0458d8102c63cc42818045065237542c189b912d211c4345411581160ca43bf82991e623cd428180451baa01942fe80cb15320a4417e85eb092218f43a086650c5210ac21c841d096a2ae2022cd810652022c6ea8a271b02066c51283290116375403285fd022a3cc43bf851307f6160c0228299051225142a289810306085c3a08d410cca03b43154115822a199a0cdc115011636042818864808f019414382bd0116360419483d10842194c02381630e6e14c480a8220822b36040458387024e236a045c063011603a612c806f824e0eca031c06300de0194194828f177e052c0fb819a811701bc146831b00ca17f46c083291e621dfc1fd816305120aec12781c1091204542488fcd0bd61d0421e86bb01d219aa031c02f065214e403182af0635018e03782bb00de0c6c6c082b700c60c6c6c0808a856f0e84311885480df2f0c15e817b005e01946c08329067a1a5480882d700dd0a3601780651b020ca414c8343067a1a5416a82d7051a05ec2a9806f88e63f9c0378531056e06e40b580d920250ade2e28654851b360415882b70a7506165a581ff08d2162414640739c6a169471b404786520f44023406580ca0af4020802700e5011e02386530bae0b5c2ec850103fa06142aa42cd893600ba147c0751de60a3c14282d7052a0c64606408b8212049c1da808b0afd0abe31b8c14811704243e8808a851f0cb403a8ef3050a066a0ebcfc109ad068632983871b0218dc2fb81090182125414c81e70102068451285eb0e021d1433486e503ae02bc61b8cf90fe6145a0d0c3871b0218dc2fb810901820a640d08127121d06862f48517015634242da8cf88307285c7e6898080e701946c0818300e60e3a08ac63703820aec12784890bd6055c2b58d2f08ee34b2032cd81065a1dfc0d0811506863e6434a830b051e215403283b30ca6228443287d11091019630a88630ca6019444f428f9f320c2c1a18399051e0a4619b865315850a3e1cc828f03423e6416b8de700b60cb416a82910186327c17983430d2a045415782590bd63c0439d87410d061aec1d182cd06cd0e8e12f811a86cf0aec1b3824e855f194c5528967136e247c0ab82af096617ac780873b0e821a0c35d8fc902350e666c081a1022a1a547cc830b05ae327c1478065024e22c43e888c480cb26e44b48157042e0192147cf99061636045138d810d2a26046c08343051e194c51281a1022a159c38187430e52251450c8217077a283a147cd81038106860d0834283f30fd45b441a1865a1dfc6c08f9905aa0c1c147829102f607e40b181a1073217ec1d1831900c6022c1da8157055a3ca466e8217015212ba1dac591024e14221d1c171074313cc016838887330f3404a41a19b020cb47cc82d5051e0c1c0bd816306160e441cc865307420e8c78881a087473e6418583070732194c1df43a1865a0a3c0bd8967065a0a3c0bd8931065a0a3c0bd877f034b21244aa8969034a25621ccc32d1f320b54147817b060e0c2c3bf83990742147c29984fb09ea13cc0d284e8874336041968f9905aa0a3c183817b06160e641c8855702c618e40d043999f320cb416a828f03f20c620d0c2b71c1239940d08d98872f0cb476743918b82160a1c7c32d0775028e51280a90145097615f825c85470a8c15485f88703157c2bc85d301b617ca1b2c45105060d1e32c863b1f19034e06985c6867f02ac2b7431d8c5e0cda14dc5730ae20a6c2fa40b7863a06f405b8146863700bc19b41a5892a014c0d2431782da066a146c28d129d0bd647c809911ed0bbe09d83b285970e8409782ca836706cc418813b11c10b2616480f701d6357a164ce5d01da352214fc4651a4909fe786819484ef37ac6fb84091a6d090e19f8e50831b3f4c0c6420f880610146b141df88fa04ec09388ea8387070c0bc41b3825e06ca0e1c13b097d06ce0938868835b148409d84fa834b15945fc83e682ef143c1cd4153899e0042094c3fd068d02b6439889300cf02b44508129123e020409d8066815b02040848067025e247a051ca25015a223a033c82300ce3cac45040678666195c15a843900ce100419980a302a6290c2ff8ec91cf20b0c45080b90899054e20088a102a6134a051c4010c160cbc07e8f6b0512394c73180a302a7068c22640a391120d5443d40678146100419984af095a00bc31f865f0172068c30f8a2514860b0c2f58066814712844508dad010a28941db8ac280cf17fc73c85dd1ced00ce0a98bff001d00b6019832b005e) (ReplayFast.packedGroup 6 0x6dc1ff850f069e0f3c0644035870e02a40318c9d00ea00b4250860b027a0cc4773814b067a0d0c16b8c9f006a17242e28067089e032622380fa8153061406b814b070e00b425080750662032411a81370bf605fc07f855f0a2a02a408b816306be337208bcf3b037e02542e1849f03f503fe1c380c9046a0bba064c38700960e1c151802d00a20bdc03a84a1046205c4064824f091203fc10a814881af01d41c3802d09420a6406b8191026e01440c2818702e203240ad804b049e03fe03a83870c6a00b4028802f063a052c0618c9d0102045c0e085bb028a122411581490ad63f3439d86bf033a056413a86010d8605b407f82951a4e2cac1c88b1e830f0e1c11840d7858e0e1c11a80d6830b32740a58387005e061c09b80671e0606146eb81b7089e04f43058246830b19643198184830f0b740a54185827a2e520c1c03b1f6505d60928f2b1f6502de2078459081902162b380b68107111c033c0831492019c47a832b09723d640678677010a21f409c84cf102102160c180838e6a23d41ae8083070e0614408408380ce23d41ae83330fb628c415280850c96119c0468f2b058617dc5068bed13ba283c4ce8083150d02160a0881080cf0d7447a806710fa04ec09c8a49102205d454280cb0ca6129c17184d680cf0214518835d093a2a0415388f5030a00ec25b881114922ca40ba864b13ba019c4ce841507a22a1c26883dd089a02d4536418591ea050401d8a48810b02140c1ca49007623d2042ca8106ba060c042835c83072a1c47a8dad141e05041db8811034629ea026c04d0cfe1f7a0bfc17f05660ab42af417f8a420aa429d402180420cfc284417d91ce049c437411d869e3e1c1a640d7805e005c32c863f065a13e403a80d7089e0b8473181ad023a04fc1428847032505ee7498432808b0114512416b80a208c40a38637011a02e4170844b0cb204f4116415b85ee0c042a6415983760b3c0de813104ea0cc418b4149892218d4777856b049d051e7d5812480a30cdc07b80511f5504a60f3820d030e0a82076c14d0851027625c818f03ea10a2038c4b900e22b6a028c4a1013a0cdc0768051094103de017812480a300bc09280f7028e0c2c606857502720f1c2a785b90b22167c2db8625037a082402882f91e461574288822b053a158c2f380a70d4103de07b81390251051e017850d17f60522094c60304b616e207bc02f18b615ea076c31b015f04b4092409d8c9e0cda041c3210396051a032c065010600e434a81bf060e211c0ee408380ca1a5400b82530589019604e8065015e005c04a82e5070e19c439b80df07f23b6a032c0af0e6e005c1c380df0c160ca404e82d7067a0a646ea80f715ce06dc77d808311ea01940ac80ed01f73a7475c836d1d1903de06f82c5045e03ea057c497013a0bac04584c505da071c0e283cd06fa11fc1ec801706523754329858301960e9c16b833d070e03dc16280b9015e024c21188f5024e22b40c2892081ef125c04e82eb0116131417681c7038a0f341be847f07b6003a04ec08b0ca60ca404e83cd012604a204ec0f70e6e0274045865306520e1c00b80df01f608bc76d82d5067a0b140d5810503f904a610081059e2e0d3a07dc671012903de19480f715ce0d8207bc32901ee0d841c2800f8072003a07bc737002e0e1c06f808b0c1602746e58653065237540f38081020a3b6c1ed82d505d208dc19e8299058a06440ad834501ee23d4094871b036e019400c815902d6039407d8c651a36342c2d984fe82d701646d4836d1b8d05666ad8d6306da3552032c737097e049c46d80a900c904a60f880ee81ef2eec2ad84c304f502ee00c834b0b4e1694713409d8652093404e8040813f03dc10c409d892e0ca400b809f0ce2027457383530116194c04980010e6e0bc4305833b017607f40d783f9025103de07b81f8817731ac78b8cbd02d606e204fc3531a2a022c3298017065207ec1008b5d012a05fc57384c50b2a02ec04f9038822b21540548127116903ee6798cf106da33d2045c3290682005c07d817d01160b541c38115070a12641e68023001e3ea423688a6822b005c19480fb01160d0416b82d506860e1c1a68cd901be3b6c338815a8117005c1948f35161a030466c83871cb637540458e4309ae16841e68dc3069e3c5c28282d1015e23d40938437122902be2d0860b097e215400c85e10b0d022e1948f35161a0fe4060406591be08ac4cc8920808f138c63a40178116005c5388182808b17ac2f68ab0802f022c0328329050e011418384211e3e2d2c6d88f17002e08ca022c299011602bc08a8045065237541c380650bfa011c42a89b90bd609542158e430ca6235a023c08b057a02bc0658299022a011403285fd008e17ac0bd84990306194c0ac84d7085609544244183811602bc08a8387153905ee02280470bd602bc08a817b15320434450417b808a011c2f582bd0532022c05780cb022a01942fe865309ae10ac12a843d090212440ac8842808f01146c0808b057a02bc0b18065051204541948dd512d2055c5618653008e34c406080e519d505660458653008e075a057c11501160ca46ea8387015e248409388a2815f0454022808b070e01942fe82fd0bd602bc0ac82bd02f6110c3988ee31e021ffc441417b9092049c4584159815e01142f585a101160ca46ea80650bfa)))) (q (q (ReplayFast.packedGroup 6 0x1ac1c4403b87a2023c0108033008201c401d408f87a213e402ac3cf1a520152035c02107660ab403580fb024e12a40c2822080d7008427c4033806617242e1806b060e10cc1a0406b87a200cc2e18231005e34a4563836480770f4411880930626324c0878463023d00ce1e8803b006608c201dc03307a200bc694809300721144141854903420d1a019c3d1006601ac15f83070076069c0878efb08a204c416d82830016108c406406b87a200cc15e806b026203a40498677027a182c22782e11c623b0c0f68cd080d70f4401a80e880670d0c2e78cb2804300840928183028e00860198021034608c2019c033057a04fc0204033805a1284017802103460ecc3ed8d81065e3c3c18d808f006617f417081c100d62c9a019c17100da04fc019408f8382093c244806b021900860478021094200b4060408f8042128401680a8804302ac04780b30c6e1f6c01040ab8166023c1d98d810fb60c0c09d80aa811f0cbc00e803b028e0eac03680bf1b3a0604066808e817f00ec3ed80b30c6e17dc32c863b05c2112c76340b59e1a2b141a640b3816602040c18146816704940cc8336804318ec22582e1004102362128e1480f304bc404403f830e05d2004c393016a3db4169841b0011007600e8079085a02cc01f808d099e03740a9407980f2007401fccab007e004203cc01d19aa0074169812301fa01e416980fd034603340c74079812601e46c9401d817e034c079815d061e00d40b2812902c600720aec0bf01a603cc1c98035005e0cdc12782bb0262122415983dc8253093c30282ba81e7034c0a08124817f00ec32580bf028d034e01d804a817f00ec69484ef1926029c231848102ba05fc11e80f3063602fc29d8525090a141a05fc15d006a00bc2778d2900760c6c05f817f033a0b041c080d3041a04a45d885f90bde17c2116c499208507360a58127039908ae6d9865707360b4c782422386520cf46d98f048443020c2f586628437127438f8085810a297200dc3cd010a3cac7988a69168e006c2d0849d19263efc215821a810b04bc042401b80362ae452e83d10ca6135c77d844c8037006c55c421b931628040ac828a810b006c55c8915003e02146d68a1c810b006c55c849d192626bc10d82a9010a3cac55d401b893a324c08489af025e245401a81990a3627b455d820700362aa424682b517d1006e00d8897025e088405a8914844302e4694864d122a26bc5488abb143a00d415583dd13d9006e00d83e107a2225c694841f0172135c23d812f1226240c45e88d30bd60bd42b581cf1d6211dc754401b8036225a0bec17d025e04ec41a42179e56160a10ac12f1201074e0e9886a806f00dc55c420f896e3d14197813f0242113406682fa841313841a4837c839b073442a85690b0d04ce5348133131e159c23a8a98840b089408e83688407243c093812f10d907f61418451075d02ae2de80ab0ba5078e03a8e10828717ac12840c182860492010c5f70042030468641db839605647144157870a3db4252812a81cf08140ab801c81ab10c417f84070806353a035c1c10bd60cda01bc5ff1485007600e8d83006e35fc0e48d85038a03d406a801d1b0600dc6bf81c501ea07246c28d8f00d6078c6be406b803a360c01b8d7f039236142828f1d0c3a363201bc267003a360c29685371b0a18646c6401d803a361403580371a4210646c68fd30c26362a01bc03701ce0fe40728cda81cf07f4228406b806e07f42274037803a361407a81c71afe3f4c7e281db1b15007600e80370cea3fac66d844900d6009402081b701e235f201bc1fd003b113c22886751fa60fcc66d8d8b006e03d41018d7d01ce348430b801d1b19080e8078d6d084e35fc0db9001008214a40128d8903fe32bc65d81ef09b500de33a8cdb19be00dc5ba838d0822039469041fd899a363a06ac5d11b1d02ae05580d483f709c40fd8e4f081239820fdc405048507de09387d483eb04e433041e99ad6039468e40d581aa2a2a0bdc2df02f5077624b89e083af38ec71881c91c39019e1b9806683a70ec403341cf8752019a0e5c43500cd07261b78066838f0db403341c586d6019a0dfc35700cd06f61b88066830b151c033416d830a05b20ddc03b04b100ce1978032837319042a641af8626121a0d2c30504b90686187827c833b2c24245419b882a00ba00dc01b005d026e04d802c803f007c0164199882e00ba09bc1370621064e11d8202831f12743a4416582ca18b41068532831b072438d81f880eb197432c85a100e9061e57c84050806350a0c2c20f1aba102475c417783a213f40f482230d621abc810859b09b905d669d8af9080e38720b6cd531d0e101c748414b88d20c22039c42f0b1a01cc2c685a90b5e38fa06ec02715d6291c06e4149805e052c18a814882b7133c04a41598a86019a056c0ad0276299a0a5c02f031a1f6203fc2b9018e1362005c00b000e01fa0a4cdc302ee0d3a09bc2cd093605d208bc1b50aad03fe1aa806681f7120424a84930aee186a06bc5930a9614f2064cb53019231a40e88c888193073c0e98da2815300ec7d9812480eb18dc028406384f6370a01ac387005e052c64e80a900c604f4305803500ea112c16e8283057e0b6431d8ec480eb00d41c3802d0152018c64e80750942182c09e83311dce118c236814b05ce019c78182dd089e) (q (ReplayFast.packedGroup 6 0x3ce5338093027603cc08688a0822f00bc059818500da14bc0658093031607fc08b86870312020c406418b830a14bc04981ff005e02cc03680cb0d0e027408b819f031307844e98975056a07e20c2c02f01c5060e1ce89e4826702cc0178133004206cc0ef856508ad040e01780cb000211fc080c1030202077a0bfc0cb016600bc05f807503be19140108132815320cc01088ba81170264054808b122a05740938896811702640548189121202640c180c7031202a40bf808b0686064c19382bd06820b544ac81851aca3dbc0c5829683270264054818302fe3d8430582391aaa0264054818302fe356c0e380990152060c0bf808b0686064c6b14189815603fc04c80a9030605fc7b08d5701ca0fe468341838132066404c818901523d840c38183039e06520ccc189015223ba0cac12710ea02ac23d8a4e8327409c0028264831f05f407f886a831302a4097813b107a04bc05580a908f60854484833301523d840e78182830f294c097890883073a140c0c0ff010b02140be417f81be0d0c15e82dc815302fc05580a9018a11320b2c35b02c9045602080f9013a370c0398f53069e0d3408e83f709c6137c0e681df0c0e006401b8261057a28941e4819301e20fd408a40dd81ba133c25e40cd865e033427b417b888204ec1b14175808a028c68441718042085a0a5cc87038e326a099c14b025e04ca0b7cdfb19a607bc765416b9b6e09ac1368d60820f01bc0838f0682d305a40b58e9b039239fa0b5c1bd038e3a2a0b4ceb51d1e07147504017845a005a0b2c205002d058e10780168037006c00b4161878a005a042c085002d057610d80168013002400b415b9b5a005a0aac22b002d054e0ee801681bb037400b415184fe005a08ec11d002d019603280168117022c00b414f9f52005a0a3c153002d051614f801682873d1400b413f87aa005a09ec39f002d04c628580168253140c00b4125883e005a091c31f002d047e0ca80168133026400b40238046005a08dc155002d04467a88016821f129c00b410d99aa005a07ecfbf002d032e06580168023004400b40fb94e2005a07ccd93002d03de39b801681e7048c00b40e99f46005a073c4b5002d036e261801681a7130400b40cf8892005a062c497002d03063268016817f12dc00b40b98ca6005a059c3cd002d02be1e580168157135c00b40a989aa005a04ec4cd002d023e264801680ef131c00b4075898a005a038c49d002d01be24c801680db15b40a4858e80630eb4786402d802e05440a784cd0ba900863258016803b345400bc0a901ee0cdc0188021002e01b41d9821d1a5200740a280db0b7d00760e08031003a03a401680a901ee005c12582df00420c3408782570491008603780a901ee005c01885410262005c250824f0416005c2508021015203dc0ac86551c79008601081b7002e02a407b8655068600c2028c0c7087234f2016c017015203dc80340218aae005e00e802d0766005c0a2801d04b200c42d08051018a01c400e82591e621d043428021034e01dc10f813080e3005c05481250b420144017867d028a007412c80c5054e00c40388d291ee616fc053843f01f101c601880a9024a3cc400e825906460514062825f00421cec341811b00b6025200bc0311b02005c037c3b300db0074016c12704b1005e0548031024a005c098802d0a26058c0e082bb01ce093a025c561012900b6016804b1b0202a4092806d0b32007400b825901520494017801d024e0ecc04a8169035e1842036c02d015203dc534801d0b02157c09383b3062634a408785d3014e10fc1bd402d803a00b2018c01d009600b609782588043023c127401d804202a40928031003a118433b80cf00da003a010c02101520494016806f02d60b0a037c63f015203dc0fe803107b202a4092802d094201bc06780ae80df02a40928021006200d409881450c7e078c03a8071013a3534055827303d639e42098e7280630084305813d006201d422782e11d9100c601080a9024a00741958ee100de182c09e802d094200bc227803105c23a3474e8e61038e06dc75c401d8152049400e848f008102be017815a803b00740d6801d076604ec01082c70c6202a4092802d094200bc01a816f015e01d40c480aa815f00840548125006a05bc31882c70dde02ae03a8de881533ecc09681bb1f5501be15882a70bf101ae72c81c71c9d01562828f1c80a7049c3f3403b825a00ce0198d15005e07da019c0af005f0f44017833700d60f44037804b00660f44098806f07a200ec31f83dc807700ec1e883cf025e16da01dc03300de01541e883cf02620bbc010803b0bea081c05c85710536050a01dc02107ba076402983b301721792019c3d1079e12241e88033049e0f4401d85a100a215ac7e687430dce01dc1e885a10076014424883a7070501be02a8efb01520f442d0806f04d2014401983a70766124412780b300ed01be05483d1005e00cc1d385a101560ecc05f802100de124c254854f016612aa05fc49300a213ac2ac80b386ee3682037c3d100dd02ae77d805481530f441e78488811f3f34244406b87a200cc127403b807601561e7834c807700ec00b803507a213e201dc4a3007619e4088403b80760e5c239804080770b5c4054033806605841e7834e806700ec18383d100aa00cc01783cf02f63c3c16280210382) (ReplayFast.packedGroup 6 0x9e4098802300990176027803300120314087808b121204b440d404f801200cc0278125030d013e445813b14a501360268833025a1f3a026c1390fc100ee0ae85188043002401980aa801302e401d8a53028204bc09d82b5103624244458021001200d44d38a8d07ba279a021c47b003500ee0608aa6806700cc00280119eee32dc0084033808600cc194803b025202e40028e5b181a018416b8cb70401010e021801d006701344778141006501360968033800a01340198078809b00143f34043800a01740268139025a010c415404d800a117c01d87e68087001403d804d015e010c2e183ec8087013405780431202013c41e4043800a31740218c5703d631540d4904903c101360578005009a161462b406b889a006a034c00501150186057804d0235015e03880b9029d014e19780cd0241014602987d4808300ac021403f819e3d8201ec4e109be01942cb402b800a09ba014c00500c1009609d8854803300147f5807306a2168478b40178056059200ac00701063a3433a8d0501ca03c46aa8e51036e0b72003c03f0106001c00d8e8d008600f465b81c70322009c0148cd11d3a35846fb9049003200540d881d71b7e16c40e88118802b020c0758e60800f00fc7e98007002a015c74b80170c42394200bcf0d069a1ad42118da91bda065c70e80191d0616bc1bf809100a2332465b802500822b1400b8c8c80af00547868019069a0dfc35a8007007e071c07a80571cae01a47138ccb0b6232dc0128081008232645628017864a005c3f9800f089a079c076800a80af03c40758d0b1ab63fa40ad805680d3108c6f881971c4e021c2d8817680a3021c0bb4015807e001c1fc8051019e0f847e980e501e201a40e38e971aaa394416e8f770362064406e8da9012e091400a81350d2219ec058810b191901a67e98e571d5e356c16e81b11eee064407a80dd048a005409a80970d2219ec058810b1931014668281c71a15001e0028077013a3ddc0288005007a001c3a480bd03d1014604e83f903d100fe6208c3f01063ae401f8051000a370c786803100c3036c0454051807e020c75c8f0d1eee0fe46b180e51a2100fe028803f01063ae40308d1107f2089405a83250852407a030c05101ca358a028c0831d7200fc7518fd31daa006416e80271eee38ec2d9806100a23442030c3f902260892028ce3b0102064400c80a701e239ac4238dc703a204d434786b3045204ec07c81e110a900fe0418eb9013a3b6200dc01b069e014403a815d000a0d3406280e9028a054c39f8f61007e018403481c7008e0352034c04702d9018600d8dc300a201d40ae8021021200141a6814502a6029c04180c501d23d4c7b08e7b011a3a246cf806103a2031c4d181cf01510146041800500360d3406280e900ea3d84028818f10d606cc0e78e7a80a3001400d834d018a02ac0748dc3069e01d47b0803f0172019478b816900e6228409382b88037020c002803f00ea3d8404a8025008201440d5806b02a204fc07880eb00c2006c03280691ab2071c6ae401b80ea3d8409f803f000a0254012804100a206ac03580f101d601840c88081031e3db4795801b0e7e03f40df80ff1ab235742d083c280c3340439f8d5080a3001404a8151015604fc03a8f61007e014403080b900ca01f4034816909b201fc0b680d5038e3542030c051000a02540128041024600fc03a8f61014202ac09f8061031e05f473d8e151d0e3a342da81df0b8205a4056826902f501860108f6d168e0e4c39f816701120b0a028c075027e05440028095004a0104305805100ca0af4034901080a301d43058269000a3d8401f80ab02463d340b48095004a0544050813f014a1684056818f1eda055c39f80b3003603fc03081eb00a22422059cdef038e37ca056c041032201d47b0803f000a02046f58e151d0e07ac28e81730fe61a646cf86b3108e089c19a806a814b00fc00280ab027e01d47b086571e56077c0c7817d03b616b473d40a182963242035c06b1ca900fe01f8db3000a029201fccdf014200fa030c8c7025e273a01fccdf027e01d4030873f1fd61a1c164803f02ba1364032817c807f403c02a8cdf027e01d4030873f0d0e0a4c7a780050396035401f8277015a16b40f5816b04462722056d00f052601d47a78005039607ec06a803f04ee0cd42d6816b145501860308cdf0143001405585cb023d018666f80a108de01bc00283951fd6337c050846d0ab61a1c00280ab0d5a190c2ab85df00c207c2052c5c5015502860a18cde813f05245c4871a80eb039c03a8143069901d600280f6805f08dc06f860b014a16741ef4005800a02cc0178cdf20920d3c03a8f17013d01d60598cdf2092001404e807501060b4204fc0a1013e3b742d58e4481433b4404fc09f0b46028204fced30b4e38f2049c4570bd2080a002c00500eb02cc0178104800b061408b80cb005e099c00280f3005e045c0c2826701663d4c065808103be008407c81711e5604341a68225025604cc16981f3012601d40dc812f118101d60648219013e0724211816f1d96060c6694005805e02cc065834d000a0fc407c81df000e009c0a34005815a02cc1a680c5000a0d3c104850f1b8600bc065810108d601d40bf8ed11d2a072476040ad81660d34002834f041200bc06780d300ee032c08183ef01f202b20c2c0b306b5))) (q (ReplayFast.packedGroup 5 0x24005801b0002003401581e700520f8c01180b90336168400f8107089a0d4400a80210afa1ad47e98b4705960014040800f0026389402c80198fe6325a009c081038e322c6d3838b1c35003e0408e391b8a3b3465080130671002e0148001003e041c00d8009089a0d4400a83e30d6a3f4c011800d00160844007401580521f6c0a680d0801f000401483e30012006400680010052007c00d8fd307c6002435a835103be002e01084e109be006c2268029020e01bc0028049027a3cc42ca8073001610a40af8d8100be003c4b3400b80361134002802705ba115406c8f43034a028c02281751a1e071c6814009805200041f181070036007c0068005019e0104007809500121754039802500ca005400540258036000c00ac1630c1600dc0034009800a00a4000810700360104007809500b601bc01c835308fe0de41ba83f90692033c1f18fd3003e00342158589007600d40328003004a0024016802f07be365c2fe80c3002a021201dc005012a3db401480230016058c03e860b0172070c00340298036039c014806a803f006c01f81e506a100360068feb003e172c034401f9fd6003400f80050172022a00fc00d000a006c66f8feb019e19d428280410a96114c1f58029020e00941fb853f0856003c03386e30dda03bc21583df0bfa182c2f1804d018602dc042401589620e9405b400d9fd6006c07190350cea033c01483eb07ee00340328001009e337c083855700aa00141328687036a026c0b18b251966289401b8015003e07e4078803b19d1007e4d280ff1359003666f801b01c600a41f58001009e0fdc067852f1b66015433a8005020e01440a4851102c204dc04f815504ca1a1c0b183c103f221544db800d0176007c109817880a3195c019404f87c601b2019c0050066039c04c80230699010e0fa805080071134027802900a600041f5804300ba000c03181df02b2015c74f405d8086015c0ef8053031e39f42d88e1280af074c0ef404380861132027c04f0899014e2268005009f117c021c3f9170100ce034806a804b01ac00d8041005200e41f583f707f20d4c01985050a96337c0db81b508a603ec131864900c6002407f8025031a0f0402680528077098c0c6823f048207541e4403380d6006c020803906a60fac01480330002018a019c06b0066176c05c803b0086002407f8a5d0276225a01dc06b018a006c014804100720d4c1f58001009e11fa012c03b004a262a029c03300d6022c05c8181001100be305802f01ae0382027c0330097370c66f804b0ba9013605f805280573c341f48350804332fc0c8802a8013013c019802100ba113402b80e70012) (q (ReplayFast.packedGroup 3 0xa000c0010085001608880011eed000e0008005025e00440014005800a0004096801111dd00160008808800700040a087e680030104000800300360024112800d023a0d3c0238017000d00060008009001a00146e1834f1e2e01ca001c00100360024112800d00520014019811d069a005c01c834f006e0134001803d027a166408a40018012006c014800500660d34047804107d6000401c8353009611fa004c01b001200a4000800508f200c41924009803600047e980290046001400f800d020e0f8c004844d0d6a0d440108015001616840cd80b90056079c0128093000a020400780131c4a006407a4025800a) (ReplayFast.packedGroup 0 0xc00e8001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23030 : (runProg 6 (evenMask 217) (s23030,get4 s23030 0) p23030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h16 h60 h63 h64 h68 h70 h76 h80 h88 h98 h100 h103 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s23030 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4825 u63 63) u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1198 u88 88),Z5602,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2189,Z6580,Z2189,Z2189⟩,⟨Z3019,Z7625,Z3019,Z3019⟩⟩,⟨⟨Z353,Z5163,Z353,Z353⟩,⟨Z1390,(R (R (R Z5778 u63 63) u100 100) u127 127),Z1390,Z1390⟩,⟨Z2329,(R (R Z6979 u70 70) u88 88),Z2329,Z2329⟩,⟨Z3456,Z7773,Z3456,Z3456⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5284 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1509 29),Z6114,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2549 113),Z7258,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3735⟩,⟨⟨Z970,(R (R Z5442 u63 63) u127 127),Z970,Z970⟩,⟨Z1940,Z6372,Z1940,Z1940⟩,⟨Z2783,(R Z7504 u88 88),Z2783,Z2783⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4897 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1223,(R (R Z5646 u63 63) u127 127),Z1223,Z1223⟩,⟨Z2237,Z6620,Z2237,Z2237⟩,⟨(R u60 Z3067 60),(R Z7662 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5189 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1418,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1418,Z1418⟩,⟨(R u109 Z2361 109),(R Z7024 u70 70),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3530,Z7804,Z3530,Z3530⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5312 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1564 29),Z6150,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2588 49),(R Z7308 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3825⟩,⟨⟨Z1002,Z5477,Z1002,Z1002⟩,⟨Z1999,Z6420,Z1999,Z1999⟩,⟨Z2840,Z7533,Z2840,Z2840⟩,Z4462⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u66 66) 68) u76 76) u100 100),(R Z5078 u100 100),(R (R (R u68 (R Z191 u66 66) 68) u76 76) u100 100),(R (R (R u68 (R Z191 u66 66) 68) u76 76) u100 100)⟩,⟨Z1322,(R (R Z5701 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u60 Z2259 60),Z6668,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3183,(R Z7679 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z5218,(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,⟨(R Z1460 u76 76),(R (R Z5868 u63 63) u127 127),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2466,Z7100,Z2466,Z2466⟩,⟨Z3574,(R Z7826 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z5341,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6208,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u60 Z2642 60),(R Z7338 u88 88),(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3876⟩,⟨⟨(R u93 Z1076 93),(R Z5522 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2048,(R Z6464 u88 88),Z2048,Z2048⟩,⟨Z2868,(R Z7551 u64 64),Z2868,Z2868⟩,(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨Z310,Z5122,Z310,Z310⟩,⟨Z1356,Z5745,Z1356,Z1356⟩,⟨(R u45 Z2312 45),(R Z6912 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3319,Z7716,Z3319,Z3319⟩⟩,⟨⟨(R Z562 u76 76),Z5259,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1491 93),(R Z6072 u70 70),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2507 113),Z7207,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3651⟩,⟨⟨Z927,Z5408,Z927,Z927⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z6266,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨(R u113 Z2719 113),Z7381,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4182⟩,⟨⟨(R (R Z1144 u70 70) u88 88),(R Z5560 u103 103),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2136,Z6500,Z2136,Z2136⟩,⟨(R u113 Z2933 113),Z7582,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4776 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4858 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1204,(R (R Z5609 u100 100) u103 103),Z1204,Z1204⟩,⟨Z2209,Z6588,Z2209,Z2209⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7638 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z362 16),(R Z5168 u103 103),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1396,(R Z5791 u103 103),Z1396,Z1396⟩,⟨(R u45 Z2333 45),(R Z7004 u70 70),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3465,Z7777,Z3465,Z3465⟩⟩,⟨⟨Z671,(R (R (R Z5291 u63 63) u103 103) u127 127),Z671,Z671⟩,⟨(R u93 Z1529 93),(R Z6122 u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2553 113),Z7269,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3760⟩,⟨⟨Z984,Z5455,Z984,Z984⟩,⟨Z1948,Z6382,Z1948,Z1948⟩,⟨Z2787,(R Z7508 u88 88),Z2787,Z2787⟩,Z4362⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5058,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1227,Z5658,Z1227,Z1227⟩,⟨Z2241,Z6632,Z2241,Z2241⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7667 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u12 Z471 12),(R Z5200 u103 103),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1425 12),(R (R Z5842 u63 63) u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2365 109),Z7039,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3538,(R Z7811 u64 64),Z3538,Z3538⟩⟩,⟨⟨(R u16 Z780 16),(R Z5319 u103 103),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1581 93),Z6164,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2602 113),Z7313,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3829⟩,⟨⟨(R u68 Z1018 68),Z5492,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z2031,Z6428,Z2031,Z2031⟩,⟨Z2846,Z7537,Z2846,Z2846⟩,Z4534⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5087 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1330,(R (R (R Z5716 u63 63) u100 100) u127 127),Z1330,Z1330⟩,⟨Z2269,Z6692,Z2269,Z2269⟩,⟨Z3208,(R Z7683 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u12 Z522 12),Z5230,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z6036 u70 70),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2473,Z7143,Z2473,Z2473⟩,⟨Z3594,(R Z7832 u64 64),Z3594,Z3594⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5357,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 Z1755 98),Z6224,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2651,Z7349,Z2651,Z2651⟩,Z3881⟩,⟨⟨Z1095,Z5528,Z1095,Z1095⟩,⟨Z2056,(R Z6472 u88 88),Z2056,Z2056⟩,⟨Z2874,(R Z7556 u64 64),Z2874,Z2874⟩,Z4751⟩⟩,⟨⟨⟨Z323,Z5139,Z323,Z323⟩,⟨Z1360,(R (R Z5752 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u109 Z2316 109),(R Z6950 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3337,Z7720,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z569 12),Z5263,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1495 93),(R Z6080 u70 70),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2512 113),Z7213,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3677⟩,⟨⟨(R Z933 u66 66),(R (R Z5417 u63 63) u127 127),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6274,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2750,Z7393,Z2750,Z2750⟩,Z4246⟩,⟨⟨Z1154,Z5567,Z1154,Z1154⟩,⟨(R Z2162 u34 34),Z6516,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u60 Z2958 60),(R Z7587 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩,Z4785⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R Z4867 u63 63) u100 100) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1209,Z5620,Z1209,Z1209⟩,⟨Z2219,(R Z6600 u64 64),Z2219,Z2219⟩,⟨(R Z3051 u127 127),(R (R Z7642 u64 64) u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z5177 u63 63) u127 127),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1409,(R (R Z5806 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u45 Z2337 45),(R Z7009 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3493,Z7785,Z3493,Z3493⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z5298,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u93 Z1533 93),Z6136,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2557 113),Z7281,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3793⟩,⟨⟨Z989,(R (R Z5463 u63 63) u127 127),Z989,Z989⟩,⟨(R u98 Z1962 98),Z6396,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2817,Z7513,Z2817,Z2817⟩,(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5064,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2247,Z6644,Z2247,Z2247⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7671 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z484,(R (R Z5207 u63 63) u127 127),Z484,Z484⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5848,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2393 45),Z7084,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3546,(R Z7816 u64 64),Z3546,Z3546⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R (R Z5326 u63 63) u127 127),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u93 Z1593 93),Z6178,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2612 113),(R Z7319 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3859⟩,⟨⟨(R u68 Z1029 68),Z5499,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z2036,Z6440,Z2036,Z2036⟩,⟨Z2853,Z7541,Z2853,Z2853⟩,(R (R (R Z4586 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨Z263,Z5097,Z263,Z263⟩,⟨Z1343,(R Z5727 u103 103),Z1343,Z1343⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z6708 u64 64),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3306,Z7703,Z3306,Z3306⟩⟩,⟨⟨Z554,Z5240,Z554,Z554⟩,⟨(R u29 Z1483 29),(R Z6050 u70 70),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2483 u80 80),Z7156,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3614,(R Z7836 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5381 u63 63) u100 100) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100),Z6242,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100)⟩,⟨(R Z2676 u124 124),Z7363,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3998⟩,⟨⟨Z1108,Z5537,Z1108,Z1108⟩,⟨Z2076,(R Z6479 u88 88),Z2076,Z2076⟩,⟨Z2883,(R Z7567 u88 88),Z2883,Z2883⟩,Z4763⟩⟩,⟨⟨⟨Z331,Z5143,Z331,Z331⟩,⟨Z1375,(R (R Z5763 u100 100) u103 103),Z1375,Z1375⟩,⟨(R u109 Z2320 109),(R Z6956 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3375,Z7727,Z3375,Z3375⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R (R Z5269 u100 100) u103 103),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u93 Z1499 93),(R Z6088 u70 70),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2519 113),(R Z7229 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3689⟩,⟨⟨Z957,Z5425,Z957,Z957⟩,⟨Z1835,Z6350,Z1835,Z1835⟩,⟨Z2772,Z7492,Z2772,Z2772⟩,Z4262⟩,⟨⟨Z1170,Z5579,Z1170,Z1170⟩,⟨(R u98 Z2171 98),Z6528,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2991,Z7610,Z2991,Z2991⟩,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4879 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1215,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1215,Z1215⟩,⟨Z2225,Z6604,Z2225,Z2225⟩,⟨(R u60 Z3060 60),(R Z7656 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u1 Z408 1),Z5183,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,(R (R Z5813 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u109 Z2357 109),(R Z7014 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3501,(R Z7796 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u16 Z729 16),Z5305,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1553,Z6144,Z1553,Z1553⟩,⟨(R u49 Z2577 49),Z7288,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3800⟩,⟨⟨Z994,(R Z5468 u100 100),Z994,Z994⟩,⟨Z1984,Z6408,Z1984,Z1984⟩,⟨(R Z2836 u103 103),Z7517,(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R Z4438 u103 103)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5069,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1304,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1304,Z1304⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6656,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R Z3179 u64 64),(R Z7675 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z504,Z5213,Z504,Z504⟩,⟨Z1440,(R (R Z5859 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u109 Z2421 109),Z7089,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3564,Z7821,Z3564,Z3564⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z5334,(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨Z1639,(R Z6188 u88 88),Z1639,Z1639⟩,⟨(R u113 Z2616 113),(R Z7332 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3868⟩,⟨⟨(R Z1037 u88 88),(R (R Z5508 u63 63) u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2042,(R Z6452 u88 88),Z2042,Z2042⟩,⟨(R Z2864 u64 64),(R Z7545 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R (R Z4618 u63 63) u127 127)⟩⟩,⟨⟨⟨Z273,Z5110,Z273,Z273⟩,⟨Z1348,(R (R Z5737 u63 63) u127 127),Z1348,Z1348⟩,⟨(R u45 Z2302 45),(R Z6892 u70 70),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7712,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z558,Z5245,Z558,Z558⟩,⟨(R u93 Z1487 93),(R Z6060 u70 70),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2487 u80 80),Z7174,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3620,(R Z7842 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z905,(R (R (R Z5396 u63 63) u103 103) u127 127),Z905,Z905⟩,⟨Z1782,Z6251,Z1782,Z1782⟩,⟨(R (R Z2680 u100 100) u124 124),Z7370,(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩,Z4138⟩,⟨⟨Z1119,(R Z5545 u100 100),Z1119,Z1119⟩,⟨(R u109 Z2110 109),(R Z6486 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2891 u88 88),(R Z7574 u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩,Z4770⟩⟩,⟨⟨⟨(R Z348 u103 103),(R Z5150 u100 100),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1384,(R Z5772 u100 100),Z1384,Z1384⟩,⟨(R u109 Z2324 109),(R (R Z6971 u70 70) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3390,(R Z7732 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u12 (R Z589 u4 4) 12),Z5279,(R u12 (R Z589 u4 4) 12),(R u12 (R Z589 u4 4) 12)⟩,⟨(R u29 Z1505 29),(R (R Z6098 u64 64) u70 70),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2524 49),(R Z7235 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3713⟩,⟨⟨Z962,(R (R Z5430 u63 63) u127 127),Z962,Z962⟩,⟨(R u109 Z1905 109),Z6360,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2776,Z7498,Z2776,Z2776⟩,Z4318⟩,⟨⟨Z1193,Z5587,Z1193,Z1193⟩,⟨(R u98 Z2177 98),Z6572,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R Z2996 u124 124),(R Z7617 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩,(R Z4816 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4837 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1199 u88 88),Z5603,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2197,Z6582,Z2197,Z2197⟩,⟨Z3041,(R Z7629 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z5164 u63 63) u127 127),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1393,(R (R (R Z5782 u63 63) u100 100) u127 127),Z1393,Z1393⟩,⟨(R u45 Z2330 45),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3460,Z7774,Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5286 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1510 29),Z6116,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2550 113),Z7262,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3756⟩,⟨⟨Z979,Z5443,Z979,Z979⟩,⟨(R Z1945 u34 34),Z6376,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2784,(R Z7505 u88 88),Z2784,Z2784⟩,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4900 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1224,Z5648,Z1224,Z1224⟩,⟨Z2238,Z6624,Z2238,Z2238⟩,⟨(R u60 Z3068 60),(R Z7663 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5192 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1419 12),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2362 109),(R (R Z7026 u64 64) u70 70),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3531,Z7806,Z3531,Z3531⟩⟩,⟨⟨(R Z774 u80 80),Z5313,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1565 29),Z6152,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2589 49),Z7309,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3826⟩,⟨⟨Z1004,(R (R Z5480 u63 63) u127 127),Z1004,Z1004⟩,⟨Z2001,Z6422,Z2001,Z2001⟩,⟨Z2841,Z7534,Z2841,Z2841⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u76 76) u100 100),Z5079,(R (R (R u68 (R Z193 u66 66) 68) u76 76) u100 100),(R (R (R u68 (R Z193 u66 66) 68) u76 76) u100 100)⟩,⟨Z1323,(R (R Z5704 u63 63) u127 127),Z1323,Z1323⟩,⟨(R u12 Z2260 12),(R Z6672 u64 64),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3195,(R Z7680 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z512,Z5220,Z512,Z512⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5871 u63 63) u127 127),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2467,(R Z7106 u64 64),Z2467,Z2467⟩,⟨Z3589,Z7828,Z3589,Z3589⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z5347,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6210,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u60 Z2645 60),(R Z7341 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3877⟩,⟨⟨(R u93 Z1077 93),(R Z5524 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2053,(R Z6466 u88 88),Z2053,Z2053⟩,⟨Z2869,Z7552,Z2869,Z2869⟩,Z4714⟩⟩,⟨⟨⟨Z316,Z5125,Z316,Z316⟩,⟨Z1357,(R (R Z5746 u63 63) u127 127),Z1357,Z1357⟩,⟨(R u109 Z2313 109),(R Z6914 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3320,(R Z7717 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R Z563 u76 76),(R Z5260 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1492 93),(R Z6074 u70 70),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2508 113),Z7209,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3652⟩,⟨⟨(R Z930 u66 66),Z5410,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z6268,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨Z2734,Z7386,Z2734,Z2734⟩,(R (R Z4186 u63 63) u127 127)⟩,⟨⟨(R (R Z1145 u70 70) u88 88),(R Z5561 u103 103),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R Z2157 u34 34),Z6504,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u113 Z2934 113),Z7583,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4860 u100 100) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1205,(R Z5610 u100 100),Z1205,Z1205⟩,⟨Z2212,Z6592,Z2212,Z2212⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7639 u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z363,(R (R (R Z5171 u63 63) u103 103) u127 127),Z363,Z363⟩,⟨Z1406,(R Z5792 u103 103),Z1406,Z1406⟩,⟨(R u45 Z2334 45),(R Z7006 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3488,Z7778,Z3488,Z3488⟩⟩,⟨⟨(R u16 Z682 16),Z5294,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1530 93),(R Z6124 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z7270,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3761⟩,⟨⟨Z985,Z5458,Z985,Z985⟩,⟨(R Z1950 u34 34),Z6384,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2797,(R Z7509 u88 88),Z2797,Z2797⟩,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5059,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u29 Z1255 29),Z5659,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2242,Z6634,Z2242,Z2242⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7668 u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u12 Z472 12),Z5203,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u60 Z1426 60),Z5843,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2383 45),Z7054,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3540,Z7813,Z3540,Z3540⟩⟩,⟨⟨(R u16 Z781 16),Z5321,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1582 93),(R Z6165 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2603 113),Z7314,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3830⟩,⟨⟨(R u68 Z1023 68),(R (R Z5493 u63 63) u127 127),(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z2032,Z6430,Z2032,Z2032⟩,⟨Z2847,(R Z7538 u64 64),Z2847,Z2847⟩,Z4546⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z5092 u100 100),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1333,Z5720,Z1333,Z1333⟩,⟨(R (R Z2291 u76 76) u124 124),Z6696,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3209,(R (R Z7684 u64 64) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z531,(R (R Z5234 u63 63) u127 127),Z531,Z531⟩,⟨(R u29 Z1471 29),(R Z6040 u70 70),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2475,Z7150,Z2475,Z2475⟩,⟨Z3595,Z7833,Z3595,Z3595⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5358,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u100 100),Z6228,(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R u98 (R Z1759 u97 97) 98) u100 100)⟩,⟨Z2661,Z7351,Z2661,Z2661⟩,Z3978⟩,⟨⟨Z1102,(R (R Z5531 u63 63) u127 127),Z1102,Z1102⟩,⟨Z2070,(R Z6474 u88 88),Z2070,Z2070⟩,⟨Z2877,Z7559,Z2877,Z2877⟩,Z4753⟩⟩,⟨⟨⟨Z325,(R Z5140 u103 103),Z325,Z325⟩,⟨Z1368,(R (R Z5753 u100 100) u103 103),Z1368,Z1368⟩,⟨(R u109 Z2317 109),(R Z6951 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3339,Z7721,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z5264,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u93 Z1496 93),(R Z6082 u70 70),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2514 113),(R Z7214 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3680⟩,⟨⟨(R Z934 u66 66),Z5420,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1823,Z6280,Z1823,Z1823⟩,⟨Z2754,(R Z7397 u64 64),Z2754,Z2754⟩,(R (R Z4250 u63 63) u127 127)⟩,⟨⟨Z1155,(R (R Z5571 u63 63) u127 127),Z1155,Z1155⟩,⟨(R u98 Z2164 98),Z6520,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u60 Z2959 60),Z7598,(R u60 Z2959 60),(R u60 Z2959 60)⟩,Z4787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4868 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1210,Z5621,Z1210,Z1210⟩,⟨Z2222,Z6601,Z2222,Z2222⟩,⟨(R u60 Z3054 60),(R Z7652 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u68 Z386 68),Z5179,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1410,Z5807,Z1410,Z1410⟩,⟨(R u45 Z2338 45),(R Z7011 u70 70),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3495,Z7789,Z3495,Z3495⟩⟩,⟨⟨(R Z720 u80 80),Z5301,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1534 93),Z6138,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7284,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3794⟩,⟨⟨Z990,(R Z5464 u100 100),Z990,Z990⟩,⟨(R u98 Z1967 98),(R Z6400 u64 64),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2820,Z7514,Z2820,Z2820⟩,Z4426⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5065 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1292 93),Z5675,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u12 Z2249 12),Z6648,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7672 u64 64) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z491,Z5208,Z491,Z491⟩,⟨(R u12 Z1430 12),(R (R Z5849 u63 63) u127 127),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2397 45),Z7086,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3547,Z7818,Z3547,Z3547⟩⟩,⟨⟨(R u16 Z785 16),Z5328,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1606,Z6180,Z1606,Z1606⟩,⟨(R u113 Z2613 113),(R Z7320 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3860⟩,⟨⟨Z1030,Z5501,Z1030,Z1030⟩,⟨Z2038,Z6444,Z2038,Z2038⟩,⟨Z2856,Z7542,Z2856,Z2856⟩,Z4602⟩⟩,⟨⟨⟨Z267,Z5098,Z267,Z267⟩,⟨Z1344,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1344,Z1344⟩,⟨(R u45 Z2298 45),(R Z6712 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3310,(R Z7704 u64 64),Z3310,Z3310⟩⟩,⟨⟨Z555,Z5241,Z555,Z555⟩,⟨(R u93 Z1484 93),(R Z6052 u70 70),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2484 u80 80),Z7158,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3615,(R Z7839 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5385,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,Z6244,Z1765,Z1765⟩,⟨(R Z2677 u100 100),Z7364,(R Z2677 u100 100),(R Z2677 u100 100)⟩,Z4042⟩,⟨⟨Z1111,Z5538,Z1111,Z1111⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z6480 u88 88),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R Z2888 u88 88),(R Z7570 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩,Z4764⟩⟩,⟨⟨⟨Z332,Z5144,Z332,Z332⟩,⟨Z1380,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z1380,Z1380⟩,⟨(R u109 Z2321 109),(R Z6962 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3378,(R Z7729 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R Z5273 u100 100),(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨Z1500,(R Z6090 u70 70),Z1500,Z1500⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z7230 u88 88),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3691⟩,⟨⟨Z958,Z5426,Z958,Z958⟩,⟨(R (R Z1842 u4 4) u34 34),Z6352,(R (R Z1842 u4 4) u34 34),(R (R Z1842 u4 4) u34 34)⟩,⟨Z2773,Z7493,Z2773,Z2773⟩,Z4306⟩,⟨⟨Z1172,(R (R Z5580 u63 63) u127 127),Z1172,Z1172⟩,⟨(R u98 Z2173 98),(R Z6530 u64 64),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R Z2993 u124 124),Z7612,(R Z2993 u124 124),(R Z2993 u124 124)⟩,Z4809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R (R Z4882 u63 63) u103 103) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1216,Z5633,Z1216,Z1216⟩,⟨Z2233,Z6608,Z2233,Z2233⟩,⟨(R u60 Z3061 60),(R Z7657 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u65 Z434 65),Z5185,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,(R (R Z5816 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u109 Z2358 109),(R Z7016 u70 70),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3505,Z7799,Z3505,Z3505⟩⟩,⟨⟨Z750,(R (R Z5306 u63 63) u127 127),Z750,Z750⟩,⟨(R u29 Z1554 29),Z6146,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2578 49),Z7290,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3811⟩,⟨⟨Z996,(R Z5469 u100 100),Z996,Z996⟩,⟨Z1987,Z6414,Z1987,Z1987⟩,⟨(R (R Z2837 u103 103) u127 127),Z7519,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,Z4442⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u76 76),Z5071,(R (R u68 (R Z188 u66 66) 68) u76 76),(R (R u68 (R Z188 u66 66) 68) u76 76)⟩,⟨Z1307,Z5688,Z1307,Z1307⟩,⟨(R u60 Z2254 60),Z6660,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3180 u64 64),(R Z7676 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),(R Z5214 u103 103),(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,⟨Z1441,(R (R Z5862 u63 63) u127 127),Z1441,Z1441⟩,⟨Z2435,Z7091,Z2435,Z2435⟩,⟨Z3566,(R Z7822 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z5335,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨Z1645,Z6192,Z1645,Z1645⟩,⟨(R u113 Z2617 113),(R Z7334 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3873⟩,⟨⟨Z1042,Z5516,Z1042,Z1042⟩,⟨Z2044,(R Z6458 u88 88),Z2044,Z2044⟩,⟨(R Z2865 u64 64),Z7546,(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z4666⟩⟩,⟨⟨⟨Z300,Z5111,Z300,Z300⟩,⟨Z1349,Z5738,Z1349,Z1349⟩,⟨(R u45 Z2306 45),(R Z6896 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3314 u127 127),Z7713,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5246 u63 63) u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1488 93),(R Z6066 u70 70),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2490 49),(R Z7203 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3642,Z7844,Z3642,Z3642⟩⟩,⟨⟨Z906,Z5398,Z906,Z906⟩,⟨Z1788,Z6252,Z1788,Z1788⟩,⟨(R u49 Z2682 49),Z7375,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4150 u100 100)⟩,⟨⟨Z1128,(R Z5547 u100 100),Z1128,Z1128⟩,⟨(R u109 Z2116 109),(R Z6488 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2892 u88 88),(R Z7576 u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩,Z4773⟩⟩,⟨⟨⟨(R Z350 u103 103),(R Z5153 u100 100),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1385,(R (R (R Z5773 u63 63) u100 100) u127 127),Z1385,Z1385⟩,⟨(R u109 Z2325 109),(R (R Z6973 u70 70) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3417,Z7769,Z3417,Z3417⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5280,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),(R (R Z6100 u64 64) u70 70),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2526 49),(R (R Z7237 u64 64) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3716⟩,⟨⟨Z967,Z5434,Z967,Z967⟩,⟨(R u109 Z1906 109),Z6366,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2780,(R Z7500 u64 64),Z2780,Z2780⟩,Z4322⟩,⟨⟨(R Z1195 u88 88),Z5593,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2178,Z6574,Z2178,Z2178⟩,⟨(R Z2998 u124 124),Z7618,(R Z2998 u124 124),(R Z2998 u124 124)⟩,(R Z4818 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1202,Z5606,Z1202,Z1202⟩,⟨Z2198,Z6584,Z2198,Z2198⟩,⟨Z3045,(R Z7631 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z356,(R Z5166 u103 103),Z356,Z356⟩,⟨Z1394,(R (R (R Z5785 u63 63) u100 100) u127 127),Z1394,Z1394⟩,⟨(R u45 Z2331 45),(R Z6987 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3463,(R Z7775 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5287 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),Z6118,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z7263,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3758⟩,⟨⟨Z980,Z5449,Z980,Z980⟩,⟨(R Z1946 u34 34),Z6378,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2785,(R Z7506 u88 88),Z2785,Z2785⟩,Z4350⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4903 u63 63) u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1225,(R (R Z5649 u63 63) u127 127),Z1225,Z1225⟩,⟨Z2239,(R Z6628 u64 64),Z2239,Z2239⟩,⟨(R u60 Z3072 60),(R Z7664 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z455,Z5196,Z455,Z455⟩,⟨(R u60 Z1420 60),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2363 109),(R Z7029 u70 70),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3533,Z7808,Z3533,Z3533⟩⟩,⟨⟨Z776,Z5316,Z776,Z776⟩,⟨(R u29 Z1567 29),Z6154,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2590 49),Z7311,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3827⟩,⟨⟨Z1007,(R Z5484 u103 103),Z1007,Z1007⟩,⟨Z2003,Z6424,Z2003,Z2003⟩,⟨Z2843,Z7535,Z2843,Z2843⟩,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5083,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,(R (R Z5707 u63 63) u127 127),Z1327,Z1327⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6676,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3205,(R (R Z7681 u64 64) u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z5221 u63 63) u127 127),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z6030 u70 70),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2469,(R Z7111 u88 88),Z2469,Z2469⟩,⟨Z3591,Z7830,Z3591,Z3591⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R (R Z5351 u63 63) u127 127),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6212,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u60 Z2646 60),Z7344,(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3878⟩,⟨⟨(R u93 Z1082 93),Z5526,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2054,(R Z6468 u88 88),Z2054,Z2054⟩,⟨Z2871,Z7554,Z2871,Z2871⟩,(R (R Z4718 u63 63) u127 127)⟩⟩,⟨⟨⟨Z320,(R (R Z5126 u63 63) u127 127),Z320,Z320⟩,⟨Z1358,Z5748,Z1358,Z1358⟩,⟨(R u109 Z2314 109),(R Z6915 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3333,Z7718,Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z5261,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1493 93),(R Z6076 u70 70),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2510 113),Z7210,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3674⟩,⟨⟨Z931,(R (R Z5411 u63 63) u127 127),Z931,Z931⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),Z6270,(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨Z2748,(R Z7387 u64 64),Z2748,Z2748⟩,Z4194⟩,⟨⟨(R (R Z1147 u70 70) u88 88),(R Z5562 u103 103),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2159,Z6508,Z2159,Z2159⟩,⟨Z2942,Z7585,Z2942,Z2942⟩,Z4780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4861 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1206,(R Z5615 u100 100),Z1206,Z1206⟩,⟨Z2213,Z6594,Z2213,Z2213⟩,⟨(R Z3049 u124 124),(R Z7640 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z367 16),Z5173,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1407,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1407,Z1407⟩,⟨(R u45 Z2335 45),(R Z7007 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3489,Z7780,Z3489,Z3489⟩⟩,⟨⟨Z696,Z5296,Z696,Z696⟩,⟨(R u93 Z1531 93),Z6128,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2555 113),Z7275,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3762⟩,⟨⟨Z986,Z5459,Z986,Z986⟩,⟨(R u98 Z1951 98),Z6388,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2803,(R Z7510 u88 88),Z2803,Z2803⟩,(R Z4382 u100 100)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5060,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1281 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u60 Z2245 60),Z6636,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7669 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u12 Z475 12),Z5204,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1427 12),Z5845,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2384 45),Z7082,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3543,(R Z7814 u64 64),Z3543,Z3543⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z5322,(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u93 Z1590 93),(R Z6166 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2604 113),Z7315,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3854⟩,⟨⟨Z1024,Z5495,Z1024,Z1024⟩,⟨Z2033,Z6434,Z2033,Z2033⟩,⟨Z2850,Z7539,Z2850,Z2850⟩,(R (R Z4550 u63 63) u127 127)⟩⟩,⟨⟨⟨Z261,Z5093,Z261,Z261⟩,⟨Z1335,Z5723,Z1335,Z1335⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z6700 u64 64),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3304,(R (R Z7686 u64 64) u88 88),Z3304,Z3304⟩⟩,⟨⟨Z550,Z5236,Z550,Z550⟩,⟨(R u29 Z1473 29),(R Z6046 u70 70),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2478,Z7152,Z2478,Z2478⟩,⟨Z3596,Z7834,Z3596,Z3596⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5368,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100),(R Z6232 u64 64),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100)⟩,⟨Z2667,(R Z7352 u64 64),Z2667,Z2667⟩,Z3986⟩,⟨⟨Z1106,(R Z5532 u100 100),Z1106,Z1106⟩,⟨Z2071,(R Z6476 u88 88),Z2071,Z2071⟩,⟨Z2878,(R Z7563 u64 64),Z2878,Z2878⟩,Z4757⟩⟩,⟨⟨⟨Z328,Z5141,Z328,Z328⟩,⟨Z1369,(R (R (R Z5760 u63 63) u100 100) u127 127),Z1369,Z1369⟩,⟨(R u109 Z2318 109),(R Z6952 u70 70),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3372,Z7724,Z3372,Z3372⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z5266,(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u93 Z1497 93),(R Z6084 u70 70),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),Z7223,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3684⟩,⟨⟨Z936,(R Z5421 u100 100),Z936,Z936⟩,⟨Z1824,Z6284,Z1824,Z1824⟩,⟨Z2757,(R Z7489 u88 88),Z2757,Z2757⟩,Z4254⟩,⟨⟨Z1158,(R (R Z5576 u63 63) u127 127),Z1158,Z1158⟩,⟨Z2165,Z6521,Z2165,Z2165⟩,⟨(R u60 Z2962 60),Z7603,(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R (R Z4798 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4872,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1212,Z5623,Z1212,Z1212⟩,⟨Z2223,Z6602,Z2223,Z2223⟩,⟨(R u60 Z3055 60),(R Z7653 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z5181,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1411,Z5809,Z1411,Z1411⟩,⟨(R u45 Z2339 45),(R Z7012 u70 70),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3498,(R Z7790 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R (R Z5302 u63 63) u127 127),(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u93 Z1535 93),Z6140,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2575,Z7285,Z2575,Z2575⟩,Z3795⟩,⟨⟨Z991,(R (R Z5465 u100 100) u103 103),Z991,Z991⟩,⟨(R Z1974 u70 70),(R Z6402 u88 88),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7515,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,(R Z4430 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5067,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1293 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u60 Z2250 60),(R Z6652 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7673 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z492,Z5209,Z492,Z492⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z5852 u63 63) u127 127),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2409 109),Z7087,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3550,Z7819,Z3550,Z3550⟩⟩,⟨⟨(R u16 Z786 16),(R Z5330 u100 100),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u16 Z1623 16),Z6184,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2614 113),Z7321,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3861⟩,⟨⟨(R u68 Z1031 68),(R (R Z5502 u63 63) u127 127),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z2039,(R Z6448 u64 64),Z2039,Z2039⟩,⟨Z2859,Z7543,Z2859,Z2859⟩,Z4606⟩⟩,⟨⟨⟨Z268,(R (R Z5101 u63 63) u127 127),Z268,Z268⟩,⟨Z1345,Z5733,Z1345,Z1345⟩,⟨(R u45 Z2299 45),(R Z6888 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7705,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z556,Z5242,Z556,Z556⟩,⟨(R u93 Z1485 93),(R (R Z6054 u70 70) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2485 u80 80),Z7165,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3616,Z7840,Z3616,Z3616⟩⟩,⟨⟨Z883,(R (R Z5389 u63 63) u127 127),Z883,Z883⟩,⟨Z1770,(R Z6246 u88 88),Z1770,Z1770⟩,⟨(R (R Z2678 u100 100) u124 124),Z7368,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,(R (R Z4046 u63 63) u127 127)⟩,⟨⟨Z1114,(R (R Z5541 u63 63) u127 127),Z1114,Z1114⟩,⟨(R Z2080 u103 103),(R Z6482 u88 88),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2889 u88 88),(R Z7571 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩,(R (R Z4767 u63 63) u127 127)⟩⟩,⟨⟨⟨Z334,(R (R Z5147 u63 63) u127 127),Z334,Z334⟩,⟨Z1381,(R Z5769 u100 100),Z1381,Z1381⟩,⟨(R u109 Z2322 109),(R Z6966 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3385,Z7730,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z581 12),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1502 29),(R Z6092 u70 70),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,(R Z7232 u88 88),Z2522,Z2522⟩,Z3708⟩,⟨⟨Z959,Z5427,Z959,Z959⟩,⟨Z1871,(R Z6354 u88 88),Z1871,Z1871⟩,⟨Z2774,Z7495,Z2774,Z2774⟩,(R (R Z4310 u63 63) u127 127)⟩,⟨⟨Z1186,(R (R Z5583 u63 63) u127 127),Z1186,Z1186⟩,⟨Z2175,(R Z6532 u64 64),Z2175,Z2175⟩,⟨(R Z2994 u124 124),Z7614,(R Z2994 u124 124),(R Z2994 u124 124)⟩,(R (R Z4812 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4888 u63 63) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1218,(R (R Z5642 u63 63) u127 127),Z1218,Z1218⟩,⟨Z2235,Z6612,Z2235,Z2235⟩,⟨(R u60 Z3062 60),(R Z7658 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5186 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1416 12),(R Z5819 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2359 109),(R Z7017 u70 70),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3506,Z7801,Z3506,Z3506⟩⟩,⟨⟨(R Z771 u80 80),Z5308,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1555 29),Z6148,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2579 49),(R Z7292 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3821⟩,⟨⟨Z998,(R (R (R Z5472 u63 63) u100 100) u127 127),Z998,Z998⟩,⟨Z1996,Z6416,Z1996,Z1996⟩,⟨(R (R Z2838 u103 103) u127 127),Z7531,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,Z4450⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u66 66) 68) u76 76) u100 100),(R (R Z5072 u63 63) u127 127),(R (R (R u68 (R Z189 u66 66) 68) u76 76) u100 100),(R (R (R u68 (R Z189 u66 66) 68) u76 76) u100 100)⟩,⟨Z1316,Z5693,Z1316,Z1316⟩,⟨(R u12 Z2255 12),Z6662,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3181 u64 64),(R (R Z7677 u64 64) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z5216,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨Z1444,Z5864,Z1444,Z1444⟩,⟨(R u16 Z2453 16),Z7092,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3569,Z7823,Z3569,Z3569⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R (R Z5339 u63 63) u127 127),(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6200,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2626,(R Z7336 u88 88),Z2626,Z2626⟩,Z3874⟩,⟨⟨(R u29 Z1044 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2045,(R Z6460 u88 88),Z2045,Z2045⟩,⟨(R Z2866 u64 64),Z7547,(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨Z308,(R (R Z5114 u63 63) u127 127),Z308,Z308⟩,⟨Z1354,(R (R Z5742 u63 63) u127 127),Z1354,Z1354⟩,⟨(R u45 Z2307 45),(R Z6897 u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7714,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z560 u76 76),Z5253,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1489 93),(R Z6068 u70 70),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2495 49),Z7204,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3645,(R Z7845 u64 64),Z3645,Z3645⟩⟩,⟨⟨Z907,(R (R Z5402 u63 63) u127 127),Z907,Z907⟩,⟨Z1789,Z6262,Z1789,Z1789⟩,⟨(R u113 Z2708 113),Z7377,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4154⟩,⟨⟨(R (R Z1142 u70 70) u88 88),(R (R (R Z5550 u63 63) u100 100) u127 127),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4774 u100 100)⟩⟩,⟨⟨⟨(R Z351 u103 103),(R (R (R Z5156 u63 63) u100 100) u127 127),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1388,(R Z5774 u100 100),Z1388,Z1388⟩,⟨(R u109 Z2326 109),(R (R Z6974 u70 70) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3434,Z7770,Z3434,Z3434⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5281,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),Z6106,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2529 49),Z7243,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3721⟩,⟨⟨Z968,Z5439,Z968,Z968⟩,⟨(R (R Z1920 u97 97) u103 103),Z6368,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2781,(R Z7501 u88 88),Z2781,Z2781⟩,Z4326⟩,⟨⟨(R Z1196 u88 88),Z5594,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u98 Z2182 98),Z6576,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2999,Z7619,Z2999,Z2999⟩,Z4820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4855,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1203,(R (R Z5607 u63 63) u127 127),Z1203,Z1203⟩,⟨Z2199,Z6586,Z2199,Z2199⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7637 u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z361 16),(R Z5167 u103 103),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1395,(R (R (R Z5788 u63 63) u100 100) u127 127),Z1395,Z1395⟩,⟨(R u45 Z2332 45),(R Z7002 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3464,Z7776,Z3464,Z3464⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5290 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),Z6120,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2552 113),(R Z7264 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3759⟩,⟨⟨Z983,(R (R Z5453 u63 63) u127 127),Z983,Z983⟩,⟨(R Z1947 u34 34),Z6380,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2786,(R Z7507 u88 88),Z2786,Z2786⟩,Z4354⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5057,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1226,(R (R Z5652 u63 63) u127 127),Z1226,Z1226⟩,⟨Z2240,Z6630,Z2240,Z2240⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7665 u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z459,(R Z5198 u100 100),Z459,Z459⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2364 109),(R (R Z7035 u64 64) u70 70),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3536,Z7810,Z3536,Z3536⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R Z5317 u100 100),(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R u93 Z1580 93),Z6156,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2591 49),Z7312,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3828⟩,⟨⟨Z1017,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1017,Z1017⟩,⟨Z2030,Z6426,Z2030,Z2030⟩,⟨Z2844,Z7536,Z2844,Z2844⟩,Z4518⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5084,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1329,(R (R Z5709 u100 100) u103 103),Z1329,Z1329⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6688 u64 64),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3207,(R Z7682 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u12 Z519 12),(R Z5227 u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z6034 u70 70),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2472,(R (R Z7117 u64 64) u88 88),Z2472,Z2472⟩,⟨Z3593,(R Z7831 u64 64),Z3593,Z3593⟩⟩,⟨⟨(R u16 Z797 16),Z5352,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6214,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u60 Z2648 60),Z7346,(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3879⟩,⟨⟨(R u93 Z1083 93),Z5527,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2055,(R Z6470 u88 88),Z2055,Z2055⟩,⟨Z2872,Z7555,Z2872,Z2872⟩,(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨Z321,(R (R Z5137 u63 63) u127 127),Z321,Z321⟩,⟨Z1359,(R (R Z5749 u63 63) u127 127),Z1359,Z1359⟩,⟨(R u109 Z2315 109),(R Z6948 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3335,Z7719,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z568 12),Z5262,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1494 93),(R Z6078 u70 70),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2511 113),Z7212,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3675⟩,⟨⟨(R Z932 u66 66),(R (R Z5414 u63 63) u127 127),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6272,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2749,Z7390,Z2749,Z2749⟩,Z4202⟩,⟨⟨Z1148,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1148,Z1148⟩,⟨(R Z2160 u34 34),Z6512,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2946,Z7586,Z2946,Z2946⟩,(R (R Z4783 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4862 u100 100),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1208,(R (R (R Z5616 u63 63) u100 100) u127 127),Z1208,Z1208⟩,⟨Z2214,Z6596,Z2214,Z2214⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7641 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z369,Z5174,Z369,Z369⟩,⟨Z1408,(R (R Z5801 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u45 Z2336 45),(R (R Z7008 u64 64) u70 70),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3491,Z7783,Z3491,Z3491⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R (R Z5297 u63 63) u127 127),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R u93 Z1532 93),Z6134,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7280,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3763⟩,⟨⟨Z988,Z5460,Z988,Z988⟩,⟨(R u98 Z1956 98),Z6392,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2810,(R (R Z7511 u64 64) u88 88),Z2810,Z2810⟩,(R Z4390 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5062,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),(R (R Z5664 u100 100) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u12 Z2246 12),Z6640,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7670 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z478,Z5206,Z478,Z478⟩,⟨(R u60 Z1428 60),(R (R Z5846 u63 63) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2386 45),(R Z7083 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3545,Z7815,Z3545,Z3545⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z5323,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u93 Z1591 93),(R Z6168 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2605 113),Z7317,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3858⟩,⟨⟨(R u68 Z1025 68),(R (R Z5498 u63 63) u127 127),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z2035,Z6436,Z2035,Z2035⟩,⟨Z2852,Z7540,Z2852,Z2852⟩,(R Z4570 u100 100)⟩⟩,⟨⟨⟨Z262,Z5096,Z262,Z262⟩,⟨Z1336,(R (R Z5724 u63 63) u127 127),Z1336,Z1336⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6704,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3305,Z7698,Z3305,Z3305⟩⟩,⟨⟨Z551,(R Z5239 u103 103),Z551,Z551⟩,⟨(R u29 Z1477 29),(R Z6048 u70 70),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2482,Z7154,Z2482,Z2482⟩,⟨Z3613,Z7835,Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5374 u100 100) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100),Z6238,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100)⟩,⟨(R (R Z2675 u100 100) u124 124),Z7362,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,Z3990⟩,⟨⟨Z1107,(R Z5534 u103 103),Z1107,Z1107⟩,⟨Z2072,(R Z6478 u88 88),Z2072,Z2072⟩,⟨Z2880,(R Z7565 u64 64),Z2880,Z2880⟩,(R Z4760 u103 103)⟩⟩,⟨⟨⟨Z329,Z5142,Z329,Z329⟩,⟨Z1370,(R (R Z5762 u100 100) u103 103),Z1370,Z1370⟩,⟨(R u109 Z2319 109),(R Z6954 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3373,Z7725,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z5267 u63 63) u127 127),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1498 93),(R Z6086 u70 70),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2517 113),(R Z7227 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3688⟩,⟨⟨Z941,(R Z5423 u103 103),Z941,Z941⟩,⟨Z1826,(R Z6292 u64 64),Z1826,Z1826⟩,⟨Z2763,Z7490,Z2763,Z2763⟩,Z4258⟩,⟨⟨Z1167,Z5577,Z1167,Z1167⟩,⟨Z2166,Z6524,Z2166,Z2166⟩,⟨Z2965,Z7605,Z2965,Z2965⟩,Z4799⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4875 u63 63) u127 127),Z88,Z88⟩,⟨Z1214,(R (R Z5624 u63 63) u127 127),Z1214,Z1214⟩,⟨Z2224,Z6603,Z2224,Z2224⟩,⟨(R u60 Z3056 60),(R Z7655 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z406,(R (R Z5182 u63 63) u127 127),Z406,Z406⟩,⟨Z1412,(R (R Z5810 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u109 Z2356 109),(R Z7013 u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3500,Z7794,Z3500,Z3500⟩⟩,⟨⟨Z724,Z5303,Z724,Z724⟩,⟨(R u93 Z1536 93),Z6142,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2576 49),Z7287,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3799⟩,⟨⟨Z993,(R Z5467 u100 100),Z993,Z993⟩,⟨Z1983,(R Z6404 u88 88),Z1983,Z1983⟩,⟨(R Z2835 u127 127),Z7516,(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z4434⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5068,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1299 93),(R Z5682 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u12 Z2251 12),Z6654,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3158,(R Z7674 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z495,Z5211,Z495,Z495⟩,⟨(R u60 (R u12 Z1433 12) 60),(R (R Z5856 u63 63) u127 127),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2412 109),Z7088,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3563,Z7820,Z3563,Z3563⟩⟩,⟨⟨(R u16 Z787 16),(R Z5332 u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1628 u64 64),(R Z6186 u88 88),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2615 113),Z7325,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3866⟩,⟨⟨(R u68 Z1035 68),(R (R Z5505 u63 63) u127 127),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z2041,(R Z6451 u88 88),Z2041,Z2041⟩,⟨(R Z2861 u64 64),Z7544,(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z4614⟩⟩,⟨⟨⟨Z270,(R Z5105 u100 100),Z270,Z270⟩,⟨Z1347,Z5736,Z1347,Z1347⟩,⟨(R u45 Z2301 45),(R (R Z6889 u70 70) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7710,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z557,Z5243,Z557,Z557⟩,⟨(R u93 Z1486 93),(R (R Z6056 u70 70) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2486 u80 80),(R Z7169 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3617,(R Z7841 u64 64),Z3617,Z3617⟩⟩,⟨⟨Z894,(R Z5392 u103 103),Z894,Z894⟩,⟨Z1774,(R Z6248 u88 88),Z1774,Z1774⟩,⟨(R (R Z2679 u100 100) u124 124),(R Z7369 u64 64),(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩,Z4130⟩,⟨⟨Z1117,(R (R Z5543 u100 100) u103 103),Z1117,Z1117⟩,⟨(R u45 Z2084 45),(R Z6484 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2890 u88 88),(R Z7572 u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩,Z4769⟩⟩,⟨⟨⟨Z343,(R (R Z5149 u100 100) u103 103),Z343,Z343⟩,⟨Z1383,(R Z5770 u100 100),Z1383,Z1383⟩,⟨(R u109 Z2323 109),(R (R Z6970 u64 64) u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3388,(R Z7731 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z5278,(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u29 Z1504 29),(R Z6096 u70 70),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2523 49),(R Z7233 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3710⟩,⟨⟨Z960,Z5429,Z960,Z960⟩,⟨(R u45 Z1873 45),(R Z6356 u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2775,Z7497,Z2775,Z2775⟩,Z4314⟩,⟨⟨Z1191,(R (R Z5586 u63 63) u127 127),Z1191,Z1191⟩,⟨(R u98 Z2176 98),Z6570,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z2995 u124 124),Z7616,(R Z2995 u124 124),(R Z2995 u124 124)⟩,Z4815⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4893 u63 63) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1219,Z5645,Z1219,Z1219⟩,⟨Z2236,Z6616,Z2236,Z2236⟩,⟨(R u60 Z3066 60),(R Z7661 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u65 Z441 65),Z5188,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1417 60),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2360 109),(R (R Z7021 u64 64) u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3528,Z7803,Z3528,Z3528⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5309 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1556 29),Z6149,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2587 49),Z7307,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3823⟩,⟨⟨Z1000,Z5476,Z1000,Z1000⟩,⟨Z1998,Z6418,Z1998,Z1998⟩,⟨(R (R Z2839 u103 103) u127 127),Z7532,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z4454⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u100 100),Z5073,(R (R u68 (R Z190 u66 66) 68) u100 100),(R (R u68 (R Z190 u66 66) 68) u100 100)⟩,⟨Z1321,(R (R Z5697 u63 63) u127 127),Z1321,Z1321⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6666,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R Z3182 u64 64),(R Z7678 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z5217,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,⟨Z1450,(R (R Z5865 u63 63) u127 127),Z1450,Z1450⟩,⟨(R Z2456 u64 64),Z7093,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3572,Z7825,Z3572,Z3572⟩⟩,⟨⟨(R u16 Z792 16),Z5340,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R Z1654 u88 88),Z6202,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2628,(R Z7337 u88 88),Z2628,Z2628⟩,Z3875⟩,⟨⟨(R u93 Z1070 93),Z5521,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2047,(R Z6462 u88 88),Z2047,Z2047⟩,⟨Z2867,Z7550,Z2867,Z2867⟩,Z4702⟩⟩,⟨⟨⟨Z309,(R Z5117 u100 100),Z309,Z309⟩,⟨Z1355,Z5743,Z1355,Z1355⟩,⟨(R u45 Z2308 45),(R (R Z6900 u64 64) u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3316 u124 124),Z7715,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z5257 u63 63) u127 127),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1490 93),(R Z6070 u70 70),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),Z7206,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3649,Z7846,Z3649,Z3649⟩⟩,⟨⟨Z920,(R (R Z5407 u63 63) u127 127),Z920,Z920⟩,⟨Z1791,Z6264,Z1791,Z1791⟩,⟨(R u113 Z2713 113),Z7379,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4170⟩,⟨⟨(R Z1143 u88 88),(R (R Z5558 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2128 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2928 113),Z7581,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4775⟩⟩,⟨⟨⟨(R Z352 u103 103),Z5161,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1389,(R Z5775 u100 100),Z1389,Z1389⟩,⟨(R u109 Z2328 109),(R (R Z6975 u70 70) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3455,Z7772,Z3455,Z3455⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5283,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1508 29),Z6108,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2531 49),Z7245,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3733⟩,⟨⟨Z969,Z5441,Z969,Z969⟩,⟨Z1924,Z6370,Z1924,Z1924⟩,⟨Z2782,(R Z7503 u88 88),Z2782,Z2782⟩,(R Z4330 u100 100)⟩,⟨⟨(R Z1197 u88 88),Z5601,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2185,Z6578,Z2185,Z2185⟩,⟨(R u60 Z3009 60),(R Z7622 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩,Z4822⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23030 ok23030)
