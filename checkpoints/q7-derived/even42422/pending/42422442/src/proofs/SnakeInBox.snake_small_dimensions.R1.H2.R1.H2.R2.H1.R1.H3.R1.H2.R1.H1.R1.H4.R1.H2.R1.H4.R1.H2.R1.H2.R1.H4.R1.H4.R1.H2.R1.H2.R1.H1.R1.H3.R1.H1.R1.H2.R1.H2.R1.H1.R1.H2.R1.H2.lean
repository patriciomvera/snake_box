import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s39065 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3375389) (lf 130852890460196) (lf 548871)) (node (lf 810742502000967812) (lf 548918) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8523341855) (lf 7822230222052832739358) (lf 8523341855) (lf 8523341855)) (node (lf 193520556769360) (lf 8559928836122088685576) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 109961364447366) (lf 3162443) (lf 114362363281476) (lf 109961364447366)) (node (lf 59926403915789) (lf 1144046259834699888) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166964745) (lf 963864884029079596) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257831) (lf 7969885227341442498568) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161436819) (lf 3449251) (lf 14161436819) (lf 14161436819)) (node (lf 4362477613) (lf 105563317338136) (lf 4362477613) (lf 4362477613)) (node (lf 7584096337) (lf 8265096203806836424750) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 127552879132686) (lf 1974385) (lf 1974385))) (node (node (lf 31337759301653) (lf 86865042759710) (lf 31337759301653) (lf 31337759301653)) (node (lf 65424633258007) (lf 7896017197248293535772) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 1144037459110920246) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 101166210285606) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597587) (lf 3424553) (lf 118758396592166) (lf 1597587)) (node (lf 95668720124038) (lf 13087801408) (lf 95668720124038) (lf 95668720124038)) (node (lf 869299194305118384) (lf 7896071241543333707806) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 106994141370981130044981282) (lf 9076473698983914684424) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3020136461) (lf 3359067) (lf 9076843033735778336848) (lf 3020136461)) (node (lf 8707655931444491223180) (lf 6641539518842936737816) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 110514274869385) (lf 116559775957036) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 78074720927756) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 99516339626131) (lf 3539327) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 139648178307096) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 7379562419573154644020) (lf 1744981) (lf 1744981)) (node (lf 132507191877809) (lf 7231952420594004721684) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 119307280507017) (lf 1008893184392323102) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953542169) (lf 8855301932278463594524) (lf 35737953542169) (lf 35737953542169)) (node (lf 48933972287513) (lf 8265105220901695832128) (lf 48933972287513) (lf 48933972287513)) (node (lf 135256306679992) (lf 127555697705016) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13221798021) (lf 3375413) (lf 108863462883376) (lf 13221798021)) (node (lf 3288637449) (lf 14227767363) (lf 3288637449) (lf 3288637449)) (node (lf 11953940559313576148996) (lf 8265096195010743402526) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315726437) (lf 6789140484234552836104) (lf 7315726437) (lf 7315726437))) (node (node (lf 9961448981879698046982) (lf 3260771) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97318524510375) (lf 7822194189957278826520) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560226109437932765320) (lf 7379508373079091216430) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584194605) (lf 118756651761676) (lf 7584194605) (lf 7584194605))) (node (node (lf 7822230218758660702340) (lf 1008889885857439768) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325255864357) (lf 86871887822876) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307415701) (lf 7896161325630509187124) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662547) (lf 130851950936086) (lf 16443662547) (lf 16443662547))) (node (node (lf 103364630315148) (lf 954870334929666092) (lf 103364630315148) (lf 103364630315148)) (node (lf 1564851) (lf 9371900838335818137628) (lf 1564851) (lf 1564851)) (node (lf 123709622493385) (lf 9372026963314640552008) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204243271870) (lf 118761215164496) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 108863999754296) (lf 13355901063)) (node (lf 7181033515) (lf 1008922877850550356) (lf 7181033515) (lf 7181033515)) (node (lf 118210990497927) (lf 8264925065921484406828) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 8560081958509419560968) (lf 16443547845) (lf 16443547845))) (node (node (lf 5436219405) (lf 3244399) (lf 5436219405) (lf 5436219405)) (node (lf 8781505959783715651726) (lf 7084360455804573614104) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027366541) (lf 7896071250339426730030) (lf 14027366541) (lf 14027366541)) (node (lf 69826438324271) (lf 135249460641806) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 84023517546404981246148614) (lf 107212853133340) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103915996881045) (lf 9371720694350722990108) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426781003799) (lf 963880277192015926) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443547829) (lf 8560172038198548529174) (lf 16443547829) (lf 16443547829))) (node (node (lf 999903581552427150) (lf 107214463746100) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953559213) (lf 8855211861385427648542) (lf 12953559213) (lf 12953559213)) (node (lf 122060556353738) (lf 9372026969911710318676) (lf 122060556353738) (lf 122060556353738)) (node (lf 3547567) (lf 91270471270436) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 7969786164642314584102) (lf 1106053)) (node (lf 8412526040113556504708) (lf 117660831105078) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 9371756724247253647390) (lf 12819226783) (lf 12819226783)) (node (lf 123710025179345) (lf 7674512142180183867400) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 5033287691) (lf 3375445) (lf 127556503011396) (lf 5033287691)) (node (lf 97318390292645) (lf 6641530511643681980440) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 105564659515436) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 108860778528776) (lf 16577781959) (lf 16577781959))) (node (node (lf 29138736029715) (lf 3391869) (lf 29138736029715) (lf 29138736029715)) (node (lf 7583834161) (lf 8855301930079440338968) (lf 7583834161) (lf 7583834161)) (node (lf 16175079633) (lf 8855401021365870575662) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913489) (lf 82473304375316) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 48932092846103) (lf 878307491057238046) (lf 48932092846103) (lf 48932092846103)) (node (lf 93696104730989123407855638) (lf 864776894657511452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 7896107289032050409536) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310323415) (lf 101166881374256) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 2483200005) (lf 3309867) (lf 135251071254566) (lf 2483200005)) (node (lf 1035923583015338118) (lf 1144019866924638272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 106115624272048) (lf 109961766567966) (lf 106115624272048) (lf 106115624272048)) (node (lf 1876163) (lf 96766150443016) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049477) (lf 3539291) (lf 135253889826896) (lf 95118293049477)) (node (lf 1433647) (lf 86871619387416) (lf 1433647) (lf 1433647)) (node (lf 128106595147913) (lf 139649520484396) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 6493920523659648335884) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339658901) (lf 774702703288090648) (lf 99516339658901) (lf 99516339658901)) (node (lf 92487031301390908245950482) (lf 8265105198911463276568) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610181) (lf 8855301945472603127860) (lf 64327403610181) (lf 64327403610181)) (node (lf 132506789224625) (lf 8560117993903508357140) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 119309428007049) (lf 1080950779503992862) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526453) (lf 7896107269240841109532) (lf 12953526453) (lf 12953526453)) (node (lf 12691792317210438467608) (lf 9372026958916594040896) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 134155989614776) (lf 108864805060676) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 4764852231) (lf 3359031) (lf 118759067680816) (lf 4764852231)) (node (lf 7046733833) (lf 14362894422) (lf 7046733833) (lf 7046733833)) (node (lf 15369576645) (lf 8855401012569777553438) (lf 15369576645) (lf 15369576645)) (node (lf 7852630117) (lf 6494001586253917896712) (lf 7852630117) (lf 7852630117))) (node (node (lf 86871016292486) (lf 3211625) (lf 86871016292486) (lf 86871016292486)) (node (lf 97318524477583) (lf 9371720692151699734552) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663051) (lf 9371756733043346669614) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 82472901722126) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 17044108140563) (lf 1080947480969109528) (lf 17044108140563) (lf 17044108140563)) (node (lf 93091568025198314593337380) (lf 8855148809891132719132) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406084) (lf 8265105214304626065460) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16309182643) (lf 7969732112650693017622) (lf 16309182643) (lf 16309182643))) (node (node (lf 990895282651824268) (lf 1144008871808360492) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1548349) (lf 8855446047466539712540) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 139652204838996) (lf 14564368537) (lf 14564368537)) (node (lf 3162371) (lf 134154915053656) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1677795335) (lf 3473729) (lf 8560262128882793775160) (lf 1677795335)) (node (lf 15772000427) (lf 1144030862041055299) (lf 15772000427) (lf 15772000427)) (node (lf 1035937878814244998) (lf 7084360466799689891884) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 7674674271766769500168) (lf 1892455) (lf 1892455))) (node (node (lf 10035389090457404407816) (lf 3375473) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 3288719405) (lf 8264952076524132401176) (lf 3288719405) (lf 3288719405)) (node (lf 14832672909) (lf 109962840309806) (lf 14832672909) (lf 14832672909)) (node (lf 140203907735787) (lf 7969732108252646506510) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118208171548823) (lf 13087506460) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759972) (lf 7379481341585722294300) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419557713788950) (lf 14227767350) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023543) (lf 118757322850326) (lf 2023543) (lf 2023543))) (node (node (lf 417827) (lf 12080021539) (lf 417827) (lf 417827)) (node (lf 12684992669) (lf 7084333437505344225310) (lf 12684992669) (lf 12684992669)) (node (lf 1810645) (lf 9372026976508780085344) (lf 1810645) (lf 1810645)) (node (lf 3408145) (lf 8560118002699601379364) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 7674674288259443916838) (lf 1597573)) (node (lf 6912598055) (lf 123158389325878) (lf 6912598055) (lf 6912598055)) (node (lf 11806208975238779568176) (lf 954849988058726430) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709958095064) (lf 6124994647185017716744) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 11476787339) (lf 3359063) (lf 114362497499206) (lf 11476787339)) (node (lf 97318390243469) (lf 85772107743256) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333810761) (lf 8855301941074556616748) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 114358336749576) (lf 1908841) (lf 1908841))) (node (node (lf 46731190542357) (lf 3506557) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030849709) (lf 7896107267041817853976) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 9372026949020989390894) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510795824) (lf 118757188632596) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 48932092846089) (lf 10603749406) (lf 48932092846089) (lf 48932092846089)) (node (lf 1515577) (lf 963856087936057372) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 117660629778496) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577798361) (lf 129754184122416) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 10000343173) (lf 3440941) (lf 8560118009296671146032) (lf 10000343173)) (node (lf 7046750245) (lf 954873085252239432) (lf 7046750245) (lf 7046750245)) (node (lf 614467) (lf 8855337962174994251806) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 114358336749576) (lf 1892547) (lf 1892547))) (node (node (lf 774704907278172292) (lf 3440993) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026049810447) (lf 8855148807692109463576) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107668906181) (lf 9371900847131911159852) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 114358605185036) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136316053) (lf 900803493189935128) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 9371954879332323426328) (lf 1482805) (lf 1482805)) (node (lf 12544182333624451366932) (lf 8265042163909842763828) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1085498367919390896) (lf 8781541973183208931348) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7969822186296669536392) (lf 783720896249823267) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516157) (lf 116558702215196) (lf 516157) (lf 516157)) (node (lf 14564384981) (lf 131954818023496) (lf 14564384981) (lf 14564384981)) (node (lf 208914994790460) (lf 129755526299716) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 9597689991) (lf 3506487) (lf 7305793459875714990136) (lf 9597689991)) (node (lf 7046897673) (lf 16107044899) (lf 7046897673) (lf 7046897673)) (node (lf 15369674949) (lf 9372026940224896368670) (lf 15369674949) (lf 15369674949)) (node (lf 6778560549) (lf 8560036922513145774088) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739465) (lf 3178861) (lf 1006739465) (lf 1006739465)) (node (lf 96218744414351) (lf 7379481339386699038744) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772246155) (lf 954858784151748654) (lf 15772246155) (lf 15772246155)) (node (lf 16175177901) (lf 101164599672846) (lf 16175177901) (lf 16175177901))) (node (node (lf 47830836387863) (lf 1143997876692082712) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702591025331) (lf 774704901438930972) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002017000365523092) (lf 900825483422728246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679221) (lf 91269531746326) (lf 7852679221) (lf 7852679221))) (node (node (lf 157234323775510) (lf 11677319203) (lf 157234323775510) (lf 157234323775510)) (node (lf 532541) (lf 6641602572536254922782) (lf 532541) (lf 532541)) (node (lf 8265118743802991411352) (lf 131956428636256) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3227907) (lf 130857722298476) (lf 3227907) (lf 3227907)))) (node (node (node (lf 598025) (lf 3178821) (lf 130854232637496) (lf 598025)) (node (lf 1417261) (lf 1080981565829988419) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 7896017206044386557996) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 101164197019656) (lf 7047274535) (lf 7047274535))) (node (node (lf 1543675923) (lf 3178869) (lf 1543675923) (lf 1543675923)) (node (lf 4362477615) (lf 900803493190090776) (lf 4362477615) (lf 4362477615)) (node (lf 1062963874826322060) (lf 8855337970971087274030) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 140203907735727) (lf 7674638246268285353998) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 711652314142883974) (lf 963877533110681628) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9002857885867424645268) (lf 8264925057125391384604) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415315) (lf 17046683702) (lf 135804250415315) (lf 135804250415315)) (node (lf 69826975162423) (lf 101166076067876) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1466531) (lf 1008913530995081268) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 7895990176750040891422) (lf 4362592303) (lf 4362592303)) (node (lf 17114603743) (lf 6789032397843495747592) (lf 17114603743) (lf 17114603743)) (node (lf 3358995) (lf 7969885242734605287460) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 9002902911963730853926) (lf 1597575)) (node (lf 56628540203047) (lf 900825483422752832) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441187619047669808) (lf 1144001175226859550) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 827459) (lf 7674521149379438624776) (lf 827459) (lf 827459))) (node (node (lf 1946263563) (lf 3539287) (lf 127556637229126) (lf 1946263563)) (node (lf 130304812884133) (lf 8855139800492854706200) (lf 130304812884133) (lf 130304812884133)) (node (lf 99135164195684672269221896) (lf 7896107278036934131756) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175145191) (lf 127552476479496) (lf 16175145191) (lf 16175145191))) (node (node (lf 83418980840614172431630340) (lf 3408255) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 131953275027628) (lf 116558433779736) (lf 131953275027628) (lf 131953275027628)) (node (lf 14295916691) (lf 963869282075590708) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107217) (lf 7305649324896429572116) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573028832560971784) (lf 954870333990141982) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543159) (lf 105563585773596) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348761) (lf 7896161332227578953792) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443580601) (lf 107764488110136) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 11074117765) (lf 3408175) (lf 8560172052492199690288) (lf 11074117765)) (node (lf 3825524745) (lf 1080973869248479299) (lf 3825524745) (lf 3825524745)) (node (lf 1663171) (lf 123155906297886) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 130851011411976) (lf 1990851) (lf 1990851))) (node (node (lf 2080497671) (lf 3539297) (lf 2080497671) (lf 2080497671)) (node (lf 91277957943850287122169894) (lf 774702702415675416) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311039013001) (lf 8855446056262632734764) (lf 119311039013001) (lf 119311039013001)) (node (lf 1941613) (lf 90169349013516) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283269) (lf 10201096216) (lf 117110136283269) (lf 117110136283269)) (node (lf 29140480991253) (lf 6641539521041959993372) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530389) (lf 117659824472116) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986913395) (lf 107762206408726) (lf 7986913395) (lf 7986913395))) (node (node (lf 1279055281468375052) (lf 11543273516) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1414164371881738282) (lf 139648446742556) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 123709622509721) (lf 8265105225299742343240) (lf 123709622509721) (lf 123709622509721)) (node (lf 210015244697662) (lf 127556637229126) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 10134610055) (lf 3440955) (lf 107764488110136) (lf 10134610055)) (node (lf 10920940896786848186376) (lf 17047249022) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 1630279) (lf 7379481350381815316524) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 7231916385199915925512) (lf 15638241445) (lf 15638241445))) (node (node (lf 5435940873) (lf 3309933) (lf 5435940873) (lf 5435940873)) (node (lf 131404458745999) (lf 8264925054926368129048) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906463941) (lf 1144009971319881774) (lf 15906463941) (lf 15906463941)) (node (lf 69826572574827) (lf 118756785979406) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 47830836371475) (lf 878288799225069596) (lf 47830836371475) (lf 47830836371475)) (node (lf 103916265447573) (lf 7822194192156302082076) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106587159) (lf 1008911876090232886) (lf 48934106587159) (lf 48934106587159)) (node (lf 13724904574675183108148) (lf 7969822184643240591382) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 104464276177038) (lf 954870335063883822) (lf 104464276177038) (lf 104464276177038)) (node (lf 4094009373) (lf 94568603549726) (lf 4094009373) (lf 4094009373)) (node (lf 1810635) (lf 8855401042256591503444) (lf 1810635) (lf 1810635)) (node (lf 3416479) (lf 2015350) (lf 3416479) (lf 3416479)))) (node (node (node (lf 83572078723204) (lf 3342661) (lf 8560181070686570725444) (lf 83572078723204)) (node (lf 59926403964941) (lf 1080987066810892384) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933703852103) (lf 864785690750533676) (lf 48933703852103) (lf 48933703852103)) (node (lf 6912794663) (lf 8560172030501967134728) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013707411) (lf 3228023) (lf 12013707411) (lf 12013707411)) (node (lf 7583703087) (lf 1008889885857595416) (lf 7583703087) (lf 7583703087)) (node (lf 1712209) (lf 123156980039726) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796782) (lf 101164599672846) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 963857191877664902) (lf 1080971123422527516) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 31339772698647) (lf 7084360458003596869660) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 1008923970718318646) (lf 119311441649815) (lf 119311441649815)) (node (lf 13798732086116386390070) (lf 127554355527716) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 88255274414894044026257412) (lf 1144021519816441908) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309023) (lf 810734797969588254) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 6051171642093026263048) (lf 17114587295) (lf 17114587295)) (node (lf 3375385) (lf 9076770951952484466724) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 286739) (lf 3391773) (lf 134151425392676) (lf 286739)) (node (lf 1026919682631049378) (lf 1597494) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575599) (lf 7896017198347805163550) (lf 12953575599) (lf 12953575599)) (node (lf 23623114840) (lf 78074452492296) (lf 23623114840) (lf 23623114840))) (node (node (lf 109961364447364) (lf 3244363) (lf 8560262135479863541828) (lf 109961364447364)) (node (lf 90671650296583557193433100) (lf 5829873772398985314328) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259986953) (lf 1008900880973873196) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 8560181037701221892104) (lf 16577847527) (lf 16577847527))) (node (node (lf 945853788350218387) (lf 3187075) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 62126769446957) (lf 7822284261949826400280) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513271053890756680) (lf 8855392014166615818286) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129856946281) (lf 130851414065166) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 48929945346069) (lf 86865915330590) (lf 48929945346069) (lf 48929945346069)) (node (lf 65424633159703) (lf 8264952078723155656732) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 1144046255204073526) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783959) (lf 108862791794726) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 7158066364012550996100) (lf 3457321) (lf 127554489745446) (lf 7158066364012550996100)) (node (lf 126455515504802) (lf 954868679756505152) (lf 126455515504802) (lf 126455515504802)) (node (lf 869299194305118384) (lf 8265006123018195828766) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892581) (lf 82472499068936) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049483) (lf 3391835) (lf 127557308317776) (lf 95118293049483)) (node (lf 8707709976289488486540) (lf 711652307632373784) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035271) (lf 117659287601196) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241481) (lf 6493893502061884063756) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108525670547) (lf 702645109250031640) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 8265096191712208519192) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610195) (lf 105565196386356) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507057856721) (lf 7305739396888977145876) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 119309428007063) (lf 1008895937332641822) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825639449) (lf 9371810766343270563868) (lf 3825639449) (lf 3825639449)) (node (lf 53332287234073) (lf 8855401031261475225664) (lf 53332287234073) (lf 53332287234073)) (node (lf 135256306548920) (lf 130854232637496) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 1105927) (lf 3391797) (lf 7969930285327948841008) (lf 1105927)) (node (lf 7046832165) (lf 14228676692) (lf 7046832165) (lf 7046832165)) (node (lf 97926681115941660810297348) (lf 8855392005370522796062) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 8560027915313891016712) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938911371) (lf 3309923) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524510351) (lf 7895981166252251250712) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560262138234951729288) (lf 98967723868206) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693613) (lf 81373390077966) (lf 7315693613) (lf 7315693613))) (node (node (lf 7822230220957683957892) (lf 1008895936929988632) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 64325255864341) (lf 7822131141761518780444) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206597) (lf 8265096207105371308084) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662515) (lf 135249997512726) (lf 16443662515) (lf 16443662515))) (node (node (lf 120956816359564) (lf 963864884029186092) (lf 120956816359564) (lf 120956816359564)) (node (lf 1564843) (lf 8265105201110486532124) (lf 1564843) (lf 1564843)) (node (lf 15101272277) (lf 117661971955796) (lf 15101272277) (lf 15101272277)) (node (lf 140204243140798) (lf 127557308317776) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 7969930289725995352120) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 1080980466318344259) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127008023044231) (lf 8855220876281263800364) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547813) (lf 96766150443016) (lf 16443547813) (lf 16443547813))) (node (node (lf 5436219401) (lf 3260783) (lf 5436219401) (lf 5436219401)) (node (lf 8781505959783715618958) (lf 7379508360984463310872) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832771213) (lf 8265006131814288850990) (lf 14832771213) (lf 14832771213)) (node (lf 69826438291503) (lf 1163278) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 87421443301523) (lf 900827138327379996) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702859460757) (lf 6641611578635998052380) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426780905495) (lf 1008916274136809526) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443416757) (lf 7674737329858134196246) (lf 16443416757) (lf 16443416757))) (node (node (lf 303139) (lf 864790088998453300) (lf 303139) (lf 303139)) (node (lf 12953559197) (lf 9371720695450234617886) (lf 12953559197) (lf 12953559197)) (node (lf 15101305045) (lf 8855446079352376918102) (lf 15101305045) (lf 15101305045)) (node (lf 3358983) (lf 6789194542823244169252) (lf 3358983) (lf 3358983))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 8560081975002093977638) (lf 1138821)) (node (lf 1368103) (lf 123151745204259) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 864777994169139230) (lf 17114325167) (lf 17114325167)) (node (lf 123709890961617) (lf 8559955857719852957704) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9597722763) (lf 3391829) (lf 7969930297422576746566) (lf 9597722763)) (node (lf 97318390292621) (lf 702645108377616408) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333745221) (lf 7822284272944942678060) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 7969930263337716285448) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004465171) (lf 3416479) (lf 29139004465171) (lf 29139004465171)) (node (lf 925745) (lf 9371810764144247308312) (lf 925745) (lf 925745)) (node (lf 132506252353737) (lf 9371909855430677545006) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856716849) (lf 96766955749396) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 31337759285257) (lf 900806791724818462) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104703966975552176150) (lf 900805692213346332) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061472918) (lf 8855337980866691924032) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144050111280365782) (lf 114361021104176) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 4630683653) (lf 3326251) (lf 7305739412282139934768) (lf 4630683653)) (node (lf 3288653861) (lf 13422362691) (lf 3288653861) (lf 3288653861)) (node (lf 106115490054320) (lf 7822320294045380313118) (lf 106115490054320) (lf 106115490054320)) (node (lf 1876131) (lf 101164197019656) (lf 1876131) (lf 1876131))) (node (node (lf 10537246853) (lf 3318163) (lf 127557845188696) (lf 10537246853)) (node (lf 61026184060967) (lf 7822131139562495524888) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311039013061) (lf 7896161321232462676012) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315742795) (lf 90169349013516) (lf 7315742795) (lf 7315742795))) (node (node (lf 117108525703317) (lf 83567380447256) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170899) (lf 8855401009271242670104) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 9371810779537410097204) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919587536) (lf 7674737328758622568468) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 828746454143238280) (lf 1080971123556745246) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416622745) (lf 8265042150715703230492) (lf 12416622745) (lf 12416622745)) (node (lf 12691792317210304249880) (lf 116561655005256) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 208914994790460) (lf 114362363281476) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 2617434119) (lf 3408183) (lf 127555160834096) (lf 2617434119)) (node (lf 3825606665) (lf 15033172003) (lf 3825606665) (lf 3825606665)) (node (lf 13490495621) (lf 9371909846634584522782) (lf 13490495621) (lf 13490495621)) (node (lf 7315693637) (lf 6789149491433807593480) (lf 7315693637) (lf 7315693637))) (node (node (lf 95667109314694) (lf 3228009) (lf 95667109314694) (lf 95667109314694)) (node (lf 131403519221927) (lf 6641611576436974796824) (lf 131403519221927) (lf 131403519221927)) (node (lf 1486246156182241290) (lf 864786790262161454) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 15906726061) (lf 90169483231246) (lf 15906726061) (lf 15906726061))) (node (node (lf 30238247673875) (lf 1080947480969371672) (lf 30238247673875) (lf 30238247673875)) (node (lf 93091568025198314593337364) (lf 9371657643955939688476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117540287063797563540) (lf 8855401024664405458996) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1108019665060905138) (lf 9076536757075279380502) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1302559) (lf 878300895061114926) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 9371954881531346681884) (lf 4362575925) (lf 4362575925)) (node (lf 15101272265) (lf 123159664394326) (lf 15101272265) (lf 15101272265)) (node (lf 3187075) (lf 135254426697816) (lf 3187075) (lf 3187075)))) (node (node (node (lf 73735) (lf 3506497) (lf 9076770962947600744504) (lf 73735)) (node (lf 11745452171) (lf 1144030866671910996) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 7379508371979579588652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 7969822176946659196936) (lf 7449944167) (lf 7449944167))) (node (node (lf 1225023082331226124) (lf 3408241) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 35737416622125) (lf 8855247886883911794712) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906414733) (lf 7822320302841473335342) (lf 15906414733) (lf 15906414733)) (node (lf 132507192090799) (lf 8560027918612425900046) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118207768879239) (lf 954848888547205148) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857885867424759956) (lf 95667980976156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511405016791359471638) (lf 14362001462) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826975260759) (lf 129752439291926) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1351843) (lf 12080144436) (lf 1351843) (lf 1351843)) (node (lf 864795044384964764) (lf 7379481342685233922078) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 14832803997) (lf 5239505895649074839560) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 101166076067876) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 8560118003799113007142) (lf 1138823)) (node (lf 3691307015) (lf 139646432886819) (lf 3691307015) (lf 3691307015)) (node (lf 11806208975238779568176) (lf 963857187447685150) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709958095056) (lf 6789077433839769534472) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13624270987) (lf 3408215) (lf 8560262136579375169606) (lf 13624270987)) (node (lf 130304007577765) (lf 7822122132363240767512) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933703852041) (lf 9371810775139363586092) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584161895) (lf 8560262102494514708488) (lf 7584161895) (lf 7584161895))) (node (node (lf 46732801155093) (lf 3539325) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607919) (lf 8265042148516679974936) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839151123) (lf 864790088797044788) (lf 5839151123) (lf 5839151123)) (node (lf 13577312605488242360368) (lf 129752305074196) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10330428896601853558792) (lf 13087522846) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558581) (lf 1008892084880850972) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 123158187999296) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577798329) (lf 130853695766576) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 11074084997) (lf 3457325) (lf 101166881374256) (lf 11074084997)) (node (lf 3825606695) (lf 963880277192015939) (lf 3825606695) (lf 3825606695)) (node (lf 680003) (lf 9371846796239801221150) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 118756383326216) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 3473761) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 9371657641756916432920) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502109321) (lf 8265105209906579554348) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 129751768203276) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626117) (lf 900803493190197272) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638579237) (lf 9372026936926361485336) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308436063486623764) (lf 8855337974269622157364) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1085498367650955440) (lf 8560226080294565445652) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 972878684850667656) (lf 878300894926897196) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516147) (lf 117658213859356) (lf 516147) (lf 516147)) (node (lf 119311441764505) (lf 139651399532616) (lf 119311441764505) (lf 119311441764505)) (node (lf 2089087) (lf 1605700) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134560903) (lf 3522871) (lf 7674728341350577111096) (lf 10134560903)) (node (lf 10920724719606016802824) (lf 16107044931) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 14295801989) (lf 6641611587432091074604) (lf 14295801989) (lf 14295801989)) (node (lf 15906709733) (lf 9002758780282980319240) (lf 15906709733) (lf 15906709733))) (node (node (lf 3288457229) (lf 3195245) (lf 3288457229) (lf 3288457229)) (node (lf 131403384971431) (lf 95667712540696) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027415749) (lf 963865983540707374) (lf 14027415749) (lf 14027415749)) (node (lf 15906676909) (lf 107761669537806) (lf 15906676909) (lf 15906676909))) (node (node (lf 30238247673863) (lf 1144021517937393688) (lf 30238247673863) (lf 30238247673863)) (node (lf 99517816152213) (lf 7084324429206577840156) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834291348) (lf 12885426230) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852564565) (lf 7969786155846221561878) (lf 7852564565) (lf 7852564565))) (node (node (lf 157234323775502) (lf 11677491246) (lf 157234323775502) (lf 157234323775502)) (node (lf 4094074925) (lf 774706000950558750) (lf 4094074925) (lf 4094074925)) (node (lf 23220338762) (lf 139653010145376) (lf 23220338762) (lf 23220338762)) (node (lf 3260675) (lf 1933420) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4899151881) (lf 3195205) (lf 134152767569976) (lf 4899151881)) (node (lf 59926672416811) (lf 1080981571400237142) (lf 59926672416811) (lf 59926672416811)) (node (lf 48933166964805) (lf 8264952087519248678956) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 7305793433487435923464) (lf 7986864231) (lf 7986864231))) (node (node (lf 3422724115) (lf 3228021) (lf 3422724115) (lf 3422724115)) (node (lf 401455) (lf 10200989720) (lf 401455) (lf 401455)) (node (lf 1062970472298791052) (lf 9371846805035894243374) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 140203773485231) (lf 8781442890692871716878) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7895918115861830975622) (lf 1008895937198424092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772796967) (lf 8855220867485170778140) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 1008922871206674486) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826975031351) (lf 108862657576996) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351717) (lf 1080962874132037667) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 8264925058224903012382) (lf 4362592287) (lf 4362592287)) (node (lf 15101321375) (lf 7674476113383164837896) (lf 15101321375) (lf 15101321375)) (node (lf 3277077) (lf 9002902910864219226148) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204363) (lf 3162407) (lf 108862791794726) (lf 1204363)) (node (lf 56628003266567) (lf 900827140743299136) (lf 56628003266567) (lf 56628003266567)) (node (lf 1441187618913452080) (lf 7379562407478526738462) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 843843) (lf 7969669054559328321544) (lf 843843) (lf 843843))) (node (node (lf 3020005387) (lf 3211609) (lf 8560262142076933308496) (lf 3020005387)) (node (lf 130303739076749) (lf 9371648634557661675544) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135754491495030974873608) (lf 8265042159511796252716) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 132506789404873) (lf 129751499767816) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 86321931657363) (lf 3441023) (lf 86321931657363) (lf 86321931657363)) (node (lf 1080969475564880044) (lf 117657945423896) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16309215443) (lf 1008905279020384308) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107185) (lf 7305658332095684329492) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84122774184073) (lf 963857187447529502) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558553) (lf 7822284264148849655836) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106505241) (lf 8265096213702441074752) (lf 48934106505241) (lf 48934106505241)) (node (lf 16443449529) (lf 108863999754296) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 13221601413) (lf 3440943) (lf 107763951239216) (lf 13221601413)) (node (lf 7046897703) (lf 1144024264971190339) (lf 7046897703) (lf 7046897703)) (node (lf 1728707) (lf 131951999451166) (lf 1728707) (lf 1728707)) (node (lf 1597603) (lf 1114120) (lf 1597603) (lf 1597603))) (node (node (lf 3154239495) (lf 3162467) (lf 3154239495) (lf 3154239495)) (node (lf 91277957880799342247591950) (lf 7084324427007554584600) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128107132035209) (lf 9371954890327439704108) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584194667) (lf 6789194529629104635916) (lf 7584194667) (lf 7584194667))) (node (node (lf 6641530511650192507012) (lf 13087473688) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64324987412517) (lf 711654506655629340) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319301) (lf 123157382692916) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986896947) (lf 108861718052886) (lf 7986896947) (lf 7986896947))) (node (node (lf 156134677913620) (lf 13087637548) (lf 156134677913620) (lf 156134677913620)) (node (lf 1564861) (lf 7896161312436369653788) (lf 1564861) (lf 1564861)) (node (lf 14564384969) (lf 8855401035659521736776) (lf 14564384969) (lf 14564384969)) (node (lf 210015244632126) (lf 129755660517446) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 11208351879) (lf 3473723) (lf 7969885253729721565240) (lf 11208351879)) (node (lf 1400875) (lf 963886874261880867) (lf 1400875) (lf 1400875)) (node (lf 56630687883271) (lf 95669054717996) (lf 56630687883271) (lf 56630687883271)) (node (lf 16443613413) (lf 7305703361494888349704) (lf 16443613413) (lf 16443613413))) (node (node (lf 5436219407) (lf 3342701) (lf 5436219407) (lf 5436219407)) (node (lf 7010555477762724118670) (lf 8855220865286147522584) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13624713357) (lf 7379562416274619760686) (lf 13624713357) (lf 13624713357)) (node (lf 69826572574823) (lf 127552879132686) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 47830836371463) (lf 878296495806578716) (lf 47830836371463) (lf 47830836371463)) (node (lf 101716973625493) (lf 7895981168451274506268) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254343) (lf 1080969471201902646) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662549) (lf 101165136543766) (lf 16443662549) (lf 16443662549))) (node (node (lf 122056462221454) (lf 1008901984982138926) (lf 122056462221454) (lf 122056462221454)) (node (lf 499757) (lf 7822194193255813709854) (lf 499757) (lf 499757)) (node (lf 1827027) (lf 9371909876321398472788) (lf 1827027) (lf 1827027)) (node (lf 3449251) (lf 6494001601647080685604) (lf 3449251) (lf 3449251)))) (node (node (node (lf 900803497552822404) (lf 3162439) (lf 108864805060676) (lf 900803497552822404)) (node (lf 26941055082509) (lf 1080987063388209219) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874311) (lf 900814488306368556) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 9076680864566774104072) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (node (lf 4362477613) (lf 1080947480969265176) (lf 4362477613) (lf 4362477613)) (node (lf 62128917192777) (lf 131953073193006) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788374702) (lf 114358739402766) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 963857191810515078) (lf 1144021518205829148) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 65424767508519) (lf 7379508363183486566428) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 1080981565829988406) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798700558169410289718) (lf 129753378816036) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99517413499013) (lf 105557411676195) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341879) (lf 7084360459103108497438) (lf 8523341879) (lf 8523341879)) (node (lf 1144037465621446814) (lf 6493893499862860808200) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3408153) (lf 118758262374436) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 548883) (lf 3440925) (lf 6789194543922755797030) (lf 548883)) (node (lf 1026915284114751620) (lf 116561319460918) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575583) (lf 8264952079822667284510) (lf 12953575583) (lf 12953575583)) (node (lf 23623114832) (lf 81372987424776) (lf 23623114832) (lf 23623114832))) (node (node (lf 1006739467) (lf 3293515) (lf 118760409858116) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 6346382606463792283672) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933703852101) (lf 1080958476085542956) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911047) (lf 9002902895471056437256) (lf 16040911047) (lf 16040911047))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 7583703085) (lf 7896071238244798824472) (lf 7583703085) (lf 7583703085)) (node (lf 15101206729) (lf 9371900848231422787630) (lf 15101206729) (lf 15101206729)) (node (lf 62129856946257) (lf 82473304375316) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759301641) (lf 107212987351070) (lf 31337759301641) (lf 31337759301641)) (node (lf 93694038668630720082395158) (lf 8855247889082935050268) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191327264458147414166) (lf 109964048269376) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 127554489745446) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 129753513033766) (lf 1409392645)) (node (lf 1035923583015338118) (lf 963875879145463872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 106115624304824) (lf 8855301933377975222302) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925349) (lf 90169080578056) (lf 1925349) (lf 1925349))) (node (node (lf 10537246859) (lf 3440987) (lf 130855843250256) (lf 10537246859)) (node (lf 8707709974640019669132) (lf 7084261376612771282968) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 123156845821996) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145161) (lf 7674485122781442850828) (lf 16175145161) (lf 16175145161))) (node (node (lf 117110136283283) (lf 711652308504789016) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187603) (lf 8855392002071987912728) (lf 3557187603) (lf 3557187603)) (node (lf 48933972369429) (lf 7822284277342989189172) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507057856689) (lf 7674674278363839266836) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 101715094446217) (lf 1008893184392585246) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543129) (lf 109961632350236) (lf 4362543129) (lf 4362543129)) (node (lf 12691792317210438565960) (lf 8855446067257749012544) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1108019664322756792) (lf 134152767569976) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1543626759) (lf 3424565) (lf 114361021104176) (lf 1543626759)) (node (lf 3825508361) (lf 14362001443) (lf 3825508361) (lf 3825508361)) (node (lf 11953940565910645915652) (lf 9371900839435329765406) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 9002749773083725561864) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911367) (lf 3342691) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221931) (lf 8264916047727113371672) (lf 131403519221931) (lf 131403519221931)) (node (lf 8560262142083443769480) (lf 7896017207143898185774) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429734148749317144620) (lf 82472901722126) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7822230220957885309060) (lf 1008889885857701912) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 64324987297813) (lf 7895918118056491204636) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 8855392017465150701620) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880275) (lf 1228822) (lf 16577880275) (lf 16577880275))) (node (node (lf 120958896808084) (lf 1008900885470511148) (lf 120958896808084) (lf 120958896808084)) (node (lf 1466539) (lf 8855401011470265925660) (lf 1466539) (lf 1466539)) (node (lf 14564368585) (lf 123159530176596) (lf 14564368585) (lf 14564368585)) (node (lf 140203706269886) (lf 1704016) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 8560226100085774745656) (lf 7305658333200028598407)) (node (lf 11745468587) (lf 1080980471888609364) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575462789314) (lf 9371729710346070769708) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369543845) (lf 7231952413996934955016) (lf 15369543845) (lf 15369543845))) (node (node (lf 1225005487863463944) (lf 3285391) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 8781505959233624260750) (lf 98966247473176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906513037) (lf 8855301942174068244526) (lf 15906513037) (lf 15906513037)) (node (lf 13503584177088541573222) (lf 6789140487533087719438) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 118207768879251) (lf 10469269532) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702322458773) (lf 783712100693688348) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104419557713788998) (lf 1080973869248479286) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 134705544077493) (lf 8560181045397803286550) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 319523) (lf 900818886352986164) (lf 319523) (lf 319523)) (node (lf 12685058221) (lf 6641611579735509680158) (lf 12685058221) (lf 12685058221)) (node (lf 1843421) (lf 9371954913417183887446) (lf 1843421) (lf 1843421)) (node (lf 3293455) (lf 8560081973902582349860) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 96768163708966) (lf 1204357)) (node (lf 3691372583) (lf 123156241842230) (lf 3691372583) (lf 3691372583)) (node (lf 17114325151) (lf 900806791724974110) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976714764496) (lf 81372987424776) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11476770955) (lf 3424597) (lf 8560226107782356140102) (lf 11476770955)) (node (lf 95119232770189) (lf 7084252369413516525592) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166948361) (lf 7896071249239915102252) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 8560226073697495678984) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190509587) (lf 3441021) (lf 46731190509587) (lf 46731190509587)) (node (lf 7583834161) (lf 109961363914776) (lf 7583834161) (lf 7583834161)) (node (lf 131956429430984) (lf 8855446057362144362542) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129722499121) (lf 101165002326036) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 48929945329673) (lf 900806791725080606) (lf 48929945329673) (lf 48929945329673)) (node (lf 93696104730989123407757334) (lf 10469425180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 9371846814931498893376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896681) (lf 118759067680816) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4630814725) (lf 3375405) (lf 7674674293757002055728) (lf 4630814725)) (node (lf 3825524773) (lf 13423370312) (lf 3825524773) (lf 3825524773)) (node (lf 565315) (lf 7896107270340352737310) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 107761266884616) (lf 1925351) (lf 1925351))) (node (node (lf 11610988677) (lf 3375457) (lf 11610988677) (lf 11610988677)) (node (lf 61026184060943) (lf 7895918115857467949080) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035269) (lf 8265096202707324796972) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 96766418878476) (lf 7315742763) (lf 7315742763))) (node (node (lf 99516071190661) (lf 107212584697880) (lf 99516071190661) (lf 99516071190661)) (node (lf 16308936883) (lf 9371909843336049639448) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 109963242962996) (lf 64327403610133) (lf 64327403610133)) (node (lf 1085498367919587504) (lf 8560181044298291658772) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 972861642219094152) (lf 1144001175226966046) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953526425) (lf 8855337961075482624028) (lf 12953526425) (lf 12953526425)) (node (lf 123709622509781) (lf 117661166649416) (lf 123709622509781) (lf 123709622509781)) (node (lf 25502318652) (lf 118760409858116) (lf 25502318652) (lf 25502318652)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 129754184122416) (lf 4765048839)) (node (lf 7046897713) (lf 15033172035) (lf 7046897713) (lf 7046897713)) (node (lf 125908377215173) (lf 8855446048566051340318) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 7231871349203642138632) (lf 7852564549) (lf 7852564549))) (node (node (lf 95668115988618) (lf 3309929) (lf 95668115988618) (lf 95668115988618)) (node (lf 131404458762415) (lf 783709901670432792) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925323) (lf 900815587817996334) (lf 1925323) (lf 1925323)) (node (lf 16175177957) (lf 91268994875406) (lf 16175177957) (lf 16175177957))) (node (node (lf 47830433718291) (lf 1080971123154092056) (lf 47830433718291) (lf 47830433718291)) (node (lf 101716973740197) (lf 6420241642551826022428) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 9371909858729212428340) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 90170020102166) (lf 2007157) (lf 2007157))) (node (node (lf 1288063580368977934) (lf 900815587817930787) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362575917) (lf 9372026939125384740892) (lf 4362575917) (lf 4362575917)) (node (lf 15101272217) (lf 131955757547606) (lf 15101272217) (lf 15101272217)) (node (lf 3195139) (lf 1769560) (lf 3195139) (lf 3195139)))) (node (node (node (lf 204809) (lf 3522881) (lf 118759604551736) (lf 204809)) (node (lf 15772016811) (lf 1008923975214694486) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575395639430) (lf 98967589650476) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 8560117987306438590472) (lf 7986815079) (lf 7986815079))) (node (node (lf 1225023082331226120) (lf 3457393) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 3288719405) (lf 9371756720948718764056) (lf 3288719405) (lf 3288719405)) (node (lf 1062970472298791108) (lf 7896107279136445759534) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 140203907735783) (lf 90169483231246) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118208171532435) (lf 954870333855924252) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002839869819446395028) (lf 7822203199355556839452) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419007622332438) (lf 15033172022) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 69826975260727) (lf 91270471270436) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1368227) (lf 13087703092) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 95668115193886) (lf 1564735) (lf 1564735)) (node (lf 1810589) (lf 76974940848136) (lf 1810589) (lf 1810589)) (node (lf 3490065) (lf 7305793448880598712356) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 101166210285606) (lf 1204359)) (node (lf 6912663591) (lf 139646432993334) (lf 6912663591) (lf 6912663591)) (node (lf 1441187619047702584) (lf 1008893184392478750) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709958062288) (lf 7231799291609604079624) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 909820592747806859) (lf 3424599) (lf 118760544075846) (lf 909820592747806859)) (node (lf 103915728511117) (lf 7895909108658213191704) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874249) (lf 109962706092076) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584161865) (lf 118756383326216) (lf 7584161865) (lf 7584161865))) (node (node (lf 29139004465157) (lf 3359103) (lf 29139004465157) (lf 29139004465157)) (node (lf 132504104607917) (lf 8855337958876459368472) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430150867) (lf 900818886352879668) (lf 14430150867) (lf 14430150867)) (node (lf 13577312604388730732592) (lf 130851816718356) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10330573028832560988180) (lf 954849988058570782) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825655861) (lf 1144000075715231772) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603545) (lf 131954281152576) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577667257) (lf 135251742343216) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 13221568645) (lf 3506477) (lf 7305793455477668479024) (lf 13221568645)) (node (lf 3288653833) (lf 963880284506996808) (lf 3288653833) (lf 3288653833)) (node (lf 1614019) (lf 116558836432926) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 127552476479496) (lf 1990891) (lf 1990891))) (node (node (lf 2080497675) (lf 3490145) (lf 2080497675) (lf 2080497675)) (node (lf 61027123585039) (lf 6420241640352802766872) (lf 61027123585039) (lf 61027123585039)) (node (lf 128106595131529) (lf 8855401020266358947884) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 1146892) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525670533) (lf 900827138058944536) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339638579221) (lf 6346391615862070296604) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308434414017740820) (lf 9371846808334429126708) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1085497268139327664) (lf 90170020102166) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 972878684850651272) (lf 864785690951942188) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516139) (lf 123155772080156) (lf 516139) (lf 516139)) (node (lf 123709622509769) (lf 8855392028460266979400) (lf 123709622509769) (lf 123709622509769)) (node (lf 210015244697710) (lf 114362497499206) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 8560172056890246201400) (lf 11208302727)) (node (lf 10920940896786848202788) (lf 16107724912) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 15369543813) (lf 783720896786710572) (lf 15369543813) (lf 15369543813)) (node (lf 16443580645) (lf 91268592222216) (lf 16443580645) (lf 16443580645))) (node (node (lf 5435940877) (lf 3244397) (lf 5435940877) (lf 5435940877)) (node (lf 131403384971407) (lf 7822203197156533583896) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906513099) (lf 1008901980485500974) (lf 15906513099) (lf 15906513099)) (node (lf 1080994218402152620) (lf 108861181181966) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 47832447000599) (lf 711654505380560924) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702322573461) (lf 7379472334386467536924) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 954868679756480566) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 7305739397988488773654) (lf 7852564533) (lf 7852564533))) (node (node (lf 1288063580368977934) (lf 13087653934) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4094074909) (lf 7084324430306089467934) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 139654083887216) (lf 1827037) (lf 1827037)) (node (lf 3293443) (lf 1949806) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110511187370119) (lf 3260741) (lf 7674737355146901635140) (lf 110511187370119)) (node (lf 24741897609229) (lf 1144031961552699427) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 8855247897879028072492) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 7674728314962298044424) (lf 7449927751) (lf 7449927751))) (node (node (lf 10109185075051545919507) (lf 3277173) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 4362477615) (lf 954846689523843096) (lf 4362477615) (lf 4362477615)) (node (lf 1062970471896088716) (lf 116559910174766) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 140203773452463) (lf 96766553096206) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963857191877664914) (lf 1008913529384468508) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 31339772796951) (lf 9371729701549977747484) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610110881991) (lf 1080980466318344246) (lf 122610110881991) (lf 122610110881991)) (node (lf 65427854778423) (lf 114360215797796) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 3557138469) (lf 1080971125033140276) (lf 3557138469) (lf 3557138469)) (node (lf 8523358271) (lf 8855220868584682405918) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 76974940848136) (lf 17114587351) (lf 17114587351)) (node (lf 3277079) (lf 9076689887159191650340) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335435) (lf 3375401) (lf 7969930279830390702118) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 12885426211) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691389105) (lf 105563719991326) (lf 106115691389105) (lf 106115691389105)) (node (lf 876611) (lf 8559964864919107715080) (lf 876611) (lf 876611))) (node (node (lf 1946263557) (lf 3277145) (lf 9076770976141740277840) (lf 1946263557)) (node (lf 6936768500368374268044) (lf 6346391613663047041048) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 99135754527527676485861384) (lf 8855337969871575646252) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257865) (lf 130851011411976) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516071190675) (lf 3473791) (lf 99516071190675) (lf 99516071190675)) (node (lf 131954281685166) (lf 123155503644696) (lf 131954281685166) (lf 131954281685166)) (node (lf 14430134419) (lf 1080962874132054068) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074449) (lf 7305703368091958116372) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 101715094462613) (lf 963857187447791646) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825655833) (lf 7896071240443822080028) (lf 3825655833) (lf 3825655833)) (node (lf 53332287332425) (lf 8855392024062220468288) (lf 53332287332425) (lf 53332287332425)) (node (lf 15638143161) (lf 114361557975096) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 11074183301) (lf 3457327) (lf 7969885249331675054128) (lf 11074183301)) (node (lf 7046750217) (lf 1144024269602144328) (lf 7046750217) (lf 7046750217)) (node (lf 1613893) (lf 139648580960286) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 6125057697579801018376) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3154370575) (lf 3195235) (lf 3154370575) (lf 3154370575)) (node (lf 91277957943850287122169870) (lf 7379472332187444281368) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262142083443769540) (lf 9372026947921477763116) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742765) (lf 7674638245168773726220) (lf 7315742765) (lf 7315742765))) (node (node (lf 7822122132367603810436) (lf 954846689523949592) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64324987412501) (lf 7084261378811794538524) (lf 64324987412501) (lf 64324987412501)) (node (lf 117112149942421) (lf 131953475846196) (lf 117112149942421) (lf 117112149942421)) (node (lf 7718199347) (lf 118757322850326) (lf 7718199347) (lf 7718199347))) (node (node (lf 156134677913612) (lf 954857684640038947) (lf 156134677913612) (lf 156134677913612)) (node (lf 1548467) (lf 8265096193911231774748) (lf 1548467) (lf 1548467)) (node (lf 119311441666201) (lf 8855446071655795523656) (lf 119311441666201) (lf 119311441666201)) (node (lf 1720444884563640382) (lf 135253218738246) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 8560181064089500958776) (lf 13355835527)) (node (lf 3154485291) (lf 963886874261880899) (lf 3154485291) (lf 3154485291)) (node (lf 12027736542807803314182) (lf 7822203208151649861676) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676933) (lf 7674638242969750470664) (lf 15906676933) (lf 15906676933))) (node (node (lf 3288440841) (lf 3162479) (lf 3288440841) (lf 3288440841)) (node (lf 8781505959783715651750) (lf 9371729699350954491928) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832771269) (lf 105564793733166) (lf 14832771269) (lf 14832771269)) (node (lf 62129856897071) (lf 129751902421006) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 47832447049751) (lf 878297595318222876) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025317) (lf 8264916049926136627228) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 1144019866924613686) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662517) (lf 7305793441184017317910) (lf 16443662517) (lf 16443662517))) (node (node (lf 122058542669974) (lf 1008913530592428078) (lf 122058542669974) (lf 122058542669974)) (node (lf 499741) (lf 7895981169550786134046) (lf 499741) (lf 499741)) (node (lf 1827019) (lf 8855446078252865290324) (lf 1827019) (lf 1827019)) (node (lf 3482023) (lf 6789149506826970382372) (lf 3482023) (lf 3482023)))) (node (node (node (lf 109960357789828) (lf 3375433) (lf 8560226106682844512324) (lf 109960357789828)) (node (lf 59926672416805) (lf 1080987068958376032) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453641) (lf 11543167020) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 107761266884616) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013723795) (lf 3277175) (lf 12013723795) (lf 12013723795)) (node (lf 401453) (lf 1143997876691976216) (lf 401453) (lf 401453)) (node (lf 6510223433) (lf 139649654702126) (lf 6510223433) (lf 6510223433)) (node (lf 1144046262788341934) (lf 8781623034677966864398) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1253401) (lf 810734798842003486) (lf 1253401) (lf 1253401)) (node (lf 65424767508503) (lf 98966515908636) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164759) (lf 1144031961552699446) (lf 135804116164759) (lf 135804116164759)) (node (lf 17114783987) (lf 1343524) (lf 17114783987) (lf 17114783987))) (node (node (lf 125906229502117) (lf 109955995164726) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228243487) (lf 7379508364282998194206) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 6789041405042750504968) (lf 1843297) (lf 1843297)) (node (lf 3424537) (lf 127554355527716) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 7674638259462424887334) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 117653516083254) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17114341567) (lf 8855247890182446678046) (lf 17114341567) (lf 17114341567)) (node (lf 193520556769360) (lf 7305577260705321746440) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 2885787659) (lf 3244369) (lf 9076843027138708570180) (lf 2885787659)) (node (lf 90673421238059478307651596) (lf 6420169582758764707864) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874309) (lf 1144008871808253996) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 9076689871766028861448) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944596496403) (lf 3375485) (lf 15944596496403) (lf 15944596496403)) (node (lf 532529) (lf 8265006119719660945432) (lf 532529) (lf 532529)) (node (lf 16174948553) (lf 8265105211006091182126) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946225) (lf 7674521155976508391444) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 48929945346057) (lf 864777994370547742) (lf 48929945346057) (lf 48929945346057)) (node (lf 93696104730989123407855654) (lf 9371756723147742019612) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 7822320312737077985344) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310421719) (lf 1359910) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 134151559610406) (lf 4630618117)) (node (lf 126455045701766) (lf 1080969471201927232) (lf 126455045701766) (lf 126455045701766)) (node (lf 106115624304816) (lf 9371810767442782191646) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990885) (lf 91268592222216) (lf 1990885) (lf 1990885))) (node (node (lf 11610988683) (lf 3490139) (lf 134154378182736) (lf 11610988683)) (node (lf 8707709976289488437388) (lf 7379409281792660979736) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119310502125705) (lf 131952938975276) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080992019110461640) (lf 81373255860236) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 86321931657349) (lf 878288798956634136) (lf 86321931657349) (lf 86321931657349)) (node (lf 7717953587) (lf 9371900836136794882072) (lf 7717953587) (lf 7717953587)) (node (lf 64327135158293) (lf 8265006135112823734324) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507057660081) (lf 7969822183543728963604) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 119307280490633) (lf 1008913529518686238) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288703129) (lf 7822320292945868685340) (lf 106115288703129) (lf 106115288703129)) (node (lf 12691760790363645214744) (lf 9371954901322555981888) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 135255501242552) (lf 1507384) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 2617368583) (lf 3522869) (lf 8560262124484747264048) (lf 2617368583)) (node (lf 7046897701) (lf 14362001475) (lf 7046897701) (lf 7046897701)) (node (lf 14295834821) (lf 8265105202209998159902) (lf 14295834821) (lf 14295834821)) (node (lf 7047258149) (lf 90169080578056) (lf 7047258149) (lf 7047258149))) (node (node (lf 783713206178758790) (lf 3178857) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015240155303) (lf 8855211858086892765208) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560262142083443753096) (lf 8264952088618760306734) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175177963) (lf 6789077437138304417806) (lf 16175177963) (lf 16175177963))) (node (node (lf 1237015) (lf 1008913529116033048) (lf 1237015) (lf 1237015)) (node (lf 93089501971846011145191444) (lf 8264852999531353325596) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 9371900851529957670964) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 7305649325995941199894) (lf 16577880243) (lf 16577880243))) (node (node (lf 120958896808076) (lf 1008913530458210348) (lf 120958896808076) (lf 120958896808076)) (node (lf 104466222563498) (lf 9371909845535072895004) (lf 104466222563498) (lf 104466222563498)) (node (lf 119311307448473) (lf 131955623329876) (lf 119311307448473) (lf 119311307448473)) (node (lf 1148553160883421374) (lf 127557845188696) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1122313) (lf 3440961) (lf 114361557975096) (lf 1122313)) (node (lf 11611234443) (lf 1144030862041055267) (lf 11611234443) (lf 11611234443)) (node (lf 963880284776317062) (lf 810742494550982700) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003074085041038983332) (lf 7305739390291907379208) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1225023080049508360) (lf 3309935) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1450033) (lf 7822230218754297856024) (lf 1450033) (lf 1450033)) (node (lf 15906611397) (lf 9371810776238875213870) (lf 15906611397) (lf 15906611397)) (node (lf 13503521126143666995246) (lf 7305649321597894688782) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 87421443301511) (lf 10469531676) (lf 87421443301511) (lf 87421443301511)) (node (lf 6936804533563976614036) (lf 7084333436405832597532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12617969311018801217558) (lf 1144024264971190326) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1103514964915290292) (lf 8560226081394077073430) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 352291) (lf 900827139937992756) (lf 352291) (lf 352291)) (node (lf 12685058205) (lf 783713200205316126) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 9372026971011221946454) (lf 15101304989) (lf 15101304989)) (node (lf 3375377) (lf 96768029491236) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 7231952430489609371686) (lf 1335429)) (node (lf 3154436103) (lf 123151745310774) (lf 3154436103) (lf 3154436103)) (node (lf 1581121) (lf 10603642910) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764496) (lf 82472499068936) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624254603) (lf 3539285) (lf 9076734941847163109446) (lf 13624254603)) (node (lf 130303739125925) (lf 7379400274593406222360) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 8265006130714777223212) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 9076734907762302648328) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004497941) (lf 3473789) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783085) (lf 7822320290746845429784) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 9371954891426951331886) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 107762072190996) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 48932092846101) (lf 900827138461597726) (lf 48932092846101) (lf 48932092846101)) (node (lf 93696104730988573316399126) (lf 954848888547098652) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 116561118134336) (lf 1777753) (lf 1777753)) (node (lf 16577896633) (lf 127555160834096) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 7969822198936891752496) (lf 9463472261)) (node (lf 2617548809) (lf 954873077803057219) (lf 2617548809) (lf 2617548809)) (node (lf 581699) (lf 8265042151815214858270) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 108860778528776) (lf 1990887) (lf 1990887))) (node (node (lf 11611119757) (lf 3408225) (lf 11611119757) (lf 11611119757)) (node (lf 61026049810471) (lf 8264852997332330070040) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455598217) (lf 8855392013067104190508) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960523) (lf 101164465455116) (lf 7449960523) (lf 7449960523))) (node (node (lf 117108257235077) (lf 864774695835664408) (lf 117108257235077) (lf 117108257235077)) (node (lf 1089970077883973778) (lf 8855446045267516456984) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 64327135043605) (lf 7822320306140008218676) (lf 64327135043605) (lf 64327135043605)) (node (lf 8892402629997261095088) (lf 8707754996888236507156) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 972878684850667668) (lf 1144021518340046878) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105565532881048) (lf 9371846795140289593372) (lf 105565532881048) (lf 105565532881048)) (node (lf 119311441764553) (lf 123158724870216) (lf 119311441764553) (lf 119311441764553)) (node (lf 25502253116) (lf 127556503011396) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 79187223900077411688054791) (lf 3473719) (lf 130853695766576) (lf 79187223900077411688054791)) (node (lf 7046832137) (lf 15033983072) (lf 7046832137) (lf 7046832137)) (node (lf 117111478853765) (lf 9371954882630858309662) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 7674593206973476683784) (lf 7852564517) (lf 7852564517))) (node (node (lf 95668115988614) (lf 3342697) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403519221903) (lf 7084333434206809341976) (lf 131403519221903) (lf 131403519221903)) (node (lf 1663115) (lf 11677384750) (lf 1663115) (lf 1663115)) (node (lf 132507057823917) (lf 96766553096206) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 30238650343447) (lf 1143997876691820568) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973740181) (lf 6641602571436743295004) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 9372026952319524274228) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852679253) (lf 6789149499130388987926) (lf 7852679253) (lf 7852679253))) (node (node (lf 157232243326990) (lf 900827139535339566) (lf 157232243326990) (lf 157232243326990)) (node (lf 4362575901) (lf 6420241643651337650206) (lf 4362575901) (lf 4362575901)) (node (lf 14564270233) (lf 139652339056726) (lf 14564270233) (lf 14564270233)) (node (lf 3219847) (lf 1900648) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4899151881) (lf 3547567) (lf 129754720993336) (lf 4899151881)) (node (lf 8633859947400709554314) (lf 1008923977362178134) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 7822230229749414133804) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 9002839845076273135624) (lf 7047274567) (lf 7047274567))) (node (node (lf 1225023082331209736) (lf 3482023) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 62125695688749) (lf 864774695634255896) (lf 62125695688749) (lf 62125695688749)) (node (lf 990906280788394124) (lf 8265042160611307880494) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 132507192058031) (lf 91268994875406) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118208171532423) (lf 963856087935901724) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002857884217955877012) (lf 7895990175650529263644) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748167) (lf 16107044918) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975162455) (lf 96768029491236) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1400995) (lf 963869282075697204) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 7822203200455068467230) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 6493884492663606050824) (lf 15101321431) (lf 15101321431)) (node (lf 3522833) (lf 107763145932836) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 107763280150566) (lf 1335431)) (node (lf 30239724199943) (lf 139651063988278) (lf 30239724199943) (lf 30239724199943)) (node (lf 1441187619047702576) (lf 1080950779504148510) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123709823844560) (lf 7305586267904576503816) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1155085) (lf 3490135) (lf 9076843028238220197958) (lf 1155085)) (node (lf 103915460010125) (lf 8264843990133075312664) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745161) (lf 7822320301741961707564) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960349040712) (lf 9076842994153359736840) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 46732801187861) (lf 3383707) (lf 46732801187861) (lf 46732801187861)) (node (lf 105564995961004) (lf 9371846792941266337816) (lf 105564995961004) (lf 105564995961004)) (node (lf 16309199059) (lf 12080037940) (lf 16309199059) (lf 16309199059)) (node (lf 132507192107241) (lf 1212436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573028832560988168) (lf 954849988058832926) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772813337) (lf 7379562406379015110684) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348809) (lf 139650862661696) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443580633) (lf 1441840) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 7969876242132420296752) (lf 10000375941)) (node (lf 7046832167) (lf 1008916280780783688) (lf 7046832167) (lf 7046832167)) (node (lf 1630403) (lf 117658348077086) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 129751499767816) (lf 1925315) (lf 1925315))) (node (node (lf 3154239499) (lf 3514795) (lf 3154239499) (lf 3154239499)) (node (lf 91276186993368266130636814) (lf 6641602569237720039448) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107668971721) (lf 9371909854331165917228) (lf 128107668971721) (lf 128107668971721)) (node (lf 1071986469458493610) (lf 6789140486433576091660) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117110136348821) (lf 10200834072) (lf 117110136348821) (lf 117110136348821)) (node (lf 64325255864371) (lf 6420178592157042720796) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311307530437) (lf 116560312827956) (lf 119311307530437) (lf 119311307530437)) (node (lf 1990771) (lf 101165136543766) (lf 1990771) (lf 1990771))) (node (node (lf 1286173) (lf 878307491996762156) (lf 1286173) (lf 1286173)) (node (lf 417835) (lf 131951865233436) (lf 417835) (lf 417835)) (node (lf 15101272279) (lf 9371900862525073948744) (lf 15101272279) (lf 15101272279)) (node (lf 1720444884563640382) (lf 118760544075846) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 9002893914660080746552) (lf 13355786375)) (node (lf 10920940896786848202760) (lf 17046683715) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 8412670170696942895236) (lf 7084333445201925619756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 6789194527430081380360) (lf 15638241477) (lf 15638241477))) (node (node (lf 3288457225) (lf 3260781) (lf 3288457225) (lf 3288457225)) (node (lf 131403384938639) (lf 7895990173451506008088) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027415693) (lf 1080959575597170734) (lf 14027415693) (lf 14027415693)) (node (lf 1957999) (lf 114358739402766) (lf 1957999) (lf 1957999))) (node (node (lf 30238650327059) (lf 711654507528044572) (lf 30238650327059) (lf 30238650327059)) (node (lf 103916265447589) (lf 94568469331996) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254355) (lf 963875879145439286) (lf 65426915254355) (lf 65426915254355)) (node (lf 7852433461) (lf 7674674279463350894614) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606218043535) (lf 954858784151683107) (lf 122606218043535) (lf 122606218043535)) (node (lf 499765) (lf 7379472335485979164702) (lf 499765) (lf 499765)) (node (lf 1810643) (lf 8265105231896812109908) (lf 1810643) (lf 1810643)) (node (lf 3326211) (lf 1998964) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110511187370117) (lf 3293509) (lf 7969885260326791331908) (lf 110511187370117)) (node (lf 59926403964965) (lf 1144031961552699459) (lf 59926403964965) (lf 59926403964965)) (node (lf 40136939708425) (lf 9371756731943835041836) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 7969876220142187741192) (lf 7449927719) (lf 7449927719))) (node (node (lf 10134659219) (lf 3211639) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446959) (lf 963853888912801816) (lf 62126769446959) (lf 62126769446959)) (node (lf 1062970472298741900) (lf 117659421818926) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1144046262788374758) (lf 8560117990604973473806) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 963853893275631750) (lf 1080949679992365084) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 65424767508531) (lf 810733698457960476) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804250415303) (lf 1144030862041055286) (lf 135804250415303) (lf 135804250415303)) (node (lf 13798732086116386390102) (lf 118758262374436) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 3557072901) (lf 1144013269854871604) (lf 3557072901) (lf 3557072901)) (node (lf 4228309039) (lf 9371729702649489375262) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 78074452492296) (lf 14967038111) (lf 14967038111)) (node (lf 3326231) (lf 108862657576996) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597579) (lf 3408169) (lf 114360350015526) (lf 1597579)) (node (lf 127005338427527) (lf 12885450816) (lf 127005338427527) (lf 127005338427527)) (node (lf 106115557171377) (lf 7822284265248361283614) (lf 106115557171377) (lf 106115557171377)) (node (lf 942147) (lf 9002686722688942260232) (lf 942147) (lf 942147))) (node (node (lf 3020005381) (lf 3293529) (lf 118761215164496) (lf 3020005381)) (node (lf 8707709976289488486564) (lf 6420178589958019465240) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147973) (lf 9371846803936382615596) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145189) (lf 134149546344456) (lf 16175145189) (lf 16175145189))) (node (node (lf 117108257235091) (lf 3506559) (lf 117108257235091) (lf 117108257235091)) (node (lf 131954281685164) (lf 131951596797976) (lf 131954281685164) (lf 131954281685164)) (node (lf 8929188018558074372242) (lf 1144013269854765108) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192074417) (lf 96766955749396) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 101715094462601) (lf 963877533244899358) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543157) (lf 8265006121918684200988) (lf 4362543157) (lf 4362543157)) (node (lf 53332287332377) (lf 9371900858127027437632) (lf 53332287332377) (lf 53332287332377)) (node (lf 135256306680024) (lf 118759604551736) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 13221666949) (lf 3277107) (lf 8560181059691454447664) (lf 13221666949)) (node (lf 3825606693) (lf 14227767331) (lf 3825606693) (lf 3825606693)) (node (lf 11953940565910847266882) (lf 7896161313535881281566) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1876069) (lf 6493992579054663139336) (lf 1876069) (lf 1876069))) (node (node (lf 25840603750407) (lf 3228003) (lf 25840603750407) (lf 25840603750407)) (node (lf 91277957943850287122137102) (lf 94568200896536) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7969930299079227113608) (lf 810743594062610478) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7584194661) (lf 7674674273965792755724) (lf 7584194661) (lf 7584194661))) (node (node (lf 7822230220957885309074) (lf 963853888912908312) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339638464533) (lf 7379409283991684235292) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237781) (lf 139650057355316) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577896691) (lf 127553416003606) (lf 16577896691) (lf 16577896691))) (node (node (lf 1279055281468375052) (lf 954857684640227372) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1548459) (lf 8855392004271011168284) (lf 1548459) (lf 1548459)) (node (lf 14564384921) (lf 9371954905720602493000) (lf 14564384921) (lf 14564384921)) (node (lf 140204243271902) (lf 1622086) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 11208417415) (lf 3522875) (lf 9002902921859335503928) (lf 11208417415)) (node (lf 3154468875) (lf 963886881576763476) (lf 3154468875) (lf 3154468875)) (node (lf 127008023060679) (lf 7895990184446622285868) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 7969786148149640167432) (lf 15906676901) (lf 15906676901))) (node (node (lf 5435924489) (lf 3211631) (lf 5435924489) (lf 5435924489)) (node (lf 8781442908838841073806) (lf 810731499434704920) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15906513093) (lf 7822284274044454305838) (lf 15906513093) (lf 15906513093)) (node (lf 69826572574767) (lf 130851414065166) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84022336846697872777953286) (lf 878300893853155356) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702591025301) (lf 8855211860285916020764) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254295) (lf 13422362678) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443547861) (lf 7674728322658879438870) (lf 16443547861) (lf 16443547861))) (node (node (lf 122058542669966) (lf 1144021519413788718) (lf 122058542669966) (lf 122058542669966)) (node (lf 12953559221) (lf 8264916051025648255006) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 9371954912317672259668) (lf 1728715) (lf 1728715)) (node (lf 3514795) (lf 8560036937906308562980) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900803497552822404) (lf 3457353) (lf 9076734940747651481668) (lf 900803497552822404)) (node (lf 59926672416781) (lf 1144037459110920227) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333745223) (lf 954857684640120876) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 7674737322161552801800) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161207443) (lf 3342711) (lf 14161207443) (lf 14161207443)) (node (lf 7583703085) (lf 7379562404179991855128) (lf 7583703085) (lf 7583703085)) (node (lf 7583965257) (lf 7896161322331974303790) (lf 7583965257) (lf 7583965257)) (node (lf 1144045712696983726) (lf 118756785979406) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13745439023113) (lf 878300893987373086) (lf 13745439023113) (lf 13745439023113)) (node (lf 30239992635415) (lf 7822230220953321111580) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 1080987063388209206) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880279) (lf 96768163708966) (lf 16577880279) (lf 16577880279))) (node (node (lf 125905692565637) (lf 109964249595958) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523341871) (lf 98966650126366) (lf 8523341871) (lf 8523341871)) (node (lf 193520556769360) (lf 7674485120582419595272) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490073) (lf 129753378816036) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p39065 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x241444d85aa8ceb1aa436244e989d2136c2f0457b8af6178222ec67508b948763be863ca437127c353521990c223fa90bc905117a188290ac6b10df145de0ce9176a41b10d490652139006203a908c26d078d483601f920ca41f1a04113520d8962115a905c1a901010a5620685f903b90a2e14a828b078d48262ee84ec858b0b14395458b885a193429484428b1316242ed858aa2af018c8ab52078b66481628a8586a40714ac22146fd886a1bf28d6c1a123594806006800902e147fe004817288cb10dc23247f591ca1fd28fec05d08d10dc63c1817486db0dc41de836ca3f7432c0e851f98bc647de2f7860ea277018c89d51f582d217dc2c351f3825617ac2a645778aee11928f8c6210eee22f448288f6a3df0f441ed8c6882f305e4786818d1f3d05e60c581911e2105d60bc801502e947b68f691ef1ef209147d051ef849209447b851ed9c6a38ac1238e24a3d707ac01c8200a3d30fcc8ca51e787460e541cf8aeea3cb47947888f9f03023cf28f2d1e51e1a062478251e5831e060c79b51e381ee04ea8f0c50b23bf172c30a51dd8036029487051db8c2212e430951d9921e20ce4778832a3af097415e42098cca08228eac53d0bc1474e04580b0a3a30eec8e7c5f303bd473607b8172a39703dc0a051c9826e0daa8e3c08b019543fe87f85e0a38b048c8e242298d1608a28c7c403231d185e065826701160a9230ac6170baa185242fc3b910de217a48dc38912362136480884ca38b17ac0e251c38be6183a8e0c08b019146fe0f78267004546f62018420a377005c31e51b98cf21176217845c91eb239447a51b7807e04f28dac1ed0d0e18f22b9c0ff0ae6147a446c901111946ce21a84b3006a115a899c1e3226607e2484c3f108251f6648487d9236322bc3014441885a110243dc90310f546be8d791b11f0a08ac7bc51b1848608dc7b651af9ede3e3c1188f7ea35b014c03d51ab8e8217828d4d1a901c2034c76b51a99d42036c75851a781ee04f28d2c1690bee07828d1c5f9081a1f128cad1950c0546862f4844709dd467e1fc814f03a1467635285070e69466e203877d0f8545e61f89178a3330f448cbc605232b105c8c9c8b5116e21aa8c8c5f12319463e132830f05c1463620387c488571f6c40841458c0614b40dd413f827e00340a2442983d600cc331835d040d020e21583bb08510206041800901011f3e28e8021002a161c2c2868908d11f3600387cf0f9911b6030846ca3171df43e185db0e95462630291878f76461686488aca22b0c3c88a518391621ff648087fc88db10dc2c0868908d9460620587c6844f07b411345438e421bea29dc53b0a861782112c1ed0d0208928bfc5e909e545f63b187a4a2f700fc0a0517987a2105a8bbc0f702ed08860f68220a2eb14542f05173893e45ba46ec90311b921de4558876a2e3128c8b7c67f22d545b607c83c6858f0b1c16083c6913b239444e4467886e119a8b5c43708d1458e342868d05b9455e21b91628fc3205c30287e1117120368ab880ca2d31b5c1705167915a18128b2c2290d0e1a2c3e351638d1a11a28b0c68b044d457e0f68228a2bb03dc0b8515b8a0a183a85dc5e7217545661f4841aa2af245c4565155826a048c0115153823e04bc011515184ca0b8220dc5eb0835453e2f4854aa29b1a248a5c43708d9452644a8604a28f10dc346846ca28b07b43468228a287179428284eea2830f84212513f8a2a15423f9c8e50fe5235647d88d4a27b179427748478fc2211a89dc68d044d224648b8890a273200c457482f921620ba44ad0d3115d1f6e3ed8894912f225c45b8850a26f17b489ac3e3038d44ce43b88ab103144c61f0910ea25f169c896c873120a226a85ec5ed217944ae42289011009430e31090c311a144a688f91278d621b52474c8e90e21449642289011219448e13282dca24318bc31a86f6a23f188c31286f6a23b42dc4884915812e1ae488748e9922a245c474511b80da38a2476c13908a6154a3eec7dd11d944661ec90eea22f4324483511587c21082862c3a72189444e05581c6a22307bc0f883c6a21f0994151481b9036240c438510d861a0c0464e510b877e0b92884c3bf05b9441e028807d0016032286ec3ef21b944168758414a2071f743f580ea904b2194401c90b10051fb687584128fbf1f7c3f647cb8f9620941315101818a077a87fc0ff03b9210e4858842a1fb10e421d85e08ad314442b450fb815a07ec15250f9869a43b287bc30d082d43d6082874d0a9943ce21b868500c211a2878c6c1050d43be36087aea1db09941f283c6a1d7434c43250e987ce439e09481c4a1cb0f94871c31d054543860e381c307ce050286fc2bd076e0e2286ec32307111bf633084568df71bec31686fc819f02f476740cd819a004c06750db9242104c436c7e110d922ee3e588bb0c41247648e883d91de20f241bc917106d436607b8022a1af14542a650d58e2223ae3d788eb21a7242c48450d183a6433e43190cd922e2032865c91f102b22dc40a50c9922e2452863c097054543161ef8420a187240c45d50c1882e42fe48a891710c542f605790bb87d2071a85cc3f1079e0bac20b80a110d606f485bc7df101142d605081bd01d61fa6401890b0fd1106e09581c48833106c1d88418a1670f3c0dd50b187e60742857c4cd09d942b61cd83ef0831) (q (ReplayFast.packedGroup 6 0x23a647487baa2431a0c890531d87fe10045f5531b88021ee486581d2a6331a2423253178d720a8a98ac10f03754496892834aa62710841e1829ea623025c0df530f8be24bda986c13703894c2e1d48082a613216448f53078bde16dc30853058806109a981c40305c14c0608292ff8bce498297ec7730f714bee1918854a5a317bc96852f9822e06fa97bc5c30bc61842968c5ad0c21447e88f92d0a5eb1a0411152f383261fee40187faa5e300f410052ef8cb2080a976c5e722694bae10182010c4600248af52e98bce071a973c06108cd4b963f58812a5c71964889c033040912a62549112a1b3016486c52e181f20cba96fc05b11f94b762f887c2a5b7017492244438a5e110a96cc855105a0a1a911c62f24454b5e38e86a6a5ab00e410252d38cc6080a968c67b0d4d486e32b921a8aeb19942ba52cf8bee077a3a1c743065d4b360048204a59700f43318365040d15964498564a5931894963c26f078d4b1635a826ea5870b2418c435d86ba081a2bac04108ad15be2ba856f0bc1475601f91d4a2e7018c8b952c180c245ba328c65108814ade33f92b6a57f1ca495ec4ad0d4d4aee26686b6a57319fc35352b7894646e295ac289078d4ace3318206a56349ec03e52af8baa161a956c3e5221d4aae0b28102a553196410252a78bb6183a952c05300f14a8e3b1854ea543066c03c529fa22e1eea94ec665040d4a6e1e182a2a53312ec39486a6a52f00d4257807ca52b1994102529385220812948c053033e01e2947c03304014a3602a8078a517015c254807ca277015c89d5289806a12d403e528782524a161f38f4b8bda071227bc2cf019513c627885d909ed3d26368872e91fb0b5c47e453f9e9215747a545398a7e14e20afc0f10302057a413c833104d4a0e301928190ae22ba93fc26d0c7949f62af877aa4f7173c03c4ff58a023732046c6b5011a09ba7a3cff51e8d49e62028426a4ef1d8c2a4527580ae01e2939c14f1ad54486890878aa4e3200c859526f90b620022d5c5ab10dd49b6342914a809b21c443d804ca4d71034934c5f903bd44b6896843ea4cf1794276464d824a040a221c64d088549969328c2d029e3582932c15502a23032931c5dd0c2549861f181c49ff310140ec4f4b8ac63fe27a4cf490ab63d2a92fc32b0205497602a807ca4b717b40e152598bd2495e2a592558bbe13ba480c05512013fd62ae855f1fe9233e3eb88cea45717cc0ed52038aba36e28eac5470df9459602b8466a227015c47251018bf20782878c4cf01294376029807ca16b1ea439f87a6922f179c0e1490b8be2179430949038bb61532480c2cb11fb1a1c8af48fb8fe6001a477c8e10dcd23b6346846a91cb19fc23548c5a1fa4752461c3d9216923060f69164917f0f6c87848b7805e01e245ac05100f122ae383922a915317a447648a78bda444a0fcc1e303f110fe216843e888b10b422248a58726437210ec1e50439228e204910090df122c901485390de214a40bc86f102d202e437880a8fdf21bc3f74859916e2162430c8b711691ffe45b87fe8fa721843e947d790c21f5a415c8ab10551f5645587d4913f22ac44f47e591561f9243fc8ef10fd208e47788228fd723bc3f5484592022112410c9011041215e48588568fe3242c3f8485b922e216a07ac91701e9013e48b804e9093245c424432991ca0ca2450c8e511f9132e47d84ca8fc723ec3f1488791f6221a41fc903107d1f2648187c88c432314310488591861882441c8c10c41220645f86208ba722a42e9485d914a174a42dc8a10ba5216645385d290af228c2e944cb9106132a41fc881099520ae44284ca877321741dc482990b20ee2413c85b07711fc642b83b8865320fc19442639052098a3f1c82704c51f4e415826281eb1fc407a404f8fc6013a003c7d3000d1f463e880068f931f2400347d58faa001a3ebc7d7000d117634284648093012422e51fd8bce470a8fcc5ad23f146e621b91fc841307ac1044573887615ca026c04d23714456201911484df07bc137422383da088a103c1eb040d080e0f58202840b07ac102446b886e11aa197c1f1065d147e21d851e840307ac100525387ba1eb2928c05f22c148c63449230a49f017c907514580c64512926c16300450a9e39f878a85430a841df82a6a497015c8a552498e061a5a901c02b2405491e00d80b0a48b1a148b5480990120ee445b885ca48700d425991aca48305dc00d80caa47f17d48c0523d8126032a90cc6830d6218f23fbd2190fed48ee03c800b019548e60f6868b044547762f691dca2c307b48b045778d1215da445c90b1115480e2168645240548de4128410a3ab46ac2f080ff0a3d451e03191468a8b15148ea4443885a110a114c05f03da08a291ac08f0bc148ce02e914a8af715fc2bd45398a721782918c43700c2160423549058d5222f6373862111be241445e522f8bd21532916c67f08d310dc02b846891c723f447288e2800719cc354877b11ee23fc4828861117a1fdc310800302c1234e48288d291c323ec470522b84fe192c33a520d8cae4832914c5f10c2548362a0920c90ab245c42a83b8a44f101c213522590c21fda911c6350df144ee21b867f095211a22a9c1ed2275153e2a785d70aa5115e21a8456a44317ac0e1521f8c4a1be2439c5df0bba160a1acc359069e0f1a2d5c8730a56) (ReplayFast.packedGroup 6 0xc341808cb8a993513ca1c91a2a98f111c2e3854ea9830d341e354bba9765302a62c5f9081a1f1aa60c307063e53046e854c38eb223d444154c1994a1b047c854bf826e0722a5dc3070722106443288032952102ca5d826508160f94876834d054a025ca248bb4a97b1bd431e54bb84ca0f9405790ed069a0a92a5cc2f522f151be2f5946ea96f09a495d54b58f521e8c3519100a96704143a694918b8a5242a58c3ef220952be4368414a7a7171c9e954ad87e6074aa55c3e9015e0a8aa54c31d1f2d529e05981dea94b053c0e654a38de64aeaa50c6f106221cb2949c0392525527e1f3930ca93b05740e8549b8bbe13b2a4cc3e5026e02bc0e454978262153aa4ac8a30045524e2248666a923111c2a7548fa23244749f5548d874a1062a45c6c11fa552261e282a4a90f0d4c15254858e9e485aa41c2a1054a099418e548187ce0712a3fc3e5062207f4132829ea8fb1bac377863ca7f317b49fc510988064422a3dc3d1282523f602f88fc8b57122c2d551dd801647729b0c3ff26c149263359248a7db14549f6533387ce4cca98ac3d526294afe32b92bea8f303f40bb432983d20ca2131c1e704c51f4e0f387d28f97079c3e547e383ce1f8a265c431099520ae218882a907f10c441f52fd87f64bf2a24c3dd0379486e02b94488ca300b432844438cfe486a015c02b08854e560ce9394a61b17ac9864577886e15daa3bc405239d51d61f1841aa52b010494a48ed80c623b2104c04104114866203918d24321f0aa38c401219a4324a385473880a5002a38d46b03a21da40a38586a8df07140e3808b22a951b609a81c8a8d710043dc539b87ba200c86981bb2736494aa34c11128cf0f740dd41b98bbe025c2a88105037118362f285090c1951961e68301082119862f68660a8c7433486481d106fa1ee2a30c6f12345517e1cc8418a8bb074c97280ec91f7021401288faa8b705440e854598b32181aa2bc3051185442618991090845463e3029189115a1b5c866918f0166074aa2ac60328a746143dc54518b2215a2a27c5f9081a1f0a9a8c76326a151368c98604a8971e0c3d1521d88161bc43e051018f024872273c40d0bf2468c3e186ed243913662069100871b136427385e087170e341d9838aa8931294a1952498c824922916c4b52459511e02980f7033605daa22c05902f5507e329941ea887016c8e051bb803246eaa20d1490f5d50fe1d58174853700e414d543d91ea1d6214dc65f05360812a1dc78f0b0d4ae63928653257150e634186f8a86f18b436a543585264e7a1aec66306b950ce017807ca8630b3c066542f87ba1ebaa16d0cf082950ae2e5860ca85321942085427906621a247dc8fb023150963c18582a847004431e51e3807e478a8dac6b12369508621a84370985507e39186a6888344cc220541d8eba0daa46cc8d910ee1102a0dc3f30829506609b812b075d505e36386cd0c79505632e865b0a91504e88287aea8232134433540f8d661782a06c5eb01261782951c1392545502e0b6816f0045502628a85af0a95501e21a843909d9501617e806d01dd500e2fb816903b550062fb816903b94ffe9f591390c054ff69f593fba27218123f7c7ef11714fe60e491d509e14fde34d845f0979198633091d508ae4fd605581c8a7e7177c2ee8586a7e3074c9f7c80d0c054fb62d993d2a7d70f6405081bca7d3143427853e7a0fa3a3423b908c8ae315c42f053e58a22165429953e38b7e06d29f0c12906d94f7e34887a4a7bb196c36a86350ecd4f6e20582e38f0617d43e142df85c60f0c16f53d9825648829d0c3e727414f5e37893caa7ab4d643d753d38256152a9e8c16b03654f3e43685d2a79b17c49e5c40b0f894f262f390e8a78f42fc3dc53c5880e4eaa420c84910814f0e2f78610a78320dc15b53bf86ce1d8496a53bd8eae0d2a9ddc40708414ee608d851d02054ede2018318a76b17949a753b3806201f29d8c403275f0eb49c153ad85ce4c929c8c4010ee64e429d5c3df074e10929b8c05b044124369b8890ca75310043dd53a7908a0d229d2c40708494e8e04b8282a74304a40e0539f8cbe08129cec78b0f4d4e6e082932ea5b3097496c539981f64e5e3a2851ea72b017c8ae53938e8e4b829c8c15d0f7a432c0ea5169816645a29c7c855105a0a129c6c3a908494e2e02f8220a09b3f9c82693898cbe080a9c3c84d10514e1610682b69217142448552d18bc64b429c1c3e308494e062018313084d4dfe42a8840a6fb09741778286a6f7211441853798eae44929bbc3b306954dd62e68614a6e717bc3095371911a14ca9b7c7d511091b2636786c90c794db63a69252a6d70fd43dc5369873e24229b3c3d70eae1eb29b2c315244d4d8e1cf830908254d8636f87baa6bf1774279535da1d61eb29adc65d08ad4d6642c8910a6af1fb43d65355a1d61eba9a9c89707114d46098854ca69f17c4308534d864644961eb91250f594d2e4268810a6931a1c11153478de2102c16e805b05c1183e2f8860ea68b14640815343845e402a9a0c80b111d4cfe1d68420a67b101c99dc3e126730eb4212533787ba4cd635c87aea66704a41b5530587c20c3c98253318a2a1612997c74d06d54cb61068386a6570c5499253298bde16e4308532782620daa474c6df11d14c961d68082a647244443085fea6430d6c98fc03d040d))) (q (ReplayFast.packedGroup 6 0xf4418e93352a950dce1b989c5819a53947714373a9de2714a8395990dae17e4206957d1ada33e41e8959d194a2004401825d106e215443282b906e61042acac865100656724e2c9c52b295076196941c938b2714acc55a9881a02cc93455a783fa1d841b653a383e64e8c0e45103a206204aad2c3170e61568e06683171d9d56865ef93eb168d567e63093eb16e155e6abc8c82a68b058c9a2559d994a566e9f58bb4ab33468cacad4e52b29565e86781d0aae7212441b820d073255caacad5951ad943760da90dd035d565606683991da1564e3a695918b6614548f948db8d5a1f4c46d86c4ab1f2194431939b2b1b0c8442a558b865643b2ac4c3dd14da06ea1c7c2b7076e0e3aac3c6a30ec21e92a9fc0c52a7d56160fd812d06d94fd609993f4ab0702f41fe81d2aaff3b449b88f80a96b08347c04a6da23a494a4b9c6e51a76374ca5a8a6d2aee25ccabf55819066201aabfd4e52afe1a942e787a70f02088c0668ecd04763b6aabfc0cd29ca3b42abed575274155e69f58b92aae74cb41db82b6aa3b1d34a8e556d8a0e3d22a7bd1a3138b10342fc956d2ae525ce20683d10d4a173c8c591a30f521ba4376874d0ec253dc1f283e7138a25cc9f5880b12261ec435c8317233925ce8d186e912ea25cc27354f7a3461bb43b086e929ed55de5368dd30dca52d4abb94e5019a1a9476d8ed12af23b843d385bb02ea3b141be957b874a2be2abcc781044608ec76655779ba629b4a70557583be022ca1855738dda1ba41f2840d0bf2077ca1894f7011655c61f286cf03fa0a929e0c3f122f209749e08862aa335464407556f878e55b60ef956b812250c2ab4c1210266008aa99c3112a65559e4128416aacb433c20b54f3888e13c28e4c3e7239129b6a5a8dd30de2102c1e886e51a761a94a30918b247e4874a7f94f305ce559420b8863219a29b42e787a90e9a1eac35c950aaacb0b9ca3094ff07a2244c436954d082129b63c094ff0d4a29b4283872b0d8e1b34a0b91bb086a004421b88c6aac748743c086f108165586132950eaabf0fc41f98bf2aabb05dc0ee555b899e50c2460c8c100b649a2aacc3d12a6a4cccaabd5291725555617a830d1a1954ae1cc8410a43f188c90f54b5a96a54aaaa9d2df1182017c0f0554b8546025ca2494ab1726552c5b85551812e5122aa7c05f22bd54ae18e952aaa9b0e646b6554b841a0e6480255499faa3f3c3818fd2a96b374c69d86e5296929b64d18a6d28b6250aaa3c449249555169cd8bb4a4ff0f141df927eaa8703241725541878a0efc1b4553f8186008aa9ec1dd21fe05daa9dcaf91af2054460a54b5a96a532ca665539865a1d2aa96c36906d6271e01e8204938b27144e3863c94fb320c1cd8ac494f329e453e863ca3170cb43ae918aa96b54b4a5a55378b9e1e92a9ac74d0f5952d61f2840b0f82444452794b50d961b4c88054b5949e0f9420591110f820994a5194b5220148fe3c1923ea96b07f4312862b0c521a8c3b094b50cce12cc8f6553384ca0f9489182e1255a0a7c0f6808b00b607ec11390ed0c6254c61958022aa5f0e64508552daa5a1b4c0fe86a30ec2524aa96c6f30dea102ca8b9527142154ae1838f96aa530e64819552787323e9aa92cfcf048e3df2a91c7610f41545e1f290ed22220cb431e54f1949e18f2372c6e51b25526e2f48447293615221bfc2b706fe0732a73c3db27d644743d754bba1a61ec2372cdd31a7652ec37294f12a2e0c5ca7355218bda0722a8fc8652a33200c9f554e7aa2e541ca7355178de21b1c366850729e61c949e5921d0bea0eac3be87810f2a46eca8c80792a2d53ce28386f129e5504e1e894ff2825547609894c6a61b17b41f3930d114e071445191dd2a3704840115519a496002401a9517a29613123efc7df10d5543e16e950105c153c66e98d3b29761b94a78950f062d545626684cf04dd544e13582e4aa233b3476582311db5543e378950ca4ff444493f83c6aa1b1a94a85c5070e55542654b919f168d53fe1f983ef182953c66e98d3b29fe53c2a83c2f506023182a82c039255153be1f894eea9cf0eaca7354ff9ba634eca7f94baaa07016c8b0550180b6089aa7fc6f10d4a1cb2a7ec825083153ee67182f31d9e338c6ac9371041a0bcc7bf51c1841a3b32372cd930dca470438d82930e4a0c448d180cd29ca53e67658edb049208c46fb94d91d9946a68d48ead1f16035476754f38d4a1ccaa77c3ef19a94706a7983ab234643e4a7791518816454287cc0cd0816099487c9347238153de2fc840d03be50c4888801f012218f4a7ac32d078d53ce37894f1875653be18394e6a9db10d421b84bca9cf5384a7354eb817a074aa74c2690c79539e0668ecf29cb33e405e8c38a94350b48cf543183ba077c02c80ca918f01e426046e58e0211bc35283071f2e50c47e98fcf1faa19ac92486a9118e237437254318d4a52841d5872126923f147e78f8729c250c41188ee31efa03541488eb4a9c7433c20852b587ca0d3495a54e18bf24906206944f03ba077c3c180592481537e00d8176a9bb1d1431e54db80a21362a5dd4bb1b25492e263924b0979536602a8220a9af1fac41180ef04b2025c0f982a4a977535ca5d50f984ca0f9487c829ca9af1ae41e88307072253569aa8418a9a7434c3d754d186363e5aa67c44709d9533618f8f96a997) (q (ReplayFast.packedGroup 6 0x5a40d755378d8e4aeaa99c76302620db2a94c6830f1552261f2948906cd460637a918089cf468c37484e6aa4334041068d72918310342fc88c0a9f353e497a8ecca9df0f0c15240478756011aa4ac5d70b094f8e1888f9686e70c441b95347881a17e4abe50f980a201640d643738de20dcc87c915086e7102418882650de24d1ca6291612245011e943804706e6532c1e8949527c60fbca905495808e32929f1cd7f291e2e4a99ad4af12410dce9438372a4d3154c2c44dbf82d611842c44373808e0dcc1838dbea2d315d4873c5d70bbe13d26dfc3f52a9525ce4018301141d0dce023897306e5283e432841692e70c1c4b98d8121862094a2f4973860e0f44a3094ff2a411f960f8953081830fbc91b40878622512404b86d12559011e4ee830712e60fd41e8841710ca200c43190c9219a021c1f2827106e60aa40238fa7073235fc5c98c151416283cac794490376074c9d480250132074405c86d904c603c43ea404787a20fd420b886507ca55141e883f5082e219486995352b0a21a4411880304ca0f9413882a903e20cac5da958f28921ebc356809701321ae4152826303e61f9452781cb055254fcaa68ef901a203040238252810f0c1c0434db987ea36e2506d3a922d2074a043c3730e0225cc1fa82a9010e0f441fa841710ca434c506812910c6432418895a71b7e55641e083e521da444419690e70dae51f49d489a6a1cf4cd4a994dbf87ca10249d090e71f12028c05485d52a5e562c8889494941b0c44aab497386e64f8c5068de9061a0cc44b98dbf09fe09941f28d810d2a01c41e8945f0732219443494d721a64cd2506c3e5141a04a4a5350d5881617e48d182cf03bd28361838a0c9ac74474a244a0da7c60cc44b9837329de0fbc205826507ca0f44a7f8d7f141a28446b191a309fe43b436b86f50de60cb486a863d0d7207f414f82cf24d153be1e8841710ca0dcca77955729e3434c40194490f5e025c35c92aca9df0f4420b886521a6200c43493e3066225cc1b9826507ca29e408281bb17922eac5c9869509fe01c41cc87af0d72535a53cc3d12a6a0f94ad3836b06da07c41968291052629e437a86f329e129e61f283d12a6a0dac0f895a704ca528ca77878122021a9c53c8a372a5e1a547d054efa30214349afc5d526bd4f8e9f18dd2810f0f440438416a7c70dcc4d0c3112ac50dce4d0955506e65342871d0d310060f949cd94490f5e0f148714373934255541e8837307ea105c43290d327c64e847cb82912a6a4f829f1c37307ea2684aaa83d1082e21949f183e527362e4c18e9528a7c70f441fa841710ca434c40183e5078a2ed4a2490e30f5d0dce1b98dd2a6bb4d7420b53df89f203b2997c269078d0dfe866883706fe21524d0d287134253bca83954aa18732ec9f58bca8fbf1f7c07649a1934227749974db9920e244c686d463295d277609483e5294d276e08281ba9343276ca77837307a20bd48bc886310ca21a4864884921a6208c4d089dd017a313c60a92fd0732083462387ad0e9a4ccc9f0832103e64cb412a85bf0ed24f7a4eec3d105ea45e443290d31342218c86689db29de0dcc3d6874d27c2374c68681f30e9a0bd48bc88691046218c86494ef2ae61da44d28db90b7e1e8a4d2c6a52a6d268617a917910ca434c43190c913b60f9413894ef0e020dcc1e889dd017a50744d089a5189e3054ac792530f5e098415886490f6e1b143b687712185277617a917910ca200c43190cd07a2277408281bb03a62d1a4eec2f522f2219486983d110c643343d6874d2b0a21a4411836d1ba607cc4ee8d0d83a630524eed0c905ea27746dc85bf21b9277635285cf2b321e924edc3e527c602cc68689db13ba4cbc9d090e7014602a42ea81db249b059c926532fa9de1c041e895b09a1b4f8c05983e507a20bd48bc886521a6343409490e70baa077c3d683c1265d343617a917910ca200c43190c927c602cc1b983d11a1a04140dd8bcb17264bf4a018bc2a7c753bc1b995af02524e8404b95b31a1e335418383d1082e218c43490c90fd64bf40728d0700ce4f8aad9d3a10152028c04b812907a20bd48bc886510d2434c3f587ad01ca1d34033933327c206ac0f8832b0522059c7c4952f004556bea77870107a256bcad8cb71010e236e1838416810f0f9413888652b1e200c869944924a61ebc043864911b556bea77837307a20bd48bc886310ca432440190d31a1a04140dd8bcb17264bf4a9a8bc30b7e55ccad5c7690f45343617a917910d2208c43290d310c643241f2837307a23434a9a958506d60db41e081f32b5656bc6b68db985ea4bf41068db8ab5f46940b485bf2b5b06c4acac05100f936e66dc83992b2956ae17a8d811b7e0e64106959580e2094a686c2f522f22194869886321920f94a7783d1066225cc35285cf2a6a0dac3d283210ed21edc42a82af1ada2124aa6838686e74a1c1b98d0d2b295676360825d05095656a7795552a970f44a90d595082d529e0579520a1c7025c35c90e2a83b2d1c05e8b7094f30f94ad3941d14f134366868373019a5394aaa831d1d9d34362fc840d294e0dccaaa94ef06621ecc4b983d12a96343467784ff082e21a43f5807101d9554eab381baaa970dccaaa91a322f210342fc95530dae53bcaaa886310ca20dc40190d3057a096caa555998ed255caaa5c3e52aaa) (ReplayFast.packedGroup 6 0x58662f484ecac2f13fc077561587ee0ffc6c0561387fa43340e95611a16e247ab07c0871949583617c82ed197129b653693eaac17560414156098b7e1e9aa0ec0bd283a0bb45ef557f9016576a770c3df2bca3b823f4c0a10fd1558e1fe83ff189d3b861ef93a51dc147067258e3d048e3942770c0cd010e5394abf96032382088491c8ed11dc2558ab03c7610c7a4404b02c6ed0f8154de3749536aaff335468783fb17e6567c90981d2aa1354247d0957f047a38aab01d5791b023054b00c80107fe4334a75541da83a02f4ad08bdf07ba201c050825d10660a0aaffd5091c563e0411e8fa0abfb0bcc17e8c60abf7051c0ca55f98fd603baafbc88b0a6557d634587a0a687209420a48e985f20ffc47447fb8ff606627f2c3cf03793f6e183830b1b4938fe71f8fe52686398271fce3f047a09247ed4047808e364aaf9c8d5119557c61e795ef822206eaaf6c2311f0157ae10f82e4a197432c55755e9860e0bcc67155e79cc640341178fe6abb30f941a695d89c7f38fc1188e48a9e30f940fd94f0abcb10142124b2f87821092105c5dd01460252043c08704162cbc2018d92abc7092c1278235202539361198e4cabc303347624b2f810e082c59784071b252cbe0438d9307522cbaae3c51b0efe1d74a9c4f018fc61f42597c08304161014597822326e253643408f00965f082c2028315254a0c54105840507820f947c38b2f041a343a597cf87165e3e9c1bd820d06f208ec11c8fd917e6571c7e78e3b0f1a066c1b555b5841a3e1a710c77302aa38828fdc40123f64ea21bdcf8706f63e9a105c0870416364aa7dc5bf0b1153e623a8e7e84170ea410554139caa398c11b8e9884174454043820b29f20ea4a7d94132b69577e0368e0ea9f7338c61180bd29f5536e02994daaadf025cab755dd85e6083472455db92261ec2aecc28f078d575e0ee805903bd57561f2813301520702ae9c079116e00c40e055d1a1924bf2ae7c5db03b93bc68e381d89bf737ec75180df1de157366fd8def01aa3972a7cc08704160f942108d92a62300bc03d420ba62256d404383a919c6082c110937100be076461180bd256a53e2166c2cd1ca956d698880870752338c6ac820d07562c1c0368e272b6a308cae280bd1d9956d6ad9929100a6002c00695b502ed52662f594989c0337e46fe82471c013c06a728f009dc30df47704f019c063c041288ef8ab8b0144ae28078ab97014403e95c58016031aae0c051238d3d3e5578c47073a05547a74ec9817a05447644b2f965e4a96ae08cd4965f2cbc56c8bf300da0e740a78f371c5648049524b2fab8a0fdc7c0839d165e2abc8658b30ab93147c2f047e9a8921fa407255c788023d6c0e8837b102a247ca3555c5841a5702ae1c40125fa05748fd55c19afe30546c095bf87fa432aaded5bd048a08e47b655bd9c4e56ee1168e24aa13542411d82391c6954267c282511c4d4bce1ee92f303754c469889508ab730d4c1e355b79092200230bd2150c2d56d62fb9430ab67076491dc051247556c62df834eaaf7405472a82451fc155de1238f6caadf42dca24556380b6017c7625509810e364aa7bc05302ed438e1ee90e2a9e300bc14e54d7a69248e43e054bf8bf255baa3fc055044d504e110937100be0762988c3e50849432e36f94eb21964ea23fcc8490ff1021e20780869f2b14b43d64bcb8a52416253dc06d1c752376036820d1cc6536480648cf881243b2464c6cf28fd15a62ca85688f9b053c1c4467191ba2342321c5eb297d0d3e91c91450442017c2c44087a17a021a166ce4704623a62043c307010d041e1f7839b0829021e02380870c8619c47cb88fd1f4e0fd4ad9886910462194869880310c643341e895351fae2c740368e3b069e504c08395091725041e35c8f9700da38ec040846f1f4e09941f294490376041c04b802501320a940f981fb256a094c12c8079059a079434880431faa55249248a7b119d0d3e040846f04e20cc420490ed256a0d3c7be8f170c9e00a40fc881910ee00ac7d98035252222d40ec4671a952190e9f189db010e0e4438083f5008e0f442088f9710c6219486690c921a654d47eb8bcb00da38ec040846f0d4a3f3c32194d91f0e079411886711efa1a5c1ad81fb0522232478b88b5252201e475a8ee31e8a010c02b8025010a3efc078842f0f992f2e56c8af929d64bf41068aaf16523e1c2fb822126e205bc0ed4bab820a4c4253cc2b7076e0e124edc0471f4e23f61d2839915f10dce03680711625021e6e98f9729ee102cac5804711fa0e4420c88651006021c434826507ca0cc41b9957728261ae44ed8a9717562f2427f806f0d2a535a4edc40b04ca0f94a248097256a0a921b9c40b0bf2228c0ee81df02ee0b3c91f408786e6021c5e548fd9ba653dc205958b2ac6011c19888fd29fe56cc432957713b62a5c5d595b100de020471549db87a2434c40194f1079e011c198957713b629e247ec40b0bf2228c0ee81df02ee48fc3c188fd059e3e547bf8f8906f655eaab1d4f70622558c6e954f7a9ee52a2ad9c419082e0f3cad8ca9707362e4aad7c32b06d153de6e994f71389437e2fc91a3289e07740ef86d70ed2051c05990deab330f443d6558f810238eaab9cbdf29d63182aacc5bf0f51555e3b4946a96bb0f3c1e68b5caaab1bec7ea554d841a094aaa5c5bf2a8b)))) (q (q (ReplayFast.packedGroup 6 0x86420481df07ce2504043964d2c7207c4714494394fa0304b2490c52c1e0f6c1c880470432251c4a18af916620fbc20a8863261a43242fb92fd165129f6b268d928183021cb2696492c72583c1ed83911b2629f46c080c1218529f6043964d2c72583c1ed8b2f10ca200cacd4941881225024d3c5e909ea177c2a849a3874a3e9a4a2c03509e12506ae980c500a60762372c12925aa4e82023c04706e75934043831f2995011e6b68047218a527cb26964904320cc44a087b30de20dcc372923f243a02040ba85d10f264c6471a8e2f1c1e38cc23f9202928359241c8964d008e4314043963914fa0f6ca4f83e70e0208644a089a71346313c6118aaf18822cbc036886310ca21a443390c921a61fac3fe85ed25fa1ebc3d681c7038a311c35c874d012e04141ad95c7280a066427c85a1185e1a94a49947d0e552506a4f839104320aa41fc951f28ca218c43290cd2192434c8cf83db128225145918b310f5e1eb4a3593a90d861af43a787711179547e583814f233e20443fe961d020a4a1253ec08714f9011eb2696490722021c0238c831ab255e4a7f8b13904a5192023d6492c9a011c10c8087066258e4a8f87b308161bc41b986e505c61f0404081750f2a1e4c98c8e0f1c6638d4717963508fe2c4aa8fc08714fa0f6ca8f8c4f184656844128b2eaa3f547c1fc964b233d547e1ed8b07152e2cc4a8f8b2e94fb29f45ef564d87525922b25c80f219a200c43193eb152e2e7c1cd946494fb0fe46478a7d158a0f44a505649ac9243147d388fd91fa35641ce8b06ac9308641ef84030849591e1ce8f36a18b4a1c02396470432021c86283132c19591e10c8403008d532ea658f96ac8b176c0f055138c621a0ca898022ac87241c92941f188120f9c16181f1078d1eae13580a521e109de13b87aaac831714286563f8fd65012b1ec76913495836652960d176958eea4e8dcaa997532c64783051b4958e6183963785fa323ab1ac155029e311ab19c6d701660b7a972d2e5039958c63fe8810850f1b04143562f8b5e1454b16c447229d58ae26484f4ac53196c36a41f1865607c49fa941d2a7d57d634c95f4a66b4cd43dd41ef83de07b416e562787ce190c09b92d4ac4b4d2c1c249db86ce276c10256238ee61ef2b10d6110f75587e28a85af2c2717a42238548ac1b523c6e85607aae6017c16d56038bd254221c0c3fb28d60e040e855fd806e00e41b655cd85fa0c2c65c557385c20b6c343c687044d45d62f49174aac71034aba55238012032a1b9c6e506e54b160368ad88123024496242198432021cafe83171f2d546e45b802f002602c275ec06d15f108661d482189bf757346fd80d101b23af2a8ad4db00f54fd62f683e727e929f653e8c8eaa1b0f3420b5507902253963fe8194a977527c1f385ed250e229c8ee951b290150762f690fca3931d8c8e446618ec617ac33052d593b64b541b349db86ce198c1b542198432276c10c8d92a7f34ccca7553dfaa0e50746714661826e542210cc083010e0c6410c83e7274a1982763c39d1d8d4cce40a83b88e7f0da432f952c8cc30864330873f163a4ccc10c83e72bca021c2128bf3078254b460a8623041a0e741118f80a66708641f38425266608641f395e52ac6583c12e8661010e57f41e0836929d607cc40783db105e0a0c9dfc097226d4cce10c86610e7e2c7410c83e700da10941e0836b19aa04140a7919f073a29e640887fd03251cfe99983c12755198610c83e72bca33e43308a79080e4eec888871b29ca1f0439f960f277e269c3639606a77f1ae43a69613120e4efa53cc21907ce579453c8c38a77f0f6c3d84a7984320f9caf2874d19f2198435c960f2ac629e2143c3db050e3d3e419890f0f6129e61ed94eb2976203a330c08704320f9c7a780970c8629e420385ed03920d541e3951509e613d4283866094f308641f395e518723d3c53c8cf904ba548c10c93bf012e0f9caf29563017a53ac40987eb107a0af436b950d00da4f7c9fc4a79aa46086467c93bf07ce5794ab1808704320f9caf2957310222134409883d17be02f4641814f041a0e7453c552385e633e29dfc087277e2c727a7c08305ce021c10c93bf19f20f9caf2960301060b9c0438219277e33e41f395e5080e0b8ca728b1d2a46535c0ba8c15041a3d3aa91d5232b05580eab18b1d187202f4a9194eaab3f01b4072552380da548a9dfc3e702524e849d583c1277d548e97280e4a83b0bd41768c8ea6df56041434219976a086467c90b92c1d2cbe1fa841684332cbc6c942178432085c9b74b5d84ba0a0a597d523165e50741ef8b5d2c1e097405083d9010e58349f58801100e20cc14188bf03e635fc1b483f72b1954262d890d6a83b0f7c597941d080a108c1738b5d07ba583c050825d27d620044038833050607cc1b4832110aa0fdc6b6541d87be2d7404384250782101cb01836906d654b410681f3007a188c34f941d0446542445a8ecc965f0f7c59780872b3e20143fe8ad907be2d741b58105084a101466a8bf3029e58761ce806d0325548e6c993c52a4555662e786a50f51548e1ef8b5d010e10941e083692a5a189c31186592a4655643c54ee18e3e1ea25aed61d1dc2021c5cf950716ba2dc41f88b9f082e2194a9ad0d32a695876043874d1dc229b46478c61079e541c1f8841721d6494ab0dc40503bd) (q (ReplayFast.packedGroup 6 0x774aeb926b234651b41e380910516070417191768fa758343e98fdb9fb63e5aa91c00b2a4558c60cf81dcac1b1f4cb0686932c47101cb3a55b38016002406454ddaa3e53daa66c03300f152a600d8015018d508e87e94dd0bc13bae8dd801f018d380670082511dd53bde7728ef7049238025a3d0d5063927161ae866328451f4ea548693138a0c7486a839108160b8cb0682a905ce011c1388d6d1b265a8ca7f841110c62194866880321a6566c6e8963b0fa62d1aa54c9c5008e55e47d349c5ac1a0c3c4e286932c1a0c3ca5483ad29c152a6349960d07c24e92a53c4c30a194d2e9a58ca4a8db03f4993534b83ea34ea993c747065d4be686a9324a58b0c8c1fc934aa54b435418c50dbac7e201a862c3d525f137a611094d900be06aa6eec1f51c8d369618c96a69aff17b409396b49793436c97e4b3187a20e4c9b390eb1211292e3b193269237057448d4335ace20cd40df41cd87d2529a0c9c1932c620732349c6931ba521e61f08403061e599a349c0471a7632e485e86928fc74d9c6e247d3ac9a594c3d787ad289206ec7be86bf0d760cf404c809d10aa1f4c43c8445253a3eca349cbc9218a0aa45988fdb197209c402395791ada59246c983fb06460f2c20b886310ca21a45da8a4b149a434c41181bb28921ebc3d688550216045404c86bf0d761d443f1869297932cc47ed8da517920fd41e584172cfe44744328ddd1006434c2f481bb0f5a04143a695091bd235fa862cb311fb652a2806c23d20193af62f583e9015251b2598ccb907c22cc498283ad084a3e9c202839525492cc665c9305299a374465c83e11d7a431471d95d329b24a94b3980531f0e2cc47a2820d029e2fca862d0c52b7e4b1275ec3e11d7a588aa66ccb9260a3744a668ebd19f24a9471d9521841a53647c354cd9ba232e41f08405084a3af471d94d91f0e5484a664ebda58a3af436f820d1faa4d247c3552181025364ad98f8700a64a44006844b006244740bb95210bd25022b11c4051c76574c02995b2abb70fecb1155cd817a5172a75c3ff29d553365b8820d17252ef60878bbca96b0e54a5a548b8bee481265cccb92b9a103ca6653bfa5a64e248f5820925e2269a65cccb92b354ede0fa8f7ca09b4edc2124cb9ab9a011c65c93bf063e369464781f50d8241329dfcca5008e07d49df96ba84eb0f4c13a83410666576a65ccca5197207d40238f7d2712522a65cc047179232e405081f52d773ad48f58f7c94f329e40e856b983ea3dba895c32322555ade159900cad6b02ac0e156b387a21ebab56c77f2d595ac63bf851b0b055abe3bf87850d915ab63c29416aab71774aad53e582264f923e6c811109a1f32b55c3f908023602b54c25d07a61fc2b53c3e324f152ae36894aa8f9b0c8c1cb87cca19704141a54b319662432c56c559d84ba0f6c41787f106665672b52c3a129fa4c52b1ad6351639504619183ef2c9650441c356a387960f3c5c156a18726538ab4fd22f0bbe5a5ab29d65303755a762669438acab0e4cb2a56978bd213d4b4b84f2acb31d7cb2c512b87aa44acb26569ba426560a00ec01d002e031ab4cc01b002a032ab3bc7832ced5a5e223850cad2b0e5c1c456938d720a8297dc3f725f55a461ea810f2c1e4c52b47c0ad05395a363a4851d065d5a2e16a8414ad131004a50434986460d2299ac3f526693abe7578f9d01c23e22153c7a7054e1ea2b43d67f0f755a162868fc4941b43348648a0cacb706ec92981052cb52ef60898bbcad07494c3b4965ca23b593488e9366acff0f74b3f568187424d0c98a567f92322484b3ec2d5295d4cfe202933ea257045c895567b81960782b3cc155123559de2d89204aceb0f842134de99bd24bf46f153a787de0fd46c04829a74e20a2413c3bf14f90cd619f8335104e0a0ab38c3d32ce159ceb0a8cd507f6343a19cc3390505596e3a69508a9cb539440242d587ba596a048c2d5012159c6400880710aa20cc1db83330505246e1fd877312364bf2b37c10b022a1f5aaedc85f2bb559b614f966b807259a632c8206accf099448a8919101e283215fc2fd0fd10aee15f83b5057559968669582acc711444d356618e0a1ebaa79c50729e53bae1228eeaacbf58b42ef91a0acbb1d343d1565b9006434c0dd834324a559662288666acab595445253bd822e4ef2b2bc75f0eb61bcab2ad4110821594e1a29252aca31d7c3d4564f8e3e468ab26c3d5022e06ea349c8810fa21a4c10a806b04ad4de608b9378ac970fbc20a491587ba200c8698914941b1004506413b806204eaa4ec3f929392456a2489150f5d592640188650832364ab1cc67d0f1558764d3929d80824a72b07c805108a0d1a9a5c15d07124d2c0e855ed862646f2ad0c8451021566e0238d3aaaff01440655579aaf2346c1cf8d58aaf30e541cc8d26a25744ac1a5551f801a005403c54cb8ebe18f2a5ec3dd2afe5122a49c2a3053e00e49595465abda3e82a31c43b086a1522a21c5dd03bd480e06c8e288de71bcca5e50c580da2aba861c009027930be8d389da96530dac01e836894fb0b84a2182dc9287007c00880b086e710040e842198802518a0f8c02f24b9021e20081d2808f0dcc10c804728c2021a060c4530272453a043cdd3128629f406090c51ada583c1ed80872c9a58e459788632192011c97e81f10bee372a0f8c06d008e) (ReplayFast.packedGroup 6 0x5c5c30b97230a02327c64c8591192e51d49f48b55012e0f749fd81bc993f1da43c18c7b2e52327ab91c6c10c2e1da427d85970b3a5c8cb928cab0f0631fc658972987f6514ab92c54f28ea04bc9f4801300f9429e2f48548887f0204853843f2e471b040388e7d1c8e39c474f802d0a520d04b91443f81021b0421f8abca14f02043609313214e5c92b93c50d20495c96586843f80da10fa853c30f0102429c24691339fde091482c443f9cfa391c7388e9f005a14a421f83a32265429e73e8e471ce211cc1168e89228a3952812cf752102429c812802d0a525c8e8998444a04b3dd4853834120cd3ffe8378fff045a4092b90cfff048a41bab8ed06d2e3a3feab8fc6590f261e448368ffb048a08b474a902103e319f432b86530d3e1a8c313879103e213c4b8b850cae3b091474a50c3802a430ab8bc5e5260e5c5a989c3e126255c6e1f084072322108c18786f8ae335c640c8848d20b15c6673e8e7108e6062474492311c455c5e9a7878aae2b020474a571386d24eaab87c5e32e1d5c46983878aae1f15242ed8610ae1b3fdc2398feea1af053c1fc8fe88b5b178c2d690d6ae170eb4aac57098016002403b934aa427519c90981d0acf30c8cb3c570786065432b82c3d107ea181445688af11724324869886d26d61eb420a87690e9a0e443d25703881217e493581dd02c654fab80c3d106061b049aa950c8e231c443ee88b2adff0e4c20956fd88161f02b7dc67f08c95be62e2869d097924369b3875712193bde1ea81ba9c03380477b56f787fe515247bc8f70ef55bd64368418a7a717ac9e941d587f20752b79c3e32bc94d1608f9344a94709b4a51518f8802463a9eac3d127a92c0e5818d870b3e2bfa581c5a30b3a2c0ab78c3fb199541a61e79068a30f461c30156ef87ea0fc41f78cd89d27195c24f84569cef39dc2438e92addb0f6c3d656eb87b206f2b08d61121655ba660592fd184d5b9eb738a350b2228c2a69c3d129a554ce1d59532adcf165c2ce8a5ea0d34d0c0de500f823a41a2726ce4d201e08d47324e4d84963932b72c2331c4d59d605e9674adc70fcca2d54659006512404b83e5218f0a8c1e2939a9be74e6ca2483c5218d035e6fd80d701a6036c6f9502f915e18126f5c0e301c237aa235c06108d5004e0098009016120364068604a027200440190cd115e074c06d86049daf2b242d18c9e9cd7404ca328df701c63b5a72fce6b208e397c128902eadc31d840fe86669d0341dc74056df879e465a740ce771d023a4ab6ec5df0bb21532b6dc3d903755b06b60891ea8a7514c302436987820eec1b456d98c0e464c20c413d81f604f2b6bc4c1086a112431e56d587ea46228dec3df23795b4e1e2950eada30034195812513b5190e1f386428c9b1464326500d80de065a7c7ce29201a3e3a849c575052213c2841d5690389392e3f080869c93392c7245077a0ee420c23b90929d0311d474050778906123c83b5693860e5a4ab67c3d1165d4aae2ba84f0a0d314749555007a00e2d4c17a8b4ca00f0c041768b669cd739ac125824d1d2539ae735824f20d1397672e8239200d5b3632a865906d15b2e32b8456ad932f042cf8a9a9b335b2458185991b315b262cf85911609578e1fa935c912b22543d64df19be2395c0708e689c97578cb648237049a392ab64d5e31ca208cc73655c986560cb4ae4436b87ce1f941b5836903d655a2b63c5ed09d95b161e8941a839f1f840e7464d86561932b5dc65f22254aae19592aaa9834a542a85465a026035c06d8e30a7df51947b840c78016002406353c1860e0bcc66d51c1a98a103491881dc9d630bac9e04ded8722105206cd1c101b23ac40688e3081b3035406c8deca40700cc03e480d901a07428e0ced71d42037c6fb50139d9e480c7c54fe9a7de07427efc0332b290d5e1ab94c09fbb3f7c7f48fdd046209248e04fe99fbe094411d91c09fbb390411e8fdc9fbf3f7c7f4822d048a47027f4d013045e39b27efcfe91fbe08e4721500bace65aea802c1511e790dbe1e283bf06dd3926b6290052016094472456c5ad8a398411d8e56ad8b08f411c9030ad8718bc28f553182d216f42c24c57860e315a888d1112a620f1ab60c8610c09315e17982fd18ad5afe1069010a6bb0f449ae56bd860e0bcc5f456bb97d20ba45ea56b587e65a8e302880d03a55a4e17e8bd4aceb0ff49f8532d87ee4cb2b39c2f105f62f3a3efc7df0831537e00994deace35934909949caccf0054004814283ab05740ea54cb8eb6532ab2ac3f507e6313ab24c3bb0f8558d61749634a88b51140f0563584ba0ae2b06d295271247ac278534b8b92454c0da511787ba200c86994490f5e025cb49428b85165a9a865d1170f5d3cd63a690ca99730c8cb5447d3ac6a32e2349c1f51a4d185e3e9869307c6101c9c687d3217a1a4c3e9861707c6101cb06963f075a0b8c0ba953b26963cd2b1fd1eb25e207029bdd37b068d58ee1f19226ac6b42f43e9553bac6a54ea3e6c3f90f994fb62f593ecac1b1a4c3e98eeb87c64e9200ec01d1dd618f2a22d46d078d3f6ea5494448c2f1f4c30b96a71fb52d1e00d92b48c2f1a4c30b8b46824f02a409381c0a56b10341718176a54b5a64993517787de595230bc693289e468c341840d0bf21f4c1f195e524d6575c86a828b254a4ad430b428ba89e0f8caf2840d0bf2))) (q (ReplayFast.packedGroup 6 0x55ec7448063044d01263c880490a52196433e8d1d1ff5012629486570cb219f40248fef045a51fc80b40498b16194c3608529005a195c32c86a30c7e1e4c3c6867d0f221214239902528fe5c4421f8fe12462015c90d92b7248a012475c8eed1e9a012c800802706f20acc33b844510360872329c6530cb21e4c33e947f1ffd14a643a802c842b56f40f8cf711f0208bc71540499fde400c2948ffa805b162c0f886570ca61964351863f0f261e343c8889d1b0a012401683991a2901263c687930d461964329865703e2162c6c283d10c7e1da41cf804920b241cc8378feb07ea10b43a886bb03c64d8c328886310e2432445d86db0f6d01262c5867d0f1a1e4c35186590ca6195c0f88d850c7e0c241cf903320b241cc8378feb085a1d4435d81e30ca221c443d88bb0092405410a8e450cf10126a80855324723be483082cb009241c233cc22f0cf239c42549060913b3614198863f113a00b41cc83a515e11106869942e805b41648378feb0d8200b4220489d86120db408293e12a66357c1f7889d1ca70f44aa9489d974e0e6444e906c9c8b1e0c6b34dbd8b22180a2d2c3f5278e5b3a2c5c1f10d3e1a8c2d2858b1b160e646b24bcb9006519a2c5c6571f6616943c986590f1a162c1b686a3179636f4239848d0a523fcc7428e45045a154c7294ff3a766015402b9019045a3fca737c5e5260d36f63c986590f2219f42d28ffb2e3a3476116947f20412f2e32c869f03e2162c2d28bcb1a3a54cc1cc8d749a3b196434f81f10b1616945e58399074a2bea5e5cd9d2a662c241ce8d5a8b4b21d43c687930cae1e44351869f03e241b46c585a51b6a22765e5907290eb1e4c35186570f2250ca2d2c7910cae162c951878d0f2619641b681372a661a8c34f906d20b20f441b681050b4a2eb46b2964b104a519a2d2c473091a4184738805700fd162e34f81f10b1634a443a87910f1a195c2d293130d3e1a8c2c58d330f26194c8369059090a11cc246906720c239c490d85e909e9169634f858b03e234a43c887930cae35142d28875179641b22d2c69f0b1607c469485a510eb0e6468e45a58d3e1a8c2c591851a65162e3c8878d0f261a8c32c869f0ca6195c0f88e6f1b160e7c2c58db50eae41ca2c5c39f20e64c4c290839f20da415cb8b8feb03ee162c43a889d1b7a1da4b9085a5204f5b049b54dbd8a9e04146de8599162a04ac5d693fb216536f6b878dbc9cdf1e443c687930d3e194c32b81f1204e5c4c73787930cb2195c3c886a320ae19f4b8c869f03e244ca82bd05906823fba737d133262641b482b8473091a17a4b0c905f1cde486c27a57138f221e4c3518657073e50ce836867d286641628c2c6570f261e3482b87910f2641b4239848d2e25409e3c8878d0f261a8c34f865703e219f48c2971f1b3a1d5c899906d08e6123482f8469204d5c7e3c8878d0f261a7c32b81f10d46461433e839f2e3341b4a19c473091a50cab89c78d0f261a8c33e905f08d239baa19ce7108d241828c2d1851b3a0e7c82c51858eae415c1cf9133872a356a813ce650a5239ba7f6d01b08e6405a70fc1050a9d185e302918528d507c60f887910cfa189c34f86172e3e1674a1941f18f221e343c986a30cb21a7c32b81f10c2e387c0408fed2e261d5c6994fed8f221e343c986a30cb21a7c32b81f10c2e387c04097131a6641cc1ca8d649c3f5c7464f85291fda387c801824520e5387e7238e6f045a394c9288e1f031206cc58a4fed8a5211cc2468e851c8e39bc11691571ca5185e0f886570ca61a7c32c86a30c4e1e4c3c6867d0f22409c30b4c9fa26639f230bd71d193e153c98981052e3254cca3a970f0c2e3fb46998bad07ae06ec40188af2e2e1812b90cdc10f0636eab8bc4f92c313fb6b8c81b324623fb4b8b97209fdb12342409051048a3fb2b90d7211c8e08b47385721aaf639f447684731d115c66b8b97232e322cac2cb9720ae472c546dd85992e435c3c30b57178a2a429aae6c0711d21327e6da80711d2a36d43b497170c2e165c6ec8783193d409e34f86270cfa1e448139433ae2e185a989c5df0bb21522813c1f10ca61a7c32c86a30f261e3404097132866100c9d790271a8a57341879312ab9b2efc65782b503ea028475c50278d4602042fe86570ca61a7c3c68791204e0f84b9254338d46019c34f87932e3650ccae69026a867340c1799432ae375794ae6c08307c20c62813c6a30102195c31387930f1a19f43c8854f025e066c9459027266214542ea8548a86736d46818c4309fa44b61fe95cca04f1094203878a993f36d427e8de12e5235d215ac013286507c63c986590ca60ad4b908e9b03e23ffa21fc02d045a5c6c81388190a5221dc22242b58f2219f43c986270c4a1a7c3c6863f0d46196432986572e3e10fc3608c9f225a185c15a84fb2e4d5c6e0fc822d0682409ab88d70d203608b4830512d8bca5c6cb8842b58f261a8c3c8867d0f1a18fc31386590d3e194c32b971f0d2210fc64f931305ce0c3c0be8769056a5c8c89685291fad44b689685a6ae47195c32c87931fde41641168245202e07c473e42b58c2e164430b85010c0a22b445990cd0fba1c4c36b82b519d61b7cac18db7234630aa15ac6d70c2e181445987eb115e200c45690c90bd2153ca3a854927d204142ed809728ce46340758baf16d20ad43dc4c9f8d82) (q (ReplayFast.packedGroup 6 0x17bc2c25203a0be28b28ddc405259d46161d391bca2e7179c308513388125002882c5d503894076119901ca0bf004400c846f00fa417a877c3e126c942560a78155133d41de83b8481092e123483c50738bea1782830c47308fe39e27dec5f51f79417e82f9061090211cc21a8e2ca0df122c7415061a0be418421b8435091a3ea2830c4371c5d417e21b84351f5a3edc23b8e32901b0fe440650598d4a12f280cc1511e093fbe31f89689fdb3fbc7f686150b9628b27f7c505145a3fb67f684371f7e40642398fef1f9918fe31f9057886e3efc7f6846f0032004423b807d1c75409631f9019886e10d47d984711f7d405e24794f8a02b079c0f487f08f6f0ff43db4fff86224ab27f9c3df11b1251e17b91788c7f18fc4a38a4e9fdf3fcc7e24947928e28b27dec4370876509231fc63f0c0a3fb421a88af1006434c7ff94672892494ca178105012e1d3435c89a7148529ce2f4946294df0414a3349478a0a3ef231fca2d07ba18fc7f78a730b1e16ec2e585cf0b8a29bc4a38a610a2257bc0888805111a14c2539c63f0b1e46c427c8a72a0130f7c2134fef945a18fc27c9009202a3fbc80b88af14e7434ca178435100629cca2450178b1e180a80ac4f91f793fbe53085e91fdd4026516863f0b1e44747ff88af2012180c54050098b9618fa801c3f5082940061d284149f7b17947f7463f89f218fc7f785e5150244747de8a609503011c4f8463f89f210d431f88af1006434ca24942f14e7025c35c84f08c7f13e421a8437097a180c31f86a51f7a24b6496850114e524b62c8850114c918fe27c8437087618fc7f785d50b0613e421a8437097a14043528783150118fe27c863f1f7a290a31fc6030b3e24b41ee880321a618fa496c43708762464800876928d61ee41fd89930bee54c4496500189f210dc21d85830baa3fba7ffc80321a6519c29792529fef1d3408295889fe7182430590fc9fdf10e421a940709de1ae46b1c0971ac650ba7f6c4351f653ef621c8435087617a42a4961909de1d3435c809729793e060cf94f69e9b0f8c9c04f438be6184279dc3db21dd3be618786589d833b0479d855f1f793b062ae855b1e8519462e4854e809b11c402686509d7357cc9244e9f8ec61ea274ec3dd220a50ba74dc4a122c93a1638286749cab014c9504e4d8d4a53b2723d51f028139166d986df1b6123e633d92d691df1dec35488ef11f137d646b87392879347635487030d8915e62bc92e69a2b14142ba4c9f80aa480a46cc3a92bd922ae1f181c086a70d4c970489d8bd249542a8487b859a092411e8f6c90eb180c8c9964a90e30444a7295ee90370f8418a84268f8b1b7c8c447b78a0202f4b5147378da21cc233cc3f3232d19de1ed86c1288119661f08914805b00b433e86a68ca72194435864f9006434c430863f828a494a2c5c40d275515fe0889467227236f2222c4070f8510fe2f9840503b907e60a7919f072e541a014c0290c9e07e21bcc57f26310ace33e83790012089c1598379087e00d43c98041088914a6294858b212a11f484f458b8902124c84845299d2a3a4423c8e88888b55ec11c95ba887f0de4004867d08de1e4421f916b043b0874848907b090a425221fc379009219f423786a705661e44394843f006611142a9863f047e14a2222c379087e012433e846f0d4e1ca4019879100120acc222858b0c7d14a6824904108e640ea222c67d22d510fe33e846f06f200243c885290cb245ac33b4379809219f423786a70f2211141bc843f0e521e3415986530f26196433b85530cf2393481d4679891a408411a90488cef41ec24690948cb3012433e86a70e520acc7448e6322ae5b9221fc43f1cfa3a542428e90887f10fc249848d210110fe8428489213d0de63c8867d0f1a012415984450ca60de474a909522e608e4810437988de01243c8867d0f1a0acc222865306f2124c21f804908ae17a4159865909a619dc12590408cef15ec98c46598496411221fc67d05664afc84891730472407a1bcc04908ae17a433e82b31d1245cc72a8659257e4ae421f83792b7519668b98e55056608cc731465388de1a9c3808529086a115c290865308f2120474f8e9109c2137c95f871d1bea3a6c7318e9d04fe192435486c511ae23d411f8e4703d659a4102833107ca1d64151873729d1194e2948e9508fa427c95f824b209114a62948e9508ee4212294c473090239f2222c791088a14a47e684731f65087610e908508e2427a10ec45908f2087231fd70d1ff5162e116823f1fda4022294c67d08de11a47df444588de14a42c5804908ae19f435382b325164974040901b088a4b8c116863e888b0acc2f4867d0f221b4411682330c7e4104b3492bf0889162e294846f0b160aca31fd22d1fed162e945925d203608b41198ff706f24102294c5290b1611e42708fc48b171e447e6452988de19f43c885291d82565477f80d301aa412495f909e8a5311bc02484570cfa1a9c3c9878d0f2211e492e92890102565400b8fc52532137c38e84d305be14a4098820701060a8462b8f968a5317a491795090bb6145ca1192bb07861f143c5444589e6177c9a8443f809219f4279931922de13343bf91ba86f30a4494a42b38f263e9a013c02711b222aa10ed08108e64242024c02d0cae19643c9867d0f2214a40248c9f2e3a12342398e47045a) (ReplayFast.packedGroup 6 0x1b5c9d48992936f432c9d449698dee1ae4368902512d21c6cb539125136e1eba892c6f7204a25a438d96a70192241c8648a590dae1eec1fa8a20936f0f441ed89b6a1ef0fccb83509588ea3a627dec6370c521b524ecc63f12f126664ec899894cb0fc420b47118e22181a52ac3d904fe06f24ecca650f6e276251ad10303a51bde31b8631146a1bda4a1c6370c5210d44a186d509e129262f5946288430f8c2104a359fda05c452749d587e60f3c87b49ab80f212fa1d8c30d01d905c61d8840d05c60ec420685f902e2008400c955c933f0f448ca498fadc6433ca0d498982a23d12493c9350b3228d21d8c989124e0ec40b88a211276101c1718a490b3227524c4c0c912bb140452a4927924e25724c2c3cf0cf1249e1d8830d09730f4433c43b1819226ac28083b113120c340b88927004200647e29057131e26142c785bb0972181c0b98e3b11723d140c296f4930b05c47de899e876305c40108019080e0b8c0b989270022261484a80792bbd05c60b883b0a0b3101c9d7495d8192295238bc63f12b905c638b89e1081a17e42e780c90bfa143421b843503ba068452a8a2d0a0205c49f38475200b120c73a4a0387de46624f0c791289d1c5e8f98a490192163c4c98a550a022752064c0c923e6278452480c913261c5c2cb84fd13ab180445690cd293a280a38bc3b10b9e28b20b8c437086a41d480b908c819f10e421a871d0e2e5b1a064c0cf20b240144c99059003e00640648171004205cc49d91251d8a02f44ea921d0f2a280c1cd8f36a00b05c482c9004933f249c4cf85991f994016010801902e6264c49d8a490b3240128f9c5bf1f7944965248151127527d620589f49dd7464c20a463b881a0b8a067c63b13c228844c986290022033c18a820506260c5417389d5137602f41fe825d1dd651744098071107a28b415b8507045e3dd2067c01f0032032489289d505e6033a892c6f1243a458416f50598042006400f85f928c2103495a967a93c3007c4f041f9822607e27f1d139262918ee27c863b0c6e18c421b8019002218e421a84fd145a1a9425e927b2dad3f2635288b709813e961ce81f506465a42775c1d3150302f44ea4a738ec61724a4b49e18bf2278252fc1f505f63f8a299d64d268214ca21dc6a5284105c6171840d086e008400c843b0bea1e0c0b8858c946f449448983b3295d285e27a872709dd28162e783b093f34dfc1a349f58de20b824f8c40d2801279e7cd8e2b09063e824f0d46113bf1034a1849cb87a24d5a3f6c3d70fda4d9a4e0c8250375041e1e88106936710149c649afa272181a4bfc3ff230d25c671d822f1f0d256e2808604876325c451083b1125b3fb452743b1876224b420393af075a10941f0895a92db1c848d1495b8c52004419882070c7e3df40fa895a925b480c1d883d7125a18fc4bf8605115e434c9b387ad12da1d34539497f886e10d427c84bd0d4a14044bc49598c7e25ea496c62907620cc490183ad0c7210d421d93d30ece24b453587571f4a0e5450b492d87620eb431480110662480c1038639087610d49e9876712fe25644968757135e3dc40fa90bd138124b690183b1087610d49e983d70f5a2444430892d28e6264a4d7c757072a28124bfcfc91f3e0d047bb49598802256449688ad115e433486490d303a251ac9b3855f14bd2566200843712b2433486481d128d6257e0a387690b112566483936714850ec682f8a2d24aa0ec431f86370c5210e421a895909f225a491896c692b318fc1d88969250e42f44fa867713650ec631f89711fda10dc21a86a5098612f4540806709f228841d6970b12be1d343d395e50ed2181445688af2192434c3d683b10f7225fc4ac495f87c60f7c4af497f875a57b44bf89ca92b3256477589ae92ff02f44bf49cb92ba3bac4ef497f87fa4eb4a2e497587be0ea49d2497192e20f447f6905f087210d421d8a3713e2279c31f89e112be4f4c49688af21a61ebc35c897513ea1b044d985ed015e13d24baca3720be279c7f689f112ea0f4421b84350d4a12f427c830729725c1433c89cb13f251844bf4a61915e434c9b34a3792ea0e7c4ffc307083125d64b88fed20be10d421d886521a63fbc4ba8a3713e24f4c9b38a6092eb3fbc435886110ca434c4f0843b2b321d348f9892d8c0624b4302497193c218fc7f68435249225d44b889ff10ca21ac86988612b32180c3a68591292e25b24ffc3d113fd24b6b738437086a13e482c892ca4930eac924874d00224f8431489dd040949567f68a80a4930f44acc891310da27fe4ff8a118732592a4ffc3ab13fd282618396ce93ff278431f8fed20be18a40088435087627fc508896114124f4c0948a050b22180c45790d32b321d3495149e187a218fc7de9255142e0fd446d905f13fe10ec21a896127a6281443188652492434c9b389e0a4ab3ef41e8863f20be18a4008843508764a8492a8a3d12f64f4c53583992c962194869959926ce1d344fc83ab02524a8e9f081cd04094a861e8863f1fda417c21a843b146e25d49e9952f14c2592c43290d326ce2a0292ac39907de0f4421b8439086a10ecb25947b10c621ac35c90c910c24dac302876909f2160c2ea84eca493432486684371f7a0eac4b08a1702524dacaa58769130a16240a390b09eb3158c7ac5131861e44c2918d0bd0da948b63b387a8a437))))) (q (q (q (ReplayFast.packedGroup 6 0x4d2e0a885991fd1277e2fc89de8deb1e0437a96fca68310248ff530d85d6242296bc5cd0a654b3e3f780eca55b0f8c2f392e9255a0712713c1df2bae389a95fc7890f0e18f295cc5990c054ab621f919328ed4a8e050936f27d54a861e89355082d25ce1e780a112e65baa3ecc7d926cd49fe1d581aea4f717c422249c1879e270406451e39006434cb2d4bcb820a2f2a2a6c54d23c61522938c5f31145495618096cea49b43348585249888e3592918c5f50f7d48661fa920387965a028ffc5f3239e00440ee51f38bce4c1a87ac80321a6519c87a87aca37f0fd4a2a45338bce4d3a14cc1170a650a3e1478299078d46d62f886faa35701dc03a8022a327022c01b8010a2ab077c1dd81c6a2a74a54b5d84f0a24b0db4888d295134d440618094fd27d543fe02e8466a1fb1ac4342863c8a7746ac29d876691f7519c47d9448a1b7103487f50d9a5ee170c481401180224362865c0112e0542560089708a1070044841436b80220daa3f2c0110fc9417e008934aa0af0044888504d802255a2801c01129954006008924c9fdf0044b564fed80225aba379c0110de53f2600896569f7b0044a5d4f7f80224c3277ac0112a7d393600895169c8b004493f44e78022139a713c01128dd368600891009b3300448da46c980221b22535c01128f9293e008921894930044a054a438022454a51ec011282d28c60089154945b00448df463d802218f2011c011004528862fa87830f7d286e9ad84f2941f15048bd4a05922242dca334709920e244486488610f761c2430249ed8726592a4ecc39b2d1126ee5d78d35223a36da4d5c68128fd25ee3608c1692f3373c67b86df1b9925a67228ce892c703ec87f895d877607124acc3f3079e06f44019013141d254e1d0898e929b52e486794ea926b0c342809196925b0f141df8366924f3cdc715863f82fe3c3225fcd99097d18a600691fe897f366c6d08595160d10de658859f159110d67c781711c6a08d47c24171849e08dc713401f873e007617d841880230044502905714590066180950c802324b431f89bb0b1e417c00e801112c605c44bd83d1124e1a944bc8501003100464dd858f0c5229240084019803a0fd449a4011803a26ec0b8895907ea007c2c784370032004421a83d100f212fc27c8935860e465a493c437086a12f427c97048c53249c4dd87630c51249e3a6801d1376163c82f8171124e254c49a95992bc624441868861129a181427c8e4c924f00741e895991222244c430886d003a26ec2c7905f086e006400884350c0a13e44ae89ab124d257627c817120be276451e896912b927661fa8415074227b24e7c501061a5b624ddc01d132605c44a983070c0622e4436948c93330f4430188b910da40024c9c30712e30fd44cf495f8c06464c064495992a6167c535493b8a02181a46cd271115d192e1e5864a8e2f433486490b112be4daa325c3a1082918de1e891e88c6317c43df46299486167c49d45fb8d4a1cba064c3cf200500765108fed149e05c400e90bd0192007498285fa819303244ec45fb9fda293c28089590e2e12de1ff87c488773bd4b5b904e8873101440d40c981924cac00e40c9803a0c540418019002201e4318801d062a03248af86290752081caf384390f3a0b34728824f1ff910e682f843b05e6273a064c01d019218c42019560803b00747f741f18142436a010c3d92bdd007e2c7905f1461007600f801d07c607c432586310042006400885ed0a0e01ec21c84e50e461c9c0e4814111b20ea48af8e48887317b421c843509ea025c0f8864b1fda293c27c8605127622cc3f594051375007e00f840303e200742f683e3004200440e2938d0281007e3258fed03e20074a0e850d0042006400f80cb127612dc2fb81771ff112de00f80190196293c0b885fb133216ec2cf89931db1007600c81f1002201e432585eb07c63fb421b8435003a18e428684b70b8a130a25bc799096e518a137c9711ef900761f185eb226a43f40f886370032007c9c0826f003a0f8c20285f71de251e41e349438d4a1e9a0f8c0110c52081432586310032089c1d68019002207c47b88f6d047656f450d8f7883e30064008894327de07c450dc4bb00f9250e11686310c52091c11f95bd1f0a4a647bf4639a09a020a00ec6310c6e18e4314801d13263b8a463c40127f11f0620387c08def4c8c79d464b8c9618dc3148439086a250c36a96c68c971bdc50d864a8def10d421b8fbd0dee13c432580190022425439288c69f7b192c7de8437003210d47e44fbd8022007c0588439086a3ef4b6346f7886a3ef4278464b945a3fb45278019002213f403e8437086a1bda013c64b004d407e748822f203d425635280c90e6541163ec87ae950311ec24a8e7293272a044c9490d8a22044c4864e51848208ac1218e50819303244965025862a4c2a518ca310b3e24d250dc5cf1c9925a62dd8e4c92c3538cb7146f7a102424423b8e90819f0fec8c440c992d21bdc21c843512c2033c2f680c92d8e13bc38d90452146090c14d8f748193258437b89690a0e1bdc318863701921bfc7a686f701921b5c50d90571479286e8c483f520ae286a4b0c63f0dee03244ac89690dae46241fd896094b339f484a8e8892d310e421a84f912d25b1c7f7496992d21bdc36886b901922964812891921a61ebc1ed89baa04b) (q (ReplayFast.packedGroup 6 0x5c42b8bc55f0b49456e2f2915aae27133c5215711886610bc0a88566ae1b13e430a57098bee4cc2b83c06d07460662b81ccfb017a30eab13c74d2dd90d9e77a81e0851b190c09b83e72c4e0a341b354058c0e1fbca0253c787ea09741e693c6add75bac844847721315bae247848320f5552eaa58b38856f0fdc10682f3056d5626218843310ad4f4e1ee9440a4af111c2e385e902564f4cb3c92570a32145c51e80a523561a6c263556f8bd256249298105122255bc92b56e78d4a141c26356d9a6ce244443082acadaf3e647d084751f3552c61e894b12b315b4e02e88e4aacf0ed413c82732ace06f24b1c9630bc126bea34859f135d5b1e3689130ad830fc4b5dc2f5232d5ade1e6946e9a63011c69856af99da4bf46794f8590d6218443190c907ea3e1495056ad92d23f52b50c773237d5a562e68f42ad1314049fe5687ad0e5a245478117161d5a260878113174d5a1e5bd8ae3022234baaf9c67d00924a6293ec73924f9003e00795f2a327003c8c951ab801e46aa87ec00f21f94afe00792bea683003c9a051ff801e47fa713c00f1c4d4ab600792ac8023003c00850cb801e432a84ac00f2129420e0079082ad03003cb6b505f801e417a826c00f2099400e0079002a003003c8004fef801e3fba7f6c00f1fd953de00794f68de7003c3794fc9801e3f227dec00f1f793dfe0078f7e9deb003c77a44e7801e139a6d0c00f1b411b2600786c894d7003c5354a4f801e293a524c00f1491290e0078a42947b003c51e4a31801e28c231ec00f0c79008e0078022851f0a3c102567b8262171cb3cd0db0bbe58b2b05d0490ab64102867c3cb28dd3a963c194c48e471c8c14f4ea19d4a3a8280fd01f1ee942b68cf90cf21594a2e43290d31e7543461e590d0a51307d4b0550239f9e08c47c347c5845a408a115c5ef0b6e18320f6c3ff0f8907ae2808676809b4c8c9b3401786461fc2007c1eb1efa07b47c3800f002e09bc11582311f8a3f3c94592891f7e01347d956778b224652b2dc15d1d89595e28291deaca715cc2f056518be614243094edd9dc63b7475a5633a52a00f42a756199f2e38ec11a8f86abe717ac5189508abbf4d2491c87bea3ef1ccc35887348b6b16d48fb55bd8d2a01c424e55bb83f61f92882d10503b956763329320aaf7235447944a1806a015c250807c975717742ed91a1175658b2ab4c0492ca155862fa851509d24fb2887c7a305661ea229bc311221d137622b84dd09a614dc2f0555d801a00240bb54d587b60c0ca6a554ba6ce2d0a780cf01262955161fa9686aa7f0fcc325553d879e4652a98c0db2d9d54be3a689072b31545e1e8880f219a434c43188ad2d66105c3868604a83b0f3c4318865219a200c8588183037550461e59410a1b717a4a0e50618bf2436a4a9c3cb12a526ce1ef89b29a3b120483046418c82347280bc487202d52de1cb967880ab015445b4e55806239523e3c40b0f8d00a61a280289c8b0f0c72250df8d9652da140c3f721bd09d61408274866b0f6419a551387ba596a10bc1e5042d541e1fb837ea9fb575ca9e54f985de5672a7bc68b2a253dfe9438f7e871f0fdc1c7541187265042a76c3d52ca5420e1f39082a9d30f04b6950938526424a4e2c1eb138945de1e59176a77b0f749de53518b924d428e0c5f92381292e1d58a4aa9cb0fcc00c54d390c6192aa67c40705c5532e13294aaa97b54cc94a8a729dd73bac30154af872252baa5dd4d310c9525e20583c686f70deca0d547d845a3df248dc323123543461f996a1293926161e783f3130a105c06a90d0a8f302f4771546f87ea465aa31c5b92a891f1628087c487070e0c766543d8b223fa29bfc10f26fd50ee3aa87510c4150ce1ee839908293c0640188af2571084e10682131e0116b63a685ac97970f3c20b8bcb26b91c9e1528727053950b61738416a8530fccb8054258b9a4ed25e5c74d10ca2f2c1b64b1387de2c4c9f54eb387de25ca756c5f10c193aae2f893d686f7218c86690c9284509fe46f86e684fb0dec7ec427b84f63acc13f8eab04fa3ab29a1c3cf268657c2a11c0872c664ea22d6c1050b5910ee3ca944e855b167c30142ab8dae10ec15682ab1ddd50862d190d6870b08341c2541d8a0e533a7c2c7bb0e0a1812721c2371c853de6288829890f7142430a463383ba1024065462b875a0f8c31c422f90f60b347c2822f1ef108ae319862b03da07ac7be8f87046208ac1178fcf1f2e4a6471d54179efa3e9c7e5c33f1f95502e3568262a80f178c28a943b2a114fee869880307ae0b54b298feaa7f31dcc6fd50eb86464de27f8c3f526ce43ac3254fcb868256227a3cec11f6e3f2c2b18f3c8a7f14fc7a38ff0a78f1fc4a1452c58bea59da7c8c5050c293dee8b585889dbb034471d4ea59d960a0476e4dff831238ca13dc27f1ef609ec7c8427f850209fc7b74dfb86465a526f5c39325891f1e37887c681af37ec06b8deb1bfe03747524f578a02329a792c50d095a13d2783c501163d36666cc8e191eae062c7834d999b3238240c28f249b3306040bf8e6885c30b846cc82da9df33be445753b38a0230ea9c6c0ed0fde1812739d0611ce507be17081ef1de94dfea729466a6df50b40e8536587e60bd4ab29582a6c710248e7492187e60f3c48c891f1242200c40a886d037a021c0698416a6af165c9aac4fd0c0d) (ReplayFast.packedGroup 6 0x27bc30cd36712260586436801e800b14c429a85910c3e186c4f887831fb21ddc47f922507a205f4219843100024a1c4be935926cd00060028001086610c41f9885b102e218c0b0837d082914d630c861d0bea10b42198431299e288c2f6928713c6216c3c18757111214d408296490389187630c858f145229a42f68d7f226e167493080a51476046c8d583ad27a2008a30cc61920b229dc2c88a688a634564a3a93d90a6228a44da9561144a165c0f58a190ce2289a298c41b079204ac2c78433086214c41f9881710b6051c4318ded035d14c620d83bb0a6250044e989ac8a6304ac2c78531086610c430e85012502181230ec41b07764f646bf80a5088e114430e899d14ee17e480081dc8c3b165c51d898d09ce28e2298c4330862153c42d952e889f214c2278a470b2e16442cc842d0c3a14c444b87df127a24cc2238fb28ce3141c92b461d948e19c42cc861d124a51d429889868ce310cc21893090ce1225e89b925b144604ac49747df814a02ac2f6858f20021f7c517861924c20eb408d91ab03651f7ea3a841b025628641dd95cf2c5919c620087de8c3b26742c889968c3328942c88a228a630f441fa89350866186c30c861d0862216c42b8863120e2464b6794b90f5e1eec18086e70ce219d2227c44f086610c4298841b2b220f243a693590f5914c62278531148114ee1c994b08a634a1c44b890726ce27aa227c8530b1e24e42d1859f1482113c2008817029e2802227c44f07f6260c04789fc889f113c2988990889f10cc21893cf293e43e404789e50c962862047c5f7293e14542f591c12a1207142a581c30ebe0eec227853b03ba023c52451c18bee1454091813523825034524802308c25c228e0c5f70a2a17ac0ed9155246a292287cc97d0c96261a515c301232916be2fa8515081a2924a6281e1291616342d792da942b464c0ee49b9aaea44da4b5c3152d4d255e0b485bf025249fa298c5f70a61250e28e816d0242497a491c6ed144122662e78942912704ac20d8d7f27b20ef405293452002008c1dd85c910fb43e40ec485d88123bd40ec4853885e15b62198431250515ae45887fd2e0d159e2fc85308acb28c4910453187c61014713449993660a2a217c42b14990e2e106838a8857126452b842b24f6101c298842f0f2a4e0a217c42f12cd14c6b8c842f9372126421785310aca47040ae8a148acb10ac44c927a8a6310ac2b396570b26165451d8933278a2794b3889fc885f1264b2b8531147626342f8842f0b1e5c8a298c5670b262644217c49914ae10ac2b3842f087e051c216843324f61da42b58893111614c4088811712724f144f544998856159c4dc84990ada164c8e08565028e1dcc21f89828adb5624449842b2cae263421f81470ada27f224cc9b92b12203cb2b8499293a27f224cc4011372159cac4880f28b6225c444887d10a610ac2168433085e164c24c91c10a62019c0a3815d020a24ac1d681aa90a713e42f2922914ae13e42f289b90c2617cc30a858f0856159c216843326ea21744299261020a14c444b888890a7255c429892290bb159c2168433086221742b2888d0ee614c4088892a91331da42b24897886610c442d45678ace29049878a5690a705448e04565886610bc2b247db8c12179c93092ed09ae14e22b3c42b0fb6159c2f992ad25ee25aa2b3c9b90fb6595c219842f10a626344cb8957293e51d44be89251306166c0aa83fb27f2225c2b3485390a62264a3a8a4091331f6c4b34853880226e43ed9657086610bc49c8a4112ce28ac0a8859b0ace527c44c89eb1402214c9fc49b99cde291a3edc7db08560eb42e6972f2cae26e420084330862215c42c891912225a0c3dc49b9886610c44c6910f0e9a26e2b97c7db0bca5a523edc42b1cde595cb988a5d145e24f4b9787db132e10fc0a391c08fb710043ed945aae634bdc2f989911cde10cc2188857101e100449c945b148d4b961fb814f017a4b92215c42b143d5c8e2f28610ac87133431e526fa4de519a8e0c433085e5c8a529d26b25b647024e9d56127b116b6869880328ce16b492949b990b6590a24dca430046114c2a5442b89361794b2889b90b6e26e42e68a470b1e26442158938937321ec24d47df902e157e2af946a8937595c5299733061a5cc4b9c87b3145624e4037849b14020e6c3ef80b326c6274c37d86df010238e224dd657145601bcb99899109365cd487b8967217a26e224dc42d085e21a443f869509355ce6b2b97312e72295c9da85b7140205d42c78a2b2e7624e42158a46ae7724944ce806f07360554707920b1e6d5ce6b2b8a53061a5cc421785f314ae18ec206926b052a468caeb94df25ce13dc82057378bca3d0ab98d73114a55cd64ea8990ae6713fc51557318b9a1794b2b842d085e18549838fbf1f66119426f86850cfe5522972d2e501d95cbeb9785a10b362972b97c93d0b2624fab96c3e92176028c0e280a926815c468fa85850f0a46e22b2d5890ac910aeb88842b2dc55cae1e783a1246e4c52b94c15522ed50262279408ae4f1dcc7ec572590065542a31c3ab28c555be35c872a9ac7111cab7874d29364c4c35c8d632341242617a8908ae4756244498566ae431d343d786b929355c7e2f29650ae3b17cc2f38612ae3314cc4b3456d886610bc3b9856c902f10cc21885d3102e07423edc8110fb6))) (q (ReplayFast.packedGroup 6 0x24d451484f9145e0ab451b80b301b639ac8d496cf10c643348648055284528de1f980872636203c866881521a6218c48f95992d66192c9d487390c9228ce33a957b0eb1238e6e783f307a224d415489d9145228bc3018ca306024954950935d10c61af486690c906e64dac9d486730dce238c93e4a2f915a22e4866886d2a62021a514c3070971289e15e8d9094475c843d648bd80020f6c2008605231222b445790c921a651acb7687af0e7219cc32486bd1179287e61b8d9107a24d9467b4a0187a24d924fec959130a278e06980e12d69270e6b18d88857b372c15e89c313a64c145008dcc9387270c15e89e313fa2cac596850103d6463c56149fd857a4c1415e89c313c6373428081eb0c0a22b4866919f190127d6280918e93df07ac5e293fd14da539c9ff84f909fa1d3435c858f0b3e36eca4d8dd893c7278c59689ef1e9a2a524f7c401062621e456193eb20263e5a4f1cf4d260a278c65b8bc727d627f440049e38626287a4e1c9c30579274e20186f106265bf491383bf13ea540c16e49c3938631244da850107c242f41878605168a272648a88ae93874c147a68a22857b0af44e489d313de270c3db8dcc938734242808605115a43344e149d397e2101c609820d29ae3e1a4e4c7e913d6278c4e98d090a02181445690cd1391274eadf8dcc8fd3274c62542bd96361fa48778a27186e328c67b83e3244e0b9cac180bd07fa097440987eb107a0af436b918d0baa44d404b959e944f43bc61b8ca319ee560c4078a1990064fac5d947e9963628643f483e302ea3d140a78cd3017a01b47718e3b114e22d250ccaad17e201b471d952118251fa650c831514461fa454a8ad7165a2b0cb0093ea8fd3286418a8a2305ce289c6858bc7196e02f403687e8944f05d44e48f45101e053c4018b9127d63202512cb6f262a3312511caad168a2f749ff93fd14da539c2c7859f0b4613e43a686b9187e526c6164a199636286450f8d0b178e560c4078803262a4c2c6a64a1f88024c2c7cb901302ea3d140a78b91262a346250ccbf1142b0bcc7cb4a07815e44c2500c1eb194527f6866919f1af927de3db81eb18bd27be56b87b7165527ae68587b71bcd2796368919c93c72b5cadf8b2a93a72fc40f68c48939353ac4e1d19f19a526fe0f58dcc936b2f740f58c48935b0bcc17e8c5e933b4dc4110805f1ff1265e2e6934e8fb74bfc97685e70be249ec914853309ae1f6c9cc85e093234324aab498d8e9a56624c3d5d52742022c80047cd8f9a467a4c1c8032892025c1f283ab063a431a4bec3ab2b4d259e1fa82f721824d82475c5e72d291c3e2e1860c81fb03f44a5470991d61c24387495185ee0fc48cb494b80be05da49fc5c92d3d24f62c78d6292730f749e9946f12671c1cb6a47478d3e1caa345c26508161bc4188921d224629f43a3868b0d9214da497c0cd1dc50e0620090cd21920e0442a492b8ed21d343d2492584024b4cb1949059002241c52a942e8fef000420083cb082e218c86487bb0f7219cc9ae92a11f0a1d443aa89048b5f58fc7b7456d824658b2236cf852d9d10ce18783a9237910c6344846c885f4afc2d741458a3618f2000c42f0ada10bc000843308621fdc1ee85d310b256244058911115e494c0a28a408fef0004219843110b224443fb936d124924a60a392c4924b00041ee8925000210c4219885912224cda492c001085e10c421985d3101606f404b858f2dba5624457860509f245fa3fbc1050fed23fead587b8912f1d8cb0f48898e9a269243ec6a10e6911b68a5846d00ba1362429c5c9075629cca9987630cca1e8c6d086e921be4a5240bc7850efe18f23fbc001086610c4937477782d24b1230fc4050bee28548dd461d9afe0294055900110f9186e2fb8a4903c110aea5d864a800310ac0008a4c8bd758f49b545678d4a1e9c7f7919c889f1da422240018002259a055c0a50156008a216d31309dd023e20d83bb280100162f5816f149228c4a04400190a6113c002808f000210b42cf859914d2533c52e442d92a224f4a678591127d0006047861f0c3610b44a8892f127a0f442c8893f0f0618ec4928fd90eee1fdc000442d8b3e16645348a2314ba1e0c216944f132d10b6219843107e6216c40b886303125b12047d49f0b1e023c2b385a30b3210b452b94cf133a56245038619901e467a2b3c951299e24fc1459589124a24ac407949c885b159c30e408f8b1e10b421984310c32225c4a8892f0bf210340478e27127e0fa42cb8929126622244a586c127a9225ea4f858f085a168c2cc861d0bf2103471383e9011e289451989ef13860e843ef8a711113139c2268fb28fbf1b04a6a408f8bf2023c3c1851514a6160a30eca3b011e29da30cd49f086610c430c89ad12a228a44fb83f310b6534a30cd49f0c3210cc21887df10b65624431880f0c3a24fca4e892a8fbf24942cc899c8c3b1664512953f13dd18669628147143e26441f988168a6b0f4451b95988a630f441f98605082e036c0e9400590a6113c2988535000a29a485e9287139218644fb40058a6214d42c784330862001485e89bf0c3a29742cb8a2f26b20f4421696b30f5a3cec35c874d14c6141c3528fb30e561e7c22486e91b4118761e8858f086610c44f8899710ae216c43289070f065b143d683912cb9001629885350b22001485e92871386) (q (ReplayFast.packedGroup 6 0x2fc46248c2d05f22b0a27bc5e50be651dc21f89b309ee016497b861301961bec4bc813f0a0a002c78a807b2d0e01bc71c4d7ba19a30dc8cf8d6a9a9b29c467b8d6b07fa5292662c5f313664bdc09f8f17021e04446a04c719fe60c4c1f086d104ca5b1cb36873497771a7c22b4b47862a4eea27bc5f124f64644a3b843f00b2537c30884f70f2a020a512c4090da20f94132831111923ffca7a80ad14492b5e2f285050b96183a561c06f2c2d170628285c11ac511362268c3702ea49cc7a24a95830e3d1253bcedf14e302f467b4a63a206021a344c4bd0d12492a523c505285528be17c806f09fe4b92226c055255a36421a5c4470b8a5b9a067c5c5293501566e58b1b0696033c02a8a2f148e113427c84fd14c636b453a8ca3060251846e783f52d9e578c950886b0e9a1ae44308a7094eb0c44a654a6389fa13e45318271060233dc6d683f125421ae435283170e6929c630182ad0b1e526c6e14a69a9725b3c6854a6389fa328c67b8dad29721b44057886b29e621841568dc2889b113418383d128de51846e7444d87a211341838a5da8de373a226c30719ee0fc4a5c935d10d61d34430860709ce163c2cf85a31b86513c6d69569089a50642a74a5787de334a523ca2f148e3734529c3a50fbd291e523834a949b0e846a64a47a17a328a520c3ef1ad528ee186846c946f0fc46854a2f819e3642513c3f71bf52896535958b03dd287e77a87aa93df0c04b5b434b86962c6a4dfc8af11720b54b7a434b819e0d2c7fa8d910c0a22e44368a36935b140449c46598df625e47ea434b9636033c02a834b0e761962422ccf71a720fc4901473b881a17e4aeb829527ae2d1ca184659976636446e78271060e5a941ee83f52bc625c4a3796cf2aa64a842cf8863031e192486493351d0a37d49b5434b86962ecca308ca31b2242e467b434b8696328c6c88dcf070f0fd44b9434b973a2f1c5ad83d107ea0c04b5b935d232a4a8427c84fd0e9a163c2cf86b91752526c5dd433b86464cb2067c0cf1b95095e036830b1cc5054e0f88bb2819f2c6c067815304ae01b47fa833b0c0a0b9c89b88b3012e57e219dd6a700a9095e19d843304ae0cec18783e117662454817433b93de32d45ad85010c0a26bc9e988af19561ae440190d3262a5124a33925318e2025c082874d075244920a9c0cf00aa054c12fc3132d4d054e7f9831304be13f45d98d391b5a44743528dc30b8a054a12fcff306261814457880317664ff498a865918e1054e28384470e661bbc92540cf80aa054c0674259812e5a5a0f8cdcd291e328a0a9c4991636468c2fc8445233607c40a989b31766523c20294390d6a328c1f081f7a65e5114b4c832e82a717e422287691a1235ec4d981531a962004191839710924cb20f8c5f9088a1e048d1919b09ce1ba4218869f03e213e427e8dad147a1124b40924b09e2536c01792b083e333dc20288c1234607c42fc8445176609641f081f684b31da40fb831527760e4469c8a1f1ad507de69c8d6b1f4a328a0f8c3a9057a4024390825903ee07c462f41f783ee35aa12ccb6f172207de1ce96be819f033c02a414b89f2358a067cb1b019e09640a590bd03ee095e27c850109fa352c5e28dbb223a37642e28d6283ef07dc5e38d4d1fc618120fbc605115e200c0a984b71449054e6a593151789052e12c83e1019e101418a896b08460e440a5815309f213f40fb825713ca33b212bc3ff04ae1a9439a87330d721b5c94f942e84af020403682f31cc507de4f28ba882a7181445790d310062ecc88b944928d2519c98a9253285e4a7404b81051a821d3435c89a68297000453a8d0b178e35346be83dd262a043c03682f307ee08341918801100e2014979969110aa2124411884502a6052c0fb825f04c20e1c12b834b0fae19b4a1d425984b226fc4d6850119690966067825907c658fc7be8ca303ea34e212cc0cf1b9e289c27c84fd17660f7412c93eb14da539c05093ff1002201c3a686490d721af42c7859f10660cec676949b19fd0cee00090c905da0ffc12e88550f761ee414181e90e761b8c19d94c284b3317c1ff8258944f1814457880317660ac69f5931518e1033e20280cf0a020ac415e8dcc8563033c2808dcd019e13f427c83a92de60ac45b78c5f19da29b435293ff0e9a163c3d442b18562373c1ff825927d629b49ff88010e9a163c86488fe84b30f7464c86a504b20ab4301893d19550ac65e38ba916b60ffc35283db04b20ab43018bbb0b1e3a7a12cc8ad115e432486987bb0f5e1b5cab740cf87525bcc1d483df080a2ecc15882bd0c0a22b445788b32192200c869939b10465124a33942f078a025c08286b929120a8c0f982e7145e289c6858cd300da033c1ce870304b1289e9b08a271af928be6848d7b144f0e74106806d04a50ac61d483df056126b665b8c5f096e32d2158c3dd135a289c9fe860518be22bc459886107fe01b49cd87eb231203b419082b10771289e65b81f183e24faa50fc323262a56dc99642bd862a402202acdcb057a287c02a8c37144e0fcc1e88935145e373251cc39b294128be58d86f107e628bc18891510166074c8668863146f041c6b54a2f99460c048568d6a94530fbc6094055986e289c1f983d1126a01546f38b2b13b235ea471c2e70fed015658d82bd143e30dc51388e30622373c13883f307a2) (ReplayFast.packedGroup 6 0xcba4f5c3ad2de5078607281e11b2227ac561c313264929c61f18a18949b0f8450cc3ad2bd927de187918493d7039446393b102a526d6415888491eb1f5444248c7875a4452166c097020a1d34b4f41e183c20b346c846418b8e358a27bc8031be50b3607283ad059a011c6838d4907ae190462380bd09ee32cc12e88c717864fac40095071af1231e0238d4920b237946bc8323118d13de1f086d1062a42f421193bb17860f0c6f282a309ee53aa320c0471a920f5c21c96f319662f0c12e93eb01424a22166c0e5059a0eb432088f5136a317c53693fd0e9a13f4b858cec936b27ac27e89b493d70f744f59583101e200c86993eb0f5a32643a6970a93d730b45ee970b13b31d3453649b58c0a4ff4456966517b923d61f086d1062a035c9dd842307860a8c04b94491002200c86690c9115e181427e8c2d1ac2560cb5746418c8223d45a28b6f16b6560c1ed880f219a434c45687ad0c0a1d3427e970b175123d61d69475226e4a1c8f58f7d11ea088c31786230ece57d247acfa70fd308b47c34641875a0f8418a80d7217a4eec8198ba9168a2e445e3821909fa459a166c3ad13663e9c69c83951ad507c675c864083c336443f480e503c207c4166840111ea25e47fa918891eb341cadf8de283c30eb420390590fa607848a088f4929729c461b48f5936a27dc6848cb511475464ac141e183c22f123f4c0e5075a5c6a2b2c62f0c6a12c637c94c4859b1fa462341f19bca27ac62541e196de1edc5a240eb89621caa072cb1b03c207c4020805501ca03ac65183011756252ca8640eb99460c047558dcd0d820b32072c05503c207c402089d9194603940758a1910c903ae180948c81cb17cc2f28f7f11464d8c05980c32ca20c0447a88690fd6219486980e5012e15940758d4b1bce3fc46ec40eb8d825aca072c0e501d601bc27c91fd0b962b0c6dd49d999460c0430748e18dce2384440492192e6328a47ac4192d9e29320ffd0c91b9e4ea461b41e180aa01040f881ff217a0f440f086d713b223d44a58107182635f449093a893b3010402a81f103fe211485e89d9061a37345128bb3240634e24ecc04100aa07c40ff884507a2105c4328803081242f45d995f1108a0f4420b886521a6494c3a6880328ce04142f985e51b86170cb6e94fc83c3010402a81f103fe21141e881e111b6252e6bd886291eb2f1c4ec8b4483c30104183805503e201040ff884500aa07c402090bd04ca0f440f0841689b719241a9c75911ea220a0f0c86521a6200c20485f317665124af8946724a650bc082874d012e370c35c89a70b86114c91785191dea07844a582e48427102c1328212859b28a49504213839a02bc1f48213054a189ca7a931e83ff07fc56b81751e8a4994165c06f2b1d084e1f480af039a0f1c1a982a483ff42f420585f10bca099496e93cb0efa1bcc02486d3060e07fc1f78b912d4a34641f288cf03fa5b8415284db08a257220ffc40b25ba1df42f893cb0de6012456b8eab05960f4420b886515ae4d743a6821303fe545488d42138da6445c150866709c2084a165c2cb0102103c03683a5059a39c40fe83ae93b327645c84bab87ea0fcc625477b8ef62286450888294530fcc514484587ea0fbc6be470f8bce5cb2307d0d51f2d07c602080550c1e211467b890b175652e443288030be61424387971d03e22eca422ccf70c1e010417a840f29a1183e02080550c1e33dc422890b175521162f990bd18e22dbc4228d0b07ea33126f6c6c51a9b23544404cc58e1e33fc1d2934298e342f42f994b910ca200c5d995f10e1e370a422d44f1d5a17cc36885090e1e2b5c4f0879511821cd484980811fb9183e020805519ee183c4228bab9b9e253461b48458c1e52e44318865219a200c42295f10be24bdc6a68c3e908b42f45d9460f99ee183c4bc86fb10892b0e27f8dac908b0bd420786b5863a3e4a307d0bd1766468ca2794390d961ad420794b910ca200c7f2809721ca2112109c5e515ae183ca27971d0f2a2e445e28ba9073613fc83340018002084a47dc00111f529de0009484945f0004b3742178002085a3e8c0010fa1001e00080068faf00043eb47c980021f22001c001000522060008880910b000444249e58002485a310c0010c41220e00088829177000445d47d580021f52226c00123e10ac61f983f117e101961f88a5680832c6c2268d9100aa0104032850918e25c7c5d98ff3056235ec40045c1a48e05ca04ad6d30e65019602a804117660194284971f07ba2b5c2e580d70c1a30dc5388095101e200c9f59469175632aa032c0551766019402044f7ae4a203a032d71f00ca30dc65195191a990196284971f0bca0f8418a8065277649ec3ca8eac83e34faca348caa81af0c544f24065819a0f8418a86d10e621cd40ba867b0dfe119411180810d6a42bc03280d7053e02b4053966b0aea1934011404180aa2ecc02084f70b8207c227bccc509ee28bc0a988791b9d28be2f892f703e307c46e18433223a34e227bcc49291e2f74187808104ad01065d9805509ee010406686fb0d6725e453b8c36812b021c6e7404189ee17942f8919124f62b5c1b8868328724c6490a86b50d660104a248801100e43343f58d4d1585010606680970142025427a8c37008232d462f8c81145e3262020c40707c20a94aef8081253a010403290569587)))) (q (q (ReplayFast.packedGroup 6 0x376e2678a309bb359a494e84c29b9b4b3c3034dcb8df625a48524dc3a7ce405c80290749b770ffcb784dad80921ea26becd4d15fa0e4c5764d7b89fa36ca664d367164d311eb778c470c9652e46644c47988e2bb26bcc69d0d4618f26b5c5a30b3e36da364c6cf1fda161c28d86c90ece1a643cf436788120d9a6b0d06d1eb6061c7384d4d87360e8468f4d4b8a02375252cd6eb14b1352631187669a83503c86f4d198a2a400c40b8d0b88a2429a684ca2d21e1341e8ab92db224529f653e8d2299ff146c3a54cf787ea0f4420a4ced860e517a662d3670a63241c4888913219a2184436853099470f2cb5d49ed879627b20b2c16b02c922163b6888498e313f47e248ef8ce60f44acc96b3126a1ce44774c5fadaa1814b5a88ad115e22e405c90d310da4324a3590cd21625664b5996c50e72192410c80029897167c7e64c4795ba2c9c57e82f516612f1e1e8946e978722e44368a08975701ec8d6805103b52e461e195d714592e062fb840903be07740b68ef496df434c53ed3671b1d29a61f78c188b7b16f46df4a5d8a2a17a49a847878c7a1bec86f4659862209942fa840b0de21f1c3c387890cb1296e378923e82cb05940114a5782ca046c0d74a418b7a2902522ca2d078d290601191ab27a128de9b08b1e9453109c1e194928fc31f84ac14a0586fa20324c3c015001205023e0cda10dda1f024c2c0311c8d260e596859f1bb503e600d80f9258d25be535873092b303f416d4921a9e6436cb3c80132e2523d66d096fc867320bc1e583f104ba0ce4b5448458efa1bca2b6c5190ad91d163a280ff0a3d1f2e03683a3032d1ec62009013289203840698e4a8a8f151c07293ad00c91b761e882d528351a2e132840b0d160f1a2a3c54700c919e632486748a8f0c1c6c8420b881209941f481270502217477a90010416077a140c163023644120ffc5cd22e507861ea81bc82a726144ac406581ca054c0f08ac30502054c0f081ff00ca19e42f28403036e03942e69375075a184428293ab0bb61774359854700260ad40d981b501ee05ea2a3c74d07ba039436e85470a9613d408286b9140a1ec22a3c4530a8e437236ed3dd09ea1bf48ea86b5806a06d2359c7a3221e00b43d4467982a60784201933b01c919b635c90e683c3019407281e1089b14249ba41e182a6019407282810bca17349ba9325269e0782140c0650bca5a5407241ff81ca054c1408403275e2eca0f0c543019a1aca0a9c0e500ca054ca128d9107a217340f0844d17564a849ae84170d721924431886510065124a3381ff012e026404e86a90cda3734306850926bd19b65d5841710c607fc8668dcf219230dc36d808706e651ac52280b901e2187639c88f4889b17941e885cd0be610240ef91c322b6211405984f9082e21a43f580ed00e236b20f0c1e117661734226887b1b99113685e8c372852328a0f0c5f30812077c0ee80c3200235fc5d9415380ca03940a981e1056317342f9860c850301940728bb311d60786066894b1dc5054e0a986fb12f21ad20a9c065284a0392032c065081e0782032cdcb02a6364403282b105024f8c5148bb307a2105c432880312e651244c28bdc8503054c6c883d11fea0a02158c1531b2203941588a290cd90ac685e844c850319e461b41539b220194072815305621024422935d0c3a4a1c6e187571a71054e032946101ca01948658d91050235fc0a94281a196049c52082808cdb0f44950935d0d721d3461b84b923d213e427e858f1b5a526c6e187571a720eacaac46598d9229f429b444d945211347fa84b8889b3124b808bdc85632ecc42283d126ba105caa9874d10d6041443086050ca613f46e194c71b590a061e892a126ba105c35c874d10ca21ac40188611b9a2ecc49d95532892163c082852d012e19b2032cdcb1b22039422682b107a219640328a690f96219449090d3250e297469c84fd26ce36b43388dc280cb19641e8840d00ca105c4908863106e21249a38cf71a7235ac1c982808cb3196485e87cb17661b7452d47cb87ea28da36ec7cb176519661e8829524d601949ae92a1082e1d3435c8865100619645d987cb2892519c04b810514ad19668ac898719ee34e46e18b311ad511366c882b129a219644c18d91052a051c85e87b30dba2dbc4b78bc517222e04a5c83f10a0245dc434935d25421ce43ee86490d761132093c3e9024d260e32c8d9101ca0a54935898713062eca158c3d10562105c43190cd186e560c67b492192422eca52dc3d1082e21944019449012e554c08292a10d724d743a6817d14b617242f496dd14ba13e42794a5b87a2105c329955310d6218443190c925424d743248bc319fe376c52d8d4109fa180c3dd87510b4e1b8c370889f11092f0e1e8946f0c0e14b46ed4a5789ce34e488e96631b851f2e13892a107a2105c4329553020a295c9ae83e51006512404c88691046218c324870107564e6c5e5832103e6215435686c511a21f2c52e8d6b01be0e64aa64a5792fa139a389c7390dc61b8433acd4d0ce91b7603283d126ba4a84aa984170e9a1ae4082886510d6200c4309449012e373449d858f0a5a19b6b4f8dc2889b113436e866d0e25260e5e18a5707a24a8420b86b9130621925e1d4b907e2219495086b9130518762e4841b02564f641de93450c3922fe8ec88be975302ac89b45658aca) (q (ReplayFast.packedGroup 6 0x2ffc88e87bf18691c665be8b41079614c4511936717611b7628084f90dba1c6428084f90b76358c88e85bb1b8e18ec3688dc907ea551490c967f0dae2c649b590df02d21da4a7d8e2723ea4fcc22f851b09da112431e4719879e140427c8d3d0d4a18ec38c8d3f1a6e0fd432996cf05ce03847a48fe50dae588236ecb7d176e18ec5dc87190dba2ec238cc6d10bee16ec28a949b088e17a46a093f720051b763ab83072bc5138e01390bd09c61b7438c89fd0f8e200c859964d020a58bc61a47c790ca27b460747bfac3e3fdcb1747b1862229acab64719968214c49b395990f622ec236ec4e3004e1b742aa871907ea4624867860505ea22b445788b92192434c436936b13da23ba38cc7190c7635c429d87b18e9a587a38cc63b223a372236ec4e3004e42f41e585bb0c762ee41fa9705126a1a945db44e3804e42f45be902f289a27f45ff90d30c0a22b486485bb2b321d3431d8d3f07ea33dc47f404d976216745d24027804e42f402684e309fa36146148ba502a6234c6d944e3809a17f485e80272d0a054c3d885e902a6138c2d88605115a22bc45c90cd219221b438c95830e2e455c3df8cc30dba2daa3dfc31128451c6630288af21a6200ca8987188f63365c2d885150c0a22b4457880321a61ec4a388b990baa544a3d8d0d310062cf42f495128e332ce42d3c307219d138e61e86051a7e34bc5dc41538b6214542fa8783258a48c4879858282872f046f08c45061a054a026d0bd028642f401390110b4e163c2df8607115e200c271804d1b1e2e64b268d22809b181c45c886d115e434c401804d07ea5b544b886d70e32278c7f28a910c962df238cc2f505ce1b44aa58fe52166025c06e82a10e3214dc1dd9123193e38ea38ccbe5021e2a7a026c607117221b44578fed1a7e1b740268bb089c742f42df813f0bea1e0c1718f850f7e3c5c1dd83c30e421c6438e9687053e0a8c7e7857509ae138c7d9856f0e4f11d47df45a7a02242f401385550b4e05f439387b11136363c2ce8fcc8f633f343d883f50c0a22bc45c886d198a167462f83d118025a2c5a147b1977626ea393c5f50f060b8c3df8fc507760f0c39087190e3a524c3cf45a7a02242f401385550b4e1c9c5818d8f009a348a393cfcd1fc60f443d889ba8d9302f466e45a7827e17d43c187c71f0a1efc7e68f170e422c0cb438f970b46167472544638b0e160c0b592448567133c524803d8b620d14a454027804e404c28a85b10bee00f4204831103be341c2c185e91a820d1201ec5b10a2a17dc2f486d11a821784267943107760f0c1a2948b1492114c05682b30a9600f439343458b621e1468c42b388a602b42784027a17a009c0a1c4fd174a34b488e8daa804f404c0a190bd0566009c44d85bf05962c02013c5bf0da218ec2fb834504ca10241888b8103be02b46838081054215d40138a590d321c74a874027827e5a1c4dd8f131e163c3c75380272da90d162c78607117221b42df863b1326311a159d0bd2026050c31d85a702d21b243e7889b068a0acc30288ad219236ec8c487b90dae1da486f91f50b121e9c3cf851b22ae3f7402b8463138a08ba3e7c6c90da218ec63882b314f91b260b486d10bee102418891a520661f3c36480ad06cd0ace34f869905661c748fa90df028929f653e872d0dae5b545dd830720912eee2ce8dc894fb0b9c1a78a7d0b3a181c8559021117221b411d841894fb5c146e445a7a17a169c5818fcc8b4f04fc31d8fcd1e2e5a1c2d385a30b3a22e45498af5164e2b9c436839301911b268b482a08b4f181c2d183438b3a2c620a1c1430c0a22bc10ed0d314f9050e85e81430b7e3e120a1d0130c7617dc85e8f8502d231c41a191a5206614740a1831106ce341c10e4143a17a3e141a1814323490d0e2fb9013217a3e140b486c90c7631c484f859d08120d0c2d386d707a21cc4173946e828740cc28e90bd202618ec63881692a46050c5dd859d0c0e22e44368ff52b592eee2ef85d70da233045dd84ec99835c141a14c7182d226ec1e883f518e25b5430282e705ea1b5c45688b9219221b43dc84150ed216248ab8cc10812448a660cccd07263302819c1690bee5c42809c529202317f4b42452989fa14046d8421d8a5200d410e4fdda2d645bc31786230f0a1d9c3cf4c71a8de433c1e78b7a8b4f42f47c2817d04e2155463883f523121eec8c384fd123243242d390d31fba401629695989f0b04fc7e28f851e2d31c663889ba9a5f22bc45c886d0db92f0e5e18604998b0f443d8c3f51a5e331488e865317fa1ec420b4cc596f6331459f4d2f974e30ac469c7b102a5226e6c38b97223a34822d3c4fd07ea34bc5d38ceb0b4e0bd444d935d2a8a1d5495088d31d090d166cf8d2b223a2e8a1a1c9bb09fa351c6828bc105ea0fc4729935d06860d148348f75012e4aaa67bc39119ed3fd61c889fe9fdb311460496d915653f8e27e859d0b462c9c62f8aaa9fbb200448390b316f64d9c5d34f8589fa5a1a7bfc39321d513663c184d89e2b2ac42cf8c4293cf279c01a96d69a13342405380229d7315d49ad82a49d5b0994a4b42359cd2404411a902c89b31624a6292db09b13a7e17a830d15b5392e17a8ad49c8f0c3417a8bf49a1b0fd44568d0d1171389e2eb92ae9beb0f14a434df383fa5504ab84de58da61b2c31e4d099a12008a6f1c3f50c95) (ReplayFast.packedGroup 6 0x73c3ee87150d723c94148826e94fb009c1ae831514cb03345324293819a0c54a6786fb1dc60d3cb8190232a920a4c7be4a659dc629947e247c5a7de1f1411d95768f8b1f147fe435d804e10141f0835d08491606960858286bb009c2fb840503ba46ec1ae952325210d7601383a914fa17dc20281dd23760f84a1895752a46099c38c835d0f26160c95b8e3b1d6a037c7e2435d87520d3c117835d1bb216043cf4a7d804e0c548094a69830a38120bcc1791c0a38ac0c78e32839f5c0c0e78c3a94cb1404b8148c980da23224e2c06d282523fe56980bd155123a685a922c919338fc7288e431c791d963b280711192577456f87d915e9232656a87d915951d9657187d9161d08ce1198e4e818f52a406381408e4f0a8c32f829c8e335a341e34659adb22a7a29bd19f199d146e28d968d265e18f2165c00924023dea159c1130b3e15ac3004111892e122c73a404da0061f1a013c1110596013401383e50da217a41598a2d0cb214dc27085150b6249da159c2b30595044608882ca88bf1c9c7e742cb804e571c16588c9009a117c2dd871888bf0b2c9ed80272b8e01347e6845f0d9622b486488ff07563e9c38c8d970eca36fc3d38d790d3a437c36b88e927524ecc7e248e98976089c40bce3b0f0f08e47c347658ed21d943da86d721bd1c662fe850d13c63f12365c8ef0c09117e13295c707ca17dc2048b812266077c0fd80ad11362c0c14e86cb0da6379416782c9102e117a327c3dd0c9d0b2e0268a2d0e3216fc2dd8b010596361238cc0270e3242f40268a651b1e23a43c38769138923a66258b008e33013485e8a650e32163c2df85bb11d2181c457880314d229f425b8b6719be51a45674a7d97423674a348b0894d3367c5d1946916151c66013804d14ca1bec86f8a690e3228b2534c6fb16023f347ea859f19be367436f8d9e8e331d9438c4a658c7628b606686c91dc523fe47f8d8e93c713f46c249c59b1e2e6466e8d9707ba0ffc3dc864f9232193c48f493b855a44e4a3448ff8b3e2c02477c5011b291b263648c1c91d3140427e8d8a919323241888a6b11a71b4486f872d0d3218f20f8c46f04e23f5486f8d7903e23f3a44dc3e521f5117e6bc845f0d1d1f3e3b0869f0f511e1e8fa851b02d2162471386d107561e8c3d387610d4a1a648b7863d0012437c22b871d215d1d961d588170ec236b238cd1f50a3605a42c483ab0f461e9c3b0867f0f0d19661888f9711921cc47e286eb0dde036c72682d91dc515163b28d0a89c714542c18061240901360268515004e1d8cae385b10e32138c464831114d61b4485390df1ffe18f427086990e5d138e02680270ec61c643e385450b62145485e961f245e041427183cf13fa30f4b5e83f52aa5138e271865916d5138e27186048f8f16c43c1879f0d4a054a2a2c04d0567009c2fb85b10ec6145491785e9214e22a42a28d4105651c660268111804e1d8c2fe961f0a525a12026c7c7009a009cae3811111920c4453586d121be3ffc31e80970d323f947a4880309f240ba0a1c59d185104463e390bd022201344fe83cf004e050c9ed88db0e270fd4534414393fa2194435880321a62184859871902864ecc389414398860c34621846d02851c66432880321660414435886121a6571c4fe923f276630d437986072be225f438c47c7822201344fe83cf0f8e1b745f647c7809a04444fe83cf0ca630d23d8c52d26b917ae1f78acc8223009c0888a25022201341e7863b2dde236c31d96ef0e0209c42f583cf0ca51c4e80286068bd721948698863219228fc6e48cf52b325acc3dd936b0c921c4a088c111009a0f3c013863b0f621f1c30188af116622e440187eb10da57c43e78501061a17aca378b208f8f1ec41e787c70f9e1404186841728de0fbc6b847cf99da35ba3e3c8651006434c80290b28f63372451d8dc687630fbc1f88cce822301341e781112dde0ec445c886d0f610ec608896ef009a0f3c1d887b1882e0c3417a8cfa8763009c08895c7009a2194434880321a61fac85981050df6437c1d883ab0b7e05a44be88170c7a1e9c33f8588876342cc7f283cf0f620ec438c80d301aa57bca378dc889b314044744111804e013493584d90f8e22bc45c880310da42cc3e7811111351f1e013926b09b201343e388d30f9d1366a9196990f0653142df816909b216246df8685019628b490a808b21c9234e1e78295028e226c2cf887112760e6c6b7489ba9722b4a3e7d4b919e91ec61e7860712761ec23e3d26b01661e0ca6280272b8e013443288691006434c3f58fe52166025c08283b1075616fc0b4897d03624fcc26c85891c4e129487e84f287630f3c1d885010f633c1caf78dc6876342cc1e786070e3257bc0c683b11b8d1c668028b188bd71024132900f075616fc0b491a51dea02cc09681b100ce53c417380ec809b17ac0264659917221b4a5c45eb917221b485e8ced1719013601395c7009a0f9485e85eb0c0a140432c8bb9176e2d044a686a516d623243d84659976e2d0432c8a0116d517ae0268027217a18142808bb10c762ee45db8a25055a2dac54882f529720eacaf188630e9a43242f5404da17a0134271c4fd174901360268606804f1c642718027217a1efc5cc4719a17a138c38c8d8f223a2e6238cc4e31a451b7617a8a6489c7009c85e85bb09c613e436e871913fa))) (q (ReplayFast.packedGroup 6 0xa12108c211057219ac12a42859e9e0a12248c4f122fe1144b214111822239da081c3bd020505ee006800902f5121638d91a2822312140888e8c890b121424884931cf138167888f05030e381273bce771d1548260fa8bdea40b01840b94767a446487c3b3520197be07d460251fd844208ba8fac55b0ac6065216fc2df22d547c617792d8a3c7083467c51d99a1e08346c051c184124e2427a487189e213cc22984cf00450dfe12e837e8b2b16544384a65879a2992170c3c5065a0b825e4c3f5179146f60b48f138b7e06ca4c8c9911e253a7e1e78e9ea35f0474096802283d3079c0f48854a35b2a0c0ae8a8aa353057457951a587ba0f6c542518f87ae0f7454451858be64902532ca6526f92f968c28be51611461617b82ef15752996a138a64a3071a7c5355173a99e151a8b7cb2115e61dcc58d51698be64bda8b3c5711641456e1cf8a88a2a30e6454550eba1d6527287ac69f0d9e1cd284dc3f105e254aa14cc757053141f61ee90f49d3f59341cf92369bd71dcc6f54b2ba93a2caa746d07d213612347464e739d0241dc73942df8d0a455c16f42f985f23a7c5675141841a2ae23edc6df15a515c693d85f10bce4bb43ed91732452135c2b8401787ae005a892c0f111f5446e1f48eaca20b1e0c318483b873241a21c5c83b109a0e2a86cc3d707424362802c59907f640127c2d0d32c4d1fe6400880310164324457891327525984302476d8ff23e121a9c8630c921aa4864936b0eda1dc41a94a5587ea46543019045115e200c52a485f87fe5bdc42f876b0ede220a881c26b004543f61d083cb082143ee1f08b46a1f30ba45ae4f6d841a3db2879c75727c943ae40a891f2bb543964e78d6ea1bf0fc432550d987e23baa86ac5f9081a55ac93550c7915a4334a4e8d52a16b01bc71d50a5a93a31e283ac7951f9924b61208ffa870b0fdc1c24289851224b27ffcfff1312302a513c155144d35366a690750832592c1808c86a12716647755075879a0f2c63b4b638b322d8c30150678b8a019c26248838652220a831c8b910da0e944ff504387ea2662819c4f90e61408e0f68d94a03b0414b834385873a0e12808c1551f094036401944899a7334c8cf8bf0a00b1dcca2a4fff82aa3d127fed2fd17193fde200934a9feb0ff49a54db987ea24141e88db90702559ca17490590c62414a864fe38736167c4e748f78e7229dc47b4fdd84d60d8273ac3f3147123661e783f31cea180c77588d91fd117ee35c85fa9f8b0f3451c4f8580da0e740cb42ff85fe5ae27bdc1f505fa3f9a1bbc3770fe13c9663f95f116a13c4e86490cd06e6508c0a392688d371bbc34d4f0f820e303a753d6d91b1d39d61e78e75283a506c4008189249939d685983cf283a063ca0d4e5d829e0fe46234e5187ee0834b1a4e4fa99e30f2404c80927d50e2e1ce838a99730ffc65c4e4b8a021bda721c0cd28f10d761ae86029c7b16c47e645378a6e2b4a6faca9f0b462faa1aec5a306b9376655985a31865372e59085a31b6535ae5548bff2db230d2685cd6b162e167459340ad815a160a522cb330b3e378234dc69b0e6523660c088d88cbf13fcade428f8cbe0a3a514c5ef1a151fbe3f78a288f830bd4522436186c256e2316c62d0f8136fe1f28df4851b0f14146490d8b2a243267bc3fb19ed1c4e1f987129b77009c2a34dad80a222da6a0c30f237900060f380009a330f748f14a778c9229da685c5c3280d341e1f9936e8ca70f743294cff87de50ca67bc15527f107be20481ee998b178c86c4cc187b24a8a64fc3f107ea0fcc5fb4c719ade371c62fc59f21ad312e1e78eea809b01345104c47821e484a026c9230dd201325b1c8b910da2d8a5f2c2eb158d2eee1f284f696cf0b9c27b4b6385e2523256fc3f105d65432565cb6513da2d8a53ecaf307262b92532c3cd2619291617c82ed192128a664482ed060a33924bfc6df1b29234eae387610c791fbe18682f50602318a3eec16f24891e161eb91ee8eff0f4477544f7a1a613da165c2cb08691d96ae28e3a8e4709247f344f7a66e13da38ac6df12fd1a469938a448447088c9a486810e5918fe31f8f5a8b03460c806451b817202d43ea435da33e359a165d4cd235d0a7e2ea92088527410c80e90628523175c2ea858481cf181c3f780e6846b145411481cf00f508a601a80310a95073e0298057266102b61148584804f009c98281cf0b7616fc01394cf0bfa02b43ce8083062a020428685292b9a372a056c1cf0b7616fc2d8858f004e533c1f08235062a020c1d480ad0c5e188c148934911a50a4604089c50ec908d60e785bb202507c654c859f177d073e01381cf03e2020a103cc3d017a33f200dc01b001a5a6430d41f183e2081c06b8026840f009c1d683a903e20f840e78081040e1a7c34c8793046a109c16580cd078659a43918e6a846b0f842fb84050a3616042c3420787520f84a6780ad0f0a1e7c3688a28815b1b4439686ff0c4a09a4151829f015a081a0f8c027039e07c40414233846a3974125823283e3009c1f081cf299e17f41d4834f05221bec28690df084e0f040f887930f3233fc6bc41f18df610d48d78033040e197c31381f11fa50a46532802707c249e40e7c027062a533c37d835d05ce17f486f82930d2229f427c850d0976128c6bc869d2d621dfc2ea85dd0b1218140a3954f1166) (q (ReplayFast.packedGroup 6 0x288c5474a4ba30e4cd43dd818f2c2128ce2808cfa93cb14045db49df805e474a4e6c2e7262d267e78b852f1f65237e2b18fbe8c6b434c51144b1852a058c93589f10bf217b444989df0126178428f86270c5e18d43be84e70961237631d854683c70974660411983c6046446f8501061a23748cc83ef197d237e1d588df01460f44380840f0a0224d4a20860512a20fbc35c88af16ca0c74a32495787de23c61e7893491bf1c0420788898fde5342070d2fd0ee62464813880301c23f92054c3f512e2164405441198232078c66188890756028c0138dbb11ae06ac66b83ef060e0f448ca919726ba4a842c785970b2213e43a686b919e2526c68148d787ca235c5b98d1119ae1ec497e864f1a05235eb7788d7060e0f448ca919726ba4a842c785970b2213e43a686b919e6526c68248d787560c1c17c48899112318c9438b7312e60fbc66b48898756222427387cf0b1e0c1c1d8899e911322242a388d718ca4a1c5ba93ff29ce165c2c886b919e659ec68248d787560fd417c830118aa0fd497e87731232409ca2a90d309fa1644acc8c592a3a3172444c3ab12ae5bbc3f98c6512e62dd23f9c2f90602316a17cd35d25425b3c5e3874d0c92218c27e90c90f764dac35487690ce61ce437389a511be27344f2411985f236ec08c83f105ea1fcc1e8919926ba4a848ca84f909fa1d3435c858f0b2234cca4d8d448fe71fcc27386cf05ea0fc41e8919926ba465427c84fd0e9a163c2c88d2d293634da3f9c2f504e20fc41e8919926ba4a848ca84f909fa1d3435c858f0b2202a46a3949b1a691ec61d585c90ec6292c3d487a3065a58e22f5c8af16ce4652054c3d1082e4d7495080a910c5046617a81e305f20eac05183e51b7609c41f8817d0f6206ac1e8919926ba4a8408c919509f213f43a686b90b1e16445d6949b177d06ae2fc83ab09ce1d84ab18df2815343242f540a382524e84a4080a90146175480081db2afe06aa3d8c2f507ca0eac13883f102fa0f44a5c935d254246544318591219217ac3d88119a972219440183f105ea0f448ca859126ba4a84324886b10c6394c9cd8fe50642027404c885504c21b1446888d7107e1fcc42c8513023117ae32485a50f761dac51942f985f234f420791ef05ea0fc40f186dd10c621ac41b8861111217ac20685f9234618ec93595750dae151c05993d91b7a475c63745eb881e47bc36e886321920bd41f892a10d72103c69f87bb178e1b5c27c84fd0bd634b2444c40f23de1b74432880316fa4fac63645eb8d4a23ca17cc1e3081e0be42f5831b05ea3e5a2f5c3ab05ea0fc427387cf0b1e267a17cc1e305ea103ca6882f9250e17aa3d8cbc1233204c43b1949109fa2eba2f5cbb9217232a217cc5eb0a8e0eac17a83f1250e0f4436e886310d6432443092fd26d636f43b482f916a231fc5e585c90ec622a4954917c85f31b74432880327d64a1c1d582f507e2465c27e82f88bd70eac2fb816912ae0f4436e886321924dac3b4920705ea0f441f8919709fa465436e886321924dac3b4886510060be485c90b30f62328217ccba511124d720f1c1e30e02103c47882f90a0239442f591989ca30fc42809198999b4a2c56f4c538b3e33d2478c1e311e236ec2cc89af874a273a478c8f103c60c341e8850128de294c380840f0bfa319462989af199a01543ac8c54999b198462a8fe318b926be18d85fd169a49ac7c589af0166317466680550b324e347c6806f0b8a3162666c7bf0a1923c60f188dd87a214044a844158ec6580a0f2c2ad1b8d078e0f18b1f03c635bc0f185fd0eb201540f28ea50dae33ec0838863106e1d646dd8e51194d0796083886507360fbc1e8901503ca1dc468841e5881e1d646dd87ef063623720f1c73b03ca2bcc1d296ef03ca3a341e885fd28f61054431886510d6432441790d310c2566495c80551ae2078c30182ad0b46334444b8ccc83cb1cec0f2475987de0f441cd909283cb07943ac8ad28ee30fbc1e8947b2c9652c499a864910c61aa4864936b0e721dc4470475987de0f44207839b020e51eca58886310d61ae432490c910c24ae46dd8cfd10ea4cd49b582ad0c0a168c36b86730d521ce427c88f30eb21a9447889cd1175079674681e507320fbc1e8840f28f6592c35c886310d643244308b210f764bf430286d71b7613e4ad248f3862e1cba0f2c3ef0736041ca3d94b110c6219443590c9105e218495c8dbb03c632a40838865100607944794e858bd23462479d3eb1771079e2d1935483cb17f4083886b10c24ae402a86611b76218c41b839b07de51ec35c840f1b92167c30384f91af60c5c352872f0dae39420f1c64907a21eec9b58605055a1b8c37087390eb223c447988bb11aa079c0f281e31d0a3ac417580d505053a3668b8e8d1e9e0e6c5724f4f87de0f44a3d964b2962218c43590c910c23e3c6dd8f4f19853e3e97e92b915d93d3e1f78ae518da192435e8d3f0f764dac15686e30e721d6447889e911753a3639d8d3c92c30fcc4b0427786460f4c432827710860d22745c6f10e6527e619183f713f1126e2f4849a84ef218c432885521a609da139c2730fe139de9c492ef0e5919ae7f392ef251e4bac7c74493a3d6470219bc0731c810cce90a8623224d0ae60ae962503a909d6191820d293a0574b12425584ba1b0412a833304ea47c212ad38f066e) (ReplayFast.packedGroup 6 0xeac3c194fb0f4a4fcc71384f309da57f474945378756248c29b8a210dd2234a0c4c5911b7a3fa445c815d031114de2df944a89a33cec27d9322896f07ac5b94045808a44940dd433399ca27f45b9432fa35e06d20e0cc55079a063e18091e8831321b40e040e599862b4c02a832f01ca062425b83a907be103c020934b07da10920c4c4b7075214dc26885a30b3e0ccc2b284011f4e063c0c492128a6f198462984d18c0622b4866853681cb015419784b7299e03942cc90d7199d12de31f8bf7096e2cdc49d8bef0bd2134495c860317e21efc6fa44b7a7ea1d2425b8bf08e9319840138bef179e167c15688af21a65bb43a6802707520f7c5f383fb28aa1da4348c369084918fe1d494cf17e22f9c0ba81552c8d15965ba8d050f7e33ca268c93b17de22b445790cd1a32334c25bd00517cd0cbe5698055096e2fb419788d907e60f4451c8b64896f527c62990bd17da33741e88c5723d1124e35e88f6865f332c1fc90d72696168c2cf832e86672da444b8b6c865f338466d889719bd07060e08cca856f0574406420398ca07ac68841c199ae43dc62a4119915a22bc86490d325fa446462a40a39a3222ba02ac0a31366015466140a380aa046466e4055840601540518119065e0adc69183e1052a058c20685f92bae49ac86a9523078e1a442b24127824e0fa414095d72ac62e4434881c1078e5314970862709ce488a197c0a31a7e028c15b81ed1a790ade1018055014604649958d228407080c02a811901460adc1978493052a051ca3985470bf210342fe844523461da434184392aea50c437c833309a25a5c69b859123de17fa249cc6916f234a428095a928ad0cbe10180550146046482c8d22856f028c02a82030232348c460926b2a460eb4273869f04021f1215ac749065d080e02a820301460ad415b84391a7a39c49fe81ed18ed0ade1d6831904650ad602a8203080a0eb4992899d275e028c15b85d50bba124c11187c50d4a1ca439282b526bd0ade02a8203080a4ebca3985470146077c05982b7133a3e1c20280a32aea3ad410680a118cd0ade5a78b8716ee097497e891d056d01560518ae500aa028c25b82030c7e0f842fc8269a33611142fc840d03ef532413481f68c7f12dc02a82030bf2513c18a83e1168e463406b879301024d244e242038146046469140558146046425b82030c7e17f402a85551c4539c65a781eb1709015602a94cf18d22de4a478d289c472b942fe80550b322df4335d3ff18d918fe24c8d228b17472c4c38ef0896f028c10184391a7e12dc69e44398a0234f2210c63f03160614784441fa88e0a4eae08ff88467101421042038232028c69184390232028c69184050466267414982f30b16080c1174293a476547c7fc91bb1f01080e0f98201040619ac005800d0c4e107c19782928b171a9497780810ace579c394901e8467028c08c8d23133a08ca2b3c4fd1a5912b67118e7103023832149d2c9040508ce111928f01021a943e24223842a4bbcaff41ab8b76159a051d1d30446162c91a81190446474c0d588c111de028c09882930b1e0eac3b18a7312fa0c748d1944f0f521a0c35384b5095a08ca149c8c111de028c09883ab0b921d8c539897d063a468ca2787a905261a0c95e40a393e2151c1d580a31732363c87188af1b7906ae11191d3035648d611191d30b1648d237bc6f716ad48d608c90270446474c1d584e711821a7c3e7829503420c5c72447e58fca276a918c4fb1b0948b65cc880328d2363a350c6a12a8d489663c80211aa9488628093d30c0a1ae4457972521cd19b6a24942f012e19b290bcac1291e2c9243ec50710f947c67ab93ff13c947be45688af1122200ca288bb127d632828ebc4fb0ced474ea708222a04f36547c7c1eb19111b962c88d8e8447088c7c786e4a047329c6e38fe38b224ffa372c1190dca408c6cb46e58232365c11181191fc61b92758c3ff28aa461c3b5876f0dc23ac27f1cfe30a8e0ffc6a9877325fa0f74b7b94531232193c2cb84f921a6363c5e58d849fc7009c1ff83ab191229749ff8a6d1b1e16743a6864f1b0a58f43dc46e593661b927c7c40527551b965cc8129290217541f383ab014655f41e086e48557225c5cb422382323f8c4d98b0113663e3c5cc91d3204e198401383ff1b1e32242cf82ad07b6461c4569045106e1ae4644825d1aa60adc059831704460aaa1b4c7a125520da28e9c9b320463e3a8e0c59f1c95136636084d8a32f225c5d2517fa6c22eda30fc5ed24c2187c0e34da5a17a36928bec6890f3d06e62f490db088e06e4a7951279e762bea6c4c5e91ac634646c450939b3a3a146d14fe7a5fa2bba7f1c1191fc626cc5804fe382323e3c4d98fe313663f9c813cd91200a354a7f3c5e91a32225c45781e71b093f8e49d8d8e9f1f26cc6cb41e385da078a7c5c06f09fa03ba758d3ff1d613d3e2838d629d63180c45790d3230e0f7482287ad202a19e2746c57f196139462cc8591164d217e2c785990b2e358c58b40f387fe09741ec8603230e5bdc82288ad115e22e437087730d862154401901510be03cc0dd4ded8c9237b26f9c4fd27f910be2298451085d330645781e6997f0f943d84c5994462da207fc64d024a03fc9174491812e12425d9cbb30b222ec25aec3cd05d62d72133c26721e12f2e2e28a2296cf163c2c885971526)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c2a268c1430312015426848d78dae43aa386c7a10f461a942e844d196c63fd460e449d8aaa0bde0ba8ffe817f050c0c48055017e1274580870d09a20bdc4fe8a9885ef0fc417b86370b220f444a39517097221940e981d109f2200c8699015008a2d9a268c3f115062ac426883cf128e07044a888650b2e13e48698bcb154d1c36580949f09a21c34592859105e218da386c70d0b222c62386c2f70c6d13461f88ab115560bdc1e89676893b127485e8ff507e24ae445c886d128e45e45a482e709a112762cc90bd1fea4ae459e8c25115e22cc2bf83dd1006434c43f8c1f037606f43d787ad020a025c35c874d134e10f42238c1b09f601cc34a849c84072a94a4e8aee817f050c0c4805511ae080c5f289b107e20f4420b886310ca21ac866880321a621846de870d03a6074405f8159136e252447d8a98936f0fc41e8841710d621846de886510065c0480a804515091c363868ab093632a943db8b0884073fd410148d791ae3fd45f288d707fa23dc4db949f136126de2c8863693632c94b808ac091ef2c240f58aba91af080c5528a9d199a2ac2101c203257222bc45c90d310da45e46128f3b17a91ed657a95c3164d1c966059005184d050e0a1854689b32d848eb8bae828713640a1471f8ff206ea31eca371641136602a81b19c8606220a1c1b1031201540a184d8874f1a6438f8725257618f20a1c8f7250e297401394cf074e0f7c61a8bd904ba0f6c3da8c3d07fe050c456958d11ad050e0a186028f6b533cb8586a50a0e22643a687691fde5bb439589070dae43243da8c3c91ef4a1c01388f6910b221461e46919876392c5ec44d98362062402a869109b1263639887330d3228f246bc8af27362d02455c10508291a461d483df004e1a4421283c11156163c3e7952d0e9a1d8c46b8a6d168122ae3018fcd115e16ec9cd8b3f010242d454146918cc222ac7278603115e434cb7b8769004e4fd41d483df17b25bb43a6869089b3533c01384d911ef23dc5ec491d98a22d2ca478be289b3009c330891d131a3c5426c88d6931b1c5461d491d98a22acc62291c117c523de9d993fd168122fe12e82ef117e3cea442c6df187502b68a280ac89ef0f749f88fe90c0644e402244d187ca0f4445788b9295e13da0e0cc4b072207020d8c1b10a8d0be612e82e9270906c60d882f9066728040c441b189a2062417c81b1110a0eac2df8a5d11a6363c6dd83fd1b2e2e64644864f06661ee2442cb01110a225c28a85b10bd223dc2d18d8491ef180c457907d173122166c782ad245a22ba0d8c1890cc24fd42f683e71b1e221480783ab0b7e04a4b3a81c90b3a02940b281b123563612442c6611b1e2c042cf967485f3015461b805503120be46dd8415020a198460e888510ca200c8598b408fe72f6c2ce8bd685f301540c48c1d05f21fca46bca9d0b3e2f6a469d5c70f06248c51086e911a618f434f879e910b2b7c5ec42f9a7ea17b41f38c1d004e59cc8bc886310d643244308885201e0eac2df81290392029405581650362015c03a94fb0ed21e0c9b58c4505f230ca442c885115730d42cf8aa8910b181c27e8fcd0b7630a23f9c027168242e45ec44d189a2151a3a4c58f0bfa2c1425f85a313851c2e5df859d1759134602a818909a2365461d83f105ea5c0c0e990cd10c645e2268c18900aa13443db8dbb0e151c36541911915391c2e1f8970117b118fe2fa8783258a16c420a84e322b913460139026896f13ec614420384060bdc1758be0840730941778bd48313039466141198b3a1342072c0e500aa062425b811926562fb410181191b760e06ae18cce840704645fb8d111b76140430288ad219a527466c411982321c045f68203070252f462e8d0513ae22f453684fd0e9a5c2c675438198b62fb410183ab19fa10049ff864f0f72163c199c76913b21e8a17cc59d26a9080e29b8b6a823318fc19982f904060e046318c5d0a02181452e81190a8d0e069ff83810b1e13e40f58d0309fa358c678433386660be21c0c3dd0c0a19dc45688af1006434c66b9449285e09e41c043338e16193c10193a928d619cc20083dd1362318c28087f90db25a8ca20944928ce1afc012810d0666146c442470b94664ff217cd28705f118fe5e781eb17e914de1ef83ab02524ebc45583c125a912de4ba8188856f140415b433398aa523c66b42f9896e2d320c4c0e500aa06241998cdd193e14dc17c45eb8e161c344db45378a6e0f441f280270bd61c044ee802711ae36ea2f5c7b10c7d0be6199805501ca337464f8bf707a20eac49a8bf52d7a0be2199c05501ca06245f68cdd0666214c67a85379b760f442c8830723d10cce6dd83f307a20ccc49a8cd686670f440ae83991a0d07061e883e50bd6180a0c4c0e5297a06220c7c3d10b22063a0c4c0e500aa062429b81c10e0233741f983ab0fe633f20e0ccdd07e607041f982030fde0c6c236897126ba0ccc29681291e3d159620085910a224114a2a93f125061b0c35e876b0ede02d44da453780aa03940c483ab17d22fdc64f8be9179e5c045fa900b05f10626a5e818883833174b808d0283132fb466e83ab031214dc2a381c10b22165c6758531131a55620e0c3f31fd205740e0418997da33741f983d10fde12e48f4841725424d7427c858f10c61ae43a690cd2162051c2b28547031218fe49a8d028acb) (q (ReplayFast.packedGroup 6 0xac2049291048603fc4e1805f2c31090e19880bf00521d8c118801100564a44204960704d60f143ce8243026e0dbc147872d05a610d2121c0b11f2e3f3c16082431ef900ae2f48453027244fc0154011866202fc008802881830fd452540118bd21d8c2048011026e4fd414684ad06da581c94a826c802317a43b184090182004432681dd07722172008c5e908125574a6f829f01620f141df954113b61cfc94a8011288613d2060c5b101822e02164d2950a820db2162ce811ce641dc68e906e85830d341ad828f222109b6b228550846300a4a4f826d063e00a419880bf0bfa0f7c1d496d104623bd49358331017e00a42fe83a9046208fc3b183df2da23bd4204961b10ba1774a6f81770162017cb4b873f078a28da136c0290ec60cc405f84090bfa0b0407f88a910ba3bd411f94df03be21f405885db0bba09b42a286d52d2d0b062e29012853f21f477a824f8a320494211423f8ec610242fb85b101fe3bd4386917484631d8c22988a9027257f42e2850d113903f63b086f32345034e18380a880571024aae81d880530cc405f8029144a3fcca30823f072203f417382c10102547c352850700560da49fa85471f024a3403c824f06b20d9c7be805701a642ac118902081a7176c28386a50f361e542599539053e1c6c3478a3c805702042838a250812034c2fb95c70b762e040ef803500564fdc51e42c1858203f4173823f07220cc405f80291fe651842fe82c50bee151c2e883591f990b1619880bf01fa08fc20481df05870b24161835704dd0b0607e823f066202fc01486a50495093e2048357273e0b12125c4091c763f3c11e82491f0e3df4160835681fb0cc405f8029144a03f4040869b2b8e0d4406940fd805217f471d824b049e17dc07e8546849f0cc405f823f0812077c0ee82cb249e5862125cf970d4a093c7e7423f866202fc0148a25047e092c1f38941066202fc0148a25047e092c9fa84ad0f560da41f39461081217f41b585d10f9e081410a82c129ea415c1d3821f27390dae19880bf0052289411f824b27ea12b43d5836907ce518420486a50a0e0dac3b0875d14d61cac51e95ff0582087c82b436b87ce1e841b587b5040a54b4aa0832d14d657ac3c5424b9f4e092c040951b0d4a141c8a9952484973e9c2fe8e3b0496151c22580fd8ba203f47e6444b8d4a09461288fce849738ec7d384090bee077c1648786847f0cc405f8029144a092c1f384ef0102112c19880bf0052289412583e727ea12b42a38409047e39aa277c69b233a1d74196873e847f17f428385d1047e1f3c34c88f929d2543c722875d2a59092e014844b066202fc5128fa71f2e092c0698e3a889700a40d580811f4e2ca47cb43598bfa12fc72885910b320f445e48af4847f17f411f435187ce250211fc5d11cbe03f62cc896e81a71024040951f2a36537428381dd10ba17542ee84ee805736b44a24029847e26cc19880bf202600a418f80d31f2e0f9c2f68941290238ec1ad82411ef900a62378331017e1024138826521da562c013835706b20d447be8f171fae00a440c887700563ecc225885d29ba03f413740d3866202fc809823f1366102418f8f9701a60b2c351879d0a8e24b47e646a38d461a7420485f72b8e2e040ee844b249e35e4b0c8e452a1e1ac46d684bb09e10b2e0628f9708123f3c165824305a20d5c7be40d383be076477185f729be557405880d31d6908fe11f8fa7066202fc2048b4721da009c40b80c3018a0b24add8b4da8fa3e1a40bc40903b2537407e8816968f08fc4d9831e94d31e5c1b6423f866202fc534823e9653092c71d4a69881209941f290ed2b1621f406180c51dea56ecb47487d8812581c0ec423f9f2e3e9c126823f04963f3c7be92e31c751f9643e90488e47412c3918e62895b0f9c06180c5209a1f92210c42109592976b66952c925b16644964a37a2520b924eec92713ba060453449dd9e7e094470749d795724bf456449c59fce2c2a4b7c5910b2e2c3a496c591242e2a4a43ec92d1d291a6e283869b147a21f44b749c3a20655ca4dbc3c5065a1bcc16e49598a523f024a1c3c512b11c5627e8c9527fe2e92217c5150bd241cc266842e8e1b133c30d44ef806a13ba1bbd2532b322e8a060c51501810da6204894327ea3bd43d5861a817f0ddc05f8143031201544ba870d07520f7c2aa8083084a0c5438a83c10ec62ca4a9683690f6b189c311878a8e2b15a46de88ad219a4324ac18aa325fa2aca386c055031202fc1bb89750e1a560c86688ad1e0e1812386cab103da2aca2b4c7b51555108ea60836c8773176c09c84530aa10dde0a181891fea02fc02a818902860ea42cc83df0aaa25d438a902506ee108c1dc8b3b17a603cc60c43b9a572218445783f7200a2f8c5a5825d07b64e6c19083b888471d8c1d483df0c8604dc8e4836d07820cb421192932a0a188c3c587a086ef4ae445790d30aaa05d42cc85fd06ee2f4c60c96ed2dee1d343b4870c86ef4ae44568891115e0fdc8028155188a2f8c2b48f5b04ba0f6c1bb47158732166495c8715116230643fe90109363310c79d8bda89a3305c79d8bd28733305c8028c50817f06244d88a0109a201544d880bf0286062455189b715561d8c1cc858f0b2e2a9c352879f247256d21ccc3f1073126de1f8859107330e643bf49b189a22c0247dcaef2b86) (ReplayFast.packedGroup 6 0xa3c198829f1822151c20a8897020a2cfc1d289c0853f0fd41cd8107296251ec1a99334851f266c4ca89550f7e262a121c1490b3e0a7c121949f1b1d090e008829f029216642cf85a3051e163c0108331017e090c15582c11aba296c6ab42c18b46167c2cc858f029e467c406880f09f2200c6c482c085572e744698ba284870a7c0a485990b3e168c008828f0f660aac6aa8b8904861efc6a842ab853e05242cc859f0b460044147858f029e467c406880f09f2200c1608d8905562e72160cb9b27d6322a147cc1f1836225c6104149858205241f9899884f319248df91870ce61ce4354877a82930b0414f802100220cc405f90d702923574378923f093a355a0a4c2c10c0622bc86988ad219a435c14f84011fee461ca2a83730ce6052413c949f18f227ec6aa83db2dda124c82242798662434c4018c7917120a3ca248279285d0b06160829f0042004419880bf05a630f490e8fcd0f2a268a169cc2714b60bdc61042cba43a3f348c587810ba21e4451e950a85930bec4b842c1853e00448218c1c853f00841988ff3017d0a3e33990d324a61ce486983dd285e494c80a88550c921aa4441423196964fac5f1402180422c7c010823084ff0f4449a42319e0e04de30288af21a63cec55f4021826e00842a38599060600842a38599026e4ae486b88af21a63cec63e4021804204dc3308c7102ef05dc0f58c7c82ef053c280880c826f04dc0088aa902ee00445ec8f3b122621b47878c1c82ef0084008817715622f841188c490b324ae445887fd2022305a118c3db002226a419880bf0552533c3308c511e2a310c60b8603208a0fec45786bd230e515486986732dda29dc13f41f1a02213420bbc01103d62f62010c01103e200840bb8ab1158e2a6458483db07e6241486690b104622ccc57d8b2b028e1e0c9628fd9164a194c1be941a846336e457d4177804207c40bb8231051e2f145d083f326950a3e46c8da30b32435c6ad4231802207c40bb8021184a31243ac8c1682ef00840f8813702ee08c45d041778aaa236449d8d9d21261d8cb0f88af03ce362a09bc0111875008601081f100222aa455f9429160100860f88021026e05dc1478b5316b60fcca8b96e282ef23640bb8c8d0b32435c63c41779e7619dc48884f910c24ae43a48602826f00440f8802105822f745ea875917a500860f88021026e05dc1478b5307a20fcc51c8b50851f3cec489886d21ee2e620bbc01111b224ec0bb8c930c7e322a0bbc93b1e76244485b9467020a10546c74137804207c409b817714762d4a0bbc4012e022e6209bc2cb020a10540bb4021802204dc14f863f16822f6479d8911186a42dc0104137802207c409b8b3d166a0fd4b804137802207c449d813712223cec4d88bd50ec6587c25b8938826f004485b886128ce22ac09b41f1851e2c7c147801112ea07c416982c91bce166486b8d8285a70e6462441f180220a3c16981f112760b946578c850bd2346430c41f18606168c0f8889717590c0e86b8d6e85cb004416982e50ec617a4b0f8d19101e22bc8cf86030b463592172c93b1aea54648cf42d3969224ec62187630bd2587c68c8cc118610a3e4ba828f058707ac55f428f851e0b0c16982e5060632dc2cc90d7190d0c0e3b18ff716b60b2c08294911902508464c42e585ca3fdc7468b6085cb2d6c49d8caa85a70b0c1698f3b1222218495c8dce85a70b0c14782c988024d2c2a342c3851e0b0c1648b61127632c43b185e92c3e14542d8907d1dae46c2164c2c90ec6587c20a810505962d44a108b5485970f7438f42c985922d6462f8b50859324ec63f814f233e20348fd880f0e0a1102161c28f05860b243b1961f082a136408296db1002200c86688af06b90b2679d890712224334430919f055a35da161c2c30ec6587c20a810523ae0f6c3fc81bb17490b0e79d83db0d82241c82290cd0b3e467c6b4428f80220a3c1608bdd17a640145f142c19e7619dc8eb891109f2218415692b90c0630fc5a2893d18590a3e008828f166a24ec5ed87630bd2587c28a85b120fa2f5c45784fb0c090a3e008828f0ec6587c25b8676853f004448e428f96820a3649d8c3484db0044554424f91f62c12125d0f718f9090e6ab8ff71ab908fe5e095c3171d08c646c83f31ade3f145af417782ee0ab46c788d9171e2d6418190ac82ef22b445788b9219a200c436919f02ee43dc7924177a44a2e2209bc2ad186904961f983f915dd03fe2fe850d12b100ae2f691dd210500a67228a3d14d64aea008c331017e00441f2826500521d8c2048243005628943b1840903be176c80985c52c2500ae06180c520ad00460148231066202fc3b1840900220494121802b116a0b0a015c331017e10240ec8231066202fc01484090ec600440928243047e4a44a6f824b01fe05dc02f802b252a09ba015c5e90a9e04dc015424b805208c419880bf08121d8c008812504864a443ce824a824b1d8c1278409048608fc77a8124849f17a412741258812076420487630486537c09292950592550407f802300be3b841724125a9be102412185e9293e00ae05881df0bba285a008c011005217a419880bf04621d8c204802b04863bd445a864d0a32049407f834b03ae15443ce845109ba0e3439a42438bd2114c09c913f0aa25574ae7402b866202fc20481d9066202fc01487630022))) (q (ReplayFast.packedGroup 6 0x6860d0823904e6094413980110756163c10289e50cee1c2a139ca5b176509462a38591049f07ac5df42398042068411c8ff3048b07ac5db4239855208e40f58ba1179a25dc1368d6e84730aa43808b99171a25941368bb8834300849fe850103423fcc11c94cf2046151a11cc02103423fcc9fe93eb1002539c53686490d7a432486685011a9629446e3946b010e4ea43a785230ce602d44da885a83434fac4058913100243349fe89fd034223bc52d8d53293a36420d0d0c909fa27f400883ab11de4db46cb946b0ed226946c2402180422f6401081a11fe608e40f58b48847306847f98021291e30ea0d0c02103422d049f5880310ca307418087132a19068611c81a100220eac010824f29ce523c1228c251d6625ea127c58f168616442ce8547040a2cfa122ca5b0a8e164461a4239804206842c7801107562f6c59a87f317aa16441ee8547040a2f8c1fa86532d26105a102d5c70f06081491f41a180422d0401081a11fe61a4210fc9b510ad06869ff81a0840b561c37941a180422f5400883ab2a4e2f4a0c7c15d1a0d05262a982270d021312096c74d1129038683e88ae8043004401083ab01fa49ac06180c5235e0db407092e3023a1ea2070c02101c249aa092c31f2ae503f63ae80fc81c3008400883ab01c227848d182cf05ae392208ec1a10529038606180c5065d00860089287002204940708021081250041d581490ec2444c7d38f7d048e08b47e789ab1f0d038608e812d03362172010c12500221024a0080210a8e163c2e781a122ca076430180c5117221b44578803115a432400881a70b9e163c1d592b11fbe0db407087972a4a279a092c0110812500401085470756063c10281b5025a04947d38e3b048a3df2102c58f0b9e180c45688af11724324401886d01c208147d38e3b202608e412286990d3e3e1c7be92cd044d08168f695ff252a154c52c40e18e2a0384a248b9717862eba0c7c01108120eac0c781b503660474096836306aa059c01181b984d60f1a0c7c7971f4e094471d414986da00cc092c20525521ed43d240e181c24bf46768d8c81c331ec0508b8a8043004420493aa8023004419880bf004210cc6dd8139024a2684070949f0ad216446de88ad219a080c0c783070c6d03860108125066202fc4d083110e0210cc0138dbb02720f9413880110372038410f81491515087e09c8021024a0cc405f89a1004e00441388dbb0e020f94219831103720384ae18149153503865598aa315060384054418f95665a845514125866202fc01084331b7604e400890bd031e049410f8aef056e2c2210fc9fd04fe2a620fdd517293906e61018a8d122a203a0c7cab1154a2a8c4ab8a82829327f41274139804242f40088331017e00842198dbb004e05d409c82e71312166495c88b111721ff4436948d2022302a09cc0110042009c0ba8dbb066202fc219813907ca063c04b8989257222bc40181491fca1d6459d418f88160f9413282a30e4e0a7475694f51bca576417089b703f60d8445a821f241e27720a4c915167904e601080111b76009c0ba898900420cc405f8dbb0b3210cc00887250eb2410c60c40218272163c0108331017e3fcc0a480110bfa063c20586f114b6462c9eb921d0bb61e0451e94a31b421a7c2a2872b0e5a12fc0dc84f905ce12e20c7c0210292004419880bf1fe6063ca4f8b2115522c045488af31b722afa0c7c139031e00440a485470b2215a2121ce51130506e655585911559063e09c858f00420cc405f81b90486342c0108331017e3fcc09c858f0372090c581818f02920d0c38082a9157a24c4578826da4aa1dc410c8862848717b41f395c70d4a141c0e3802b08c212f422484eb14d61caa0dcc18f0272008419880bf1fe605240dc8b272d922c2c57e865319fd06e619880bf004204e40a48ff3160206e4121859d04da2b02121cabd15e236e454741b9866202fc01081491fe604e45808401234a163c1218a851582194ca1681b88487090c136ca931b722bd2121c40103720b9ca868653152106e628386a5066202fc0dc872f0d725acc4c8890683731b5c9d493350c9e45420c7c14904d904e60108331017e063ca4f8139066202fc00880211fe606e40a4818f293e148413982790485063e0108331017e17f40dc818f08161bc4165418f866202fc00880211fe606e40a4828f04f22c9c5858b2d031e2b2213cc603115e434c12783d12d665664686864915ee022630188ad219a22bc200918728aa021c1b990150d5219cc3b5856111024a0c04484ca837305240108331017e3fcc0088a5b051e04943018fe9115e434c13c8b0b15922bf41e8863703721dfa13cc603115e434c092855516020f44b5995991a1a405413c428f953a2acc1648aa484e7469454e8ab3154a295454142439616253c54d83f309ed06e6b59837504e504e63b185e908164f5c90e918b0bb617743c08a3d2946368434f84510aa213d433381391fba02c20a4c0210292167c12181b9293e0a3c1f983d1147235a2147c59f0b32004419880bf132a304415583d1053d06e612181490b46167c2cc802107a206e446c83f314722e3c8cb85468373168c2cf859900220cc405f828f05560b045a28c2d18260fbc1cd8107296251ec432874d0d72200c0dc42c18b1e234c44b8dd88557311452d8c3e851f00442cc859f0b46) (q (ReplayFast.packedGroup 6 0x46f4a7d8793062e315cb1f87228253007c2a385910162040e3ec8054816335fc0588163143e4002058c40910ba077408d82810bb6040a00fc01f025208c40588c5d118256d463f40b1803e04a4177840d0bf20c0c05093ff0b1e363c1d681dd03be3ad404580b1232600bc0da4303803e04a41188b6d118256d45c742ef846204a46508bb1217233d2118c2310252007c97c8c8b0c76151c00f812928c2093cb449022846304a400f946104620bbc63f8957195d0bbe4b9968907de35d2118d4610343093c5ac4129825218ec00f4129803e10342fc82310342151c6de88ad115e2244401964d02520bba0d0c01f081a17e418181dd0a8e051c0d08dbc86072e64118c01f0a8e16446de88af100608c4b2683cf27fe0154010946118ce31d417dc3ef126908c62a38dbd117221b411889ed171908c62a38dbd117221b40108b4f00320fbc5bb412983ba051c094401f8462007c17d830300aa0c846e48ca1014233d41ff825d05da0eb419a8fa6864301541ea8d9f19be322c1ff825d10120c8c6aa430385f608c400f8d8f19425a245618dc685f708c400f8dc9070e3282118cbb1003f08c400f911d05f60084a398d2285f7008469c80210b2219aa177c0210a8e3f8c634401f8462007c88e802105cb0e1c636401f80420b94177880310ca007c65442ef804234fa172d64d27d631da118c2ef05ca01545cc947304610bbe1728055081e401c5b58b3117190b960108b7d226608c611887d885c32e8c97e8b88859f2e1c97e8b7685974bf485f89ec84e729846de424b87262f2211fc1f521f108c62c8854683f74bf46b741a1915a2244094c44f28a103ce72286b6808b22b445790c921a6275c97e9126804303cc0d08045066200441d5802102860154072900b03f604a42cb8591046208fca99864310a607cc04b824b117e309211fcc1f18560fc49ae81eb0e9a55646214231866200840a180e500aa00441d58045034203cc8058231025309740088603115e22e441790d310da2b7c1ed96ed27fe1d3459e93e10bda0f9c09493a283f70cc40108055008a03cc80581a100220eac0a180e5047e180c6de94bd0b2e163c0fd8c1f188a30ac1f885a526ba1a94495423f915a22e4864886d15be5ba2118c591297a307c85c8b4283f715542c88279188a26c417786c10dbe0ffc1ed870881e725d400894bd066200840a180f30b22165c0d0804500aa03940088c45185607b462185372e1627645a140f3802214dc19880210286180c4578803115a43240d0804500aa039411892fd01e62cea0d0c045066200840a1805501ca00440d08bd520160fc40fd8be307a2465449a859117c2214c5ed41fb86620084072804500aa06845ea900b028607b405441a1808a0cc40108055034225d45f141a1808a0cc400880210286015407281ed297a14dc5ed8b350b223ac2022c273059607ec11f8331002201140948021028615540d083310286039400883ab059e0f349b242cf8b22165cac187b7101e3e1417042cb83f608fc19880110042050c07294bd2b0643344318adf059d06863b18853034108fe0088537008b0cc401080e507fa00441d5814303f608fc16585970b220114a5e8b9b174e0bacb80935d177e1d34aac42e19b0e55646ce42cb847e07ec198802101ca0ff40a18fe90c06057445c886d15be354a11fc011278a08fa14fc74d29350116198802102861644072801102fa0f740228011297a363a147d0450d860222022cadf104a011211fc1fb066200840a180e5002209cc2c894bd114608fa139c331004259d407241fb86620084072801102860a7c0fd885304e659d20fdc29f0662008407283fd0286004416582e1297a16442aa828f18fe07ec65742e187fa3fa4301815d1172321463c886d128d0b2e9e28010853f0cc401080e502860044a5e829f2ce90aae1658d54853f1554155829e85af14045e6424b95be509c5ae404587e6241492690cd03a607a402241a185ae18142a388ad11724334436949d1ade092c2a3949d1ade07ac0d042d7a92214a2010c011297a0082169c8af1172434c436801907de1342167c2cb1aaa27ec6ae83db0ac90b2e1fc95c302ba50f46cf42c987a224d465e42c1a50e0042010c011250e0082155c5912b8631fa14fccb10b2232da147cc8b0b22323213ccc430b223122128c5eb08d906868528c8c82af0f7440190d31f2a06ea010c021034209e40ab87011fe62d5c30188af21a6200c45689fd07ba512464581bb0f5a1ebc04c87530a4e08e642d86ab0d8a20fc468415784f22d5c13c8021034209440ab85470c0622b4866949d115e434c6438c850a024f4c92983dd0c9202220abc251004227f413c81a100220eac154855504720f7c30188af21a6200c45690cd002205f4929942f07ba51249cd8649013a02641908157190e31fc2009455230e021c1b9874f0172000a0abc603115e22b41fc8fe927e2405442a81570a36502a128c02104f2068430188ad219a27f4128827f8a8e527463e42798042068430188b910da4ffca7282791fe62e6213cc1a127fe08168f886f7176d068601081a116ae27f410282510a8e09ce2c88ca084a3533c6444205840a0cc4008817d07ba329c2808605115a22bc866880321a6519c929852d137a32c41b98045010d08e66498c9118f23e9c2808a050c2d08164fe8ff31911) (ReplayFast.packedGroup 6 0x158442b42c98d5e1b9c41588e684ff000c813416180420f4449a8c7480070d4c1cc800302c20b241e8830307e6000c49a8ca682c30c0c1cc8161000622b486690b1028e4b1413f430380060cba0b0c3a706a60e640018161059319c430284fd192905861a9800307320e9c1dc83f302c2218c43290cd2192434c301959905920c0c3a6836a82c30f440b043b987a2007c5f183f50c0a24d427e8be10ce22f5a1d3c8af21a622b486490cd0732000c1a9801f07a20e9cacc96b30e9a1924ac8854719520c0c04443a7917221b45f196932d9d0e6600f8003074e2f6401083b90732203a1dcc60500420f441f981d301b6105c1cc8864876b3d5c30243a7800600844578399a1a609b66369367194105861f988da800705841f983cd06a60084a72830110c6219443590cd21a621848588147000612e431b92a109f213f42c786b904da4b1451183758a8e0dbea4e8d5e84db42c40a385ed04da151c2fa87830b0e4fcc28e84f3015616f469693671b5509b6a4e8dbd1ad1000e0b083f306020d4c0be802106de151c9ae874d2b220dd418083f325421b0c1e694e510c607a49ae81eb219a074c05c90b121924d949b587bb04da1ce400143759b921d5c69f436f82c20fcca728863219a42c443290d3079a0c041b785c9233218dc27c9717144635ea1b7c16129ca21ac4308dbd10c6433485883010c6e5c5c6e442d38eae578a0b0c2d306a6007c1b7816109fa30d43388c2882c3008400f816117fd0dbe0108bff0eae14ec60742d3803e4ecc169860486930e541a4436d89c2152a1b5d5910a8d0da61dd882686c722145f643619b3e4474695435d89f219049184357a6ce2e3a1aac919101e22bc181860286a70d4c5cc835702c50d4e1a989fd06a90d6652d854686ab0d4c00f8bd912e60fbc607435386aa0d4c1e8816726ca2d5c5b594e510c643348588a5b171a05742a3435580420d545cc8d2306af32249fe84f913c644743208d8e86ab007c1aa835713fa2f621abc35513fa0d5400f838718790d565ab8021079a059c180936517722df44b287f686a70d4c1aa8b9906a70d4c4fe801f17b24ecc9fe435386a6059a1aacc892d1236521a9cb5713ca0c0425c435186464ccca4e428f8b2e0a3a1a6c6f10b924f5c2ed85d511ea1a7ca0a872c86872ff42cb8c02865f007c5ec4321a19a4324181c55f06e50bbe0108c6c85030e7c52f418f8726063a11cc90726cd06e61f88be682cf007c5a041638042348a01ccb7b27d631aa00fc03902ce007c01085fd047217e420695d7052a058c0dc85170bbe0eb4140844525f255a452795752d2d059e00f80390bf21034177877702cd0bbe9ec80b12ae90a06273875f0d3e1144366866725e2153a13ecfc92345059e0b3803904fa00841f58295081a51b4a5f4167807209f421885f927ae00841f58039081a17e400f85fd04720a542f4816702c651b40dc9211078e177c1358a432002114c2a7878d2c525a5c276802f294d09f6a2780388497092c86542398b92007a0dcc5e90bc2133c24d4039803e00e42a381698b9217a42fb81690a2a1614903803d099a15ea097ca3d023d00e600f8893003e04bc0dc803909f213f43208c94807306e401c82390c0a22bc1d6932506263e9c16a8054847306e430288af21a6200c456812f003e17a401c8701004217243c29449013250bc3d6907d0c92143c11c41b996ae04be01c812f03724ff427c8021075a4c9418980552c1a505a0dcc039025e007c2aa827d09fa06e45d2427d825e007c01c85550b920eb499283132bca01541e4812d03722e2c1ca8fa683730eb42e484470a0e1a943448898825b165c887812d0bfd04be010812f037209f4140838709f2007c168c64113c50a065cc801f0b920f4c27e84f907ea006443290d314462e9213ec021025e06e427e84f91772007c13e86411b1909f69f58807106602841e9897322020c041da8fcb050506e669f8d23070e2df2097c021025e06e49fe89ef1731089e2838a2283734ff45d181618c0a058445c412fa7fa2e1c4f78b78824b2674a5a411f8b8e248201cc01f1126047c01c8d6f2d1231f208fcb8d007300e41d6971b0bfa007c01c83ad024a10142e48555023e059c0b18ef503be176c0dc875b050217f400f83ad024a172408f81670f4e04bc34e822704f90a06a7b878a83730eb400f85c9214e111c359403980722222097c5550bfa143429492e7213e42442ad90a8823f217408f81ae824b17240058009025e114c84a905f0a1a00bc92c4039803e1724010812507d600e40dc885d002a047c28c81ad2c5a01f20dcc40902c640043a181b88073008400f83eb0ebe1d6c20485c90bd217f4005800d0012114c24d87430bb6177c90883c703be1b5416884ed21ce143401c802f1af208ba092c01f0b92155412581250502217408f8519245d0a062048163288e3bd491785db03bd049600f824b0b92049442e811f0359049600f824b0812059c0b190011dea09ac092424b825e114c32841298796092a00fc01f025208c605884b0825308c402a812905020bbc2a394731ad232846c78cf506460e4c17693c685df0a0400f823100aa04a44f58ca11b1e33d41e982ed049635a2140c1291b9108c6058801e820716440814129803e00842f680b10252500ca0096990776071c055805100ba50041dd816928e6)))) (q (q (ReplayFast.packedGroup 6 0xe120cbc69f0a8e2c046a9819707ee33720cbc155072e0c8c2cc8dfb09a2214443087ff0c02065c6c784f920ce278a27dd21d0ed22c046a987cd183913de188912289e70f2c1cf830708210cbe3c19608828b288437489230bea1a9434f8145065d13be31185070b9e1a8219dc3950675070e8f592f1038503ce37a80f311e9124e087849289db05949dc802289d7583c77b44dd872e44aa26cc32304ba07d41ca882889a34d4ca2844c58eae16447bc4275872a09d225bc58f1ef1113e22781f5153909d61fe82748573083415c44b18b322a42256c46725ce01740ec44aba1e6355214cc511053110c6218944e893b1e04b02449b9bc62e62249c1171631118e1e5896688c300445724453a1ea139a227c0bf00aa2a82225cd9d0b22368a220c189223a3412219cdc7223a34f2211c8af078a200c1f7964d19a1105645c886d13da2f9c1f883c4879336142cb8d90878b0f54457967d11710e9e4bf8cdc8673309c6048c9f03810cbe3c185bf08c62882178c3cb05e24da217cc323072a0ae2128c3d108da09444999440843b22bc45c90d310da08741ab42b987f20ae2177c5e910e108761e5821c8057527c01542eb87ee0be215ac3e30c3d099e0c48cc6803f09c400f413982fa04e205fc331017d050e19881428203040415a40a7814e099a072c33101c90916175833882cf12ac26e412f875a06ca07fc4f9025e1812001c00302ce03fc00f8c950b8e086622382190296181210cc5e9025f22bc40190d3025d038691080e0800703fc0b385e90006151c051832e8007000c1d680ff0b92059c9ab88af21a60f743d6874d221d059e00f800301fe51d45ab401f803e03fc0b385c702964ff2097c66d20f9007e00183ad01fe059c00f947504325c2c44c874d0ebe1d6c3b482450c5a04ba122d6ed120e4334864958328d62dd4189869a8433000c07f94750489059e10c801f02ce000c07f83ad0b924fac53694e710021d3435c90cd2192560c17787a90f461a7c3b4946b1b663684a518ce885df5a246d842199be6059e1d3800301fe00842e4947516f624949db401f803e000c07f947502ce08642e38f4f1681086610c8003264a008407f85c9124a000ca3a801f02ce0eb417782e706260e9c59f8c3317d602840fa931d04ba0cd47f543a7800603fc2e483ad221e1d341d389112dd90e9e430832f89fa1812177cb391be62ff20b3c01f1876523c00180ff28ea059a10cc00301fe007c01083ad0b92533c7e683a7276e0d0a07fc21901fe328210cc0ff065e0ee400182ef07c600841d69059143258fc7d38f7d043216442a395b10fd108663019675115a319410c8c5485df0f2417743b9878a03fc1dc83c9a23a2d5a1dcc021169e31d42808605115e055c7e685cf20250cbe07f832e86d707ac6a243498a02371a07fc0ff000600841a483e32c7e3df40fa8d36869303fc00181ab17624ff427e8a6d0e9a5c2c6d541ab97625a246e340ff81fe0d24001970b0b9e00841d686a511d2198c32d86250c460dac0d5854686d7164483690ab048e3fea0d5d4cf0d4a141c0d5872b06261bfa1a4c3b900060d2407f8021075a173c82c836b03d60f6c13989f30aca353a1dcc01f187603fc1a480030b9e0eb4725859106d7151c52b834f9afe44dc0528a4086930d2488e82448693008473896891a7908e69ff8b3881ff000c01083ad01fe163c2c8823907c6151c1a48f4d1f4e58fc1a78b4c869303fc2ce81eb1b610d060f58d32851f07ac6184239803e03fc2ce85910b1e000c1d68021051e151ca6789bb067e0d0411c90cd21920dccac1946b2752051c3b486d70b12455c8848ce886830084696433f86922ff2147c59d1b625a245d240ff8006007c01083b907c603fc50c963f06d60eb4288828f1b7a3e9c7be88af06820cfcafb428fa0b206246de9675115a3024ae88bf8823316fc2a340ff823216fc07f41198772000c82c801f0042151c139854702320a3c7258d32851f0f6c0f5828f1a9d0f16315800287730ee41b5c36b0a8d0ee69ff8dbd115e434c00f80212a9609cc6de88ad219a52745bb43a7a5e24a3c0da414980b605221bfc3ad1e250dae2df8fcc86a702cc36b930286932cfc88e8c2a82333004603811917f90c0e1e981f506910b261398c3484ff310c1398c06843b0fbcb7f40038006322410e800306a6007c13f82c9077217d40108d8f183a348c1ed93d726ce0b8c6a98cdd0d92241c1f682ed06fd0b261a9827f0592000c2a383030ce24d5c6c243038606151a164c21d00060d4c00f8021115a22bc86690d304fe0b241b583a7077319c40a943a7ab0617d401093d71a464d9c66f436b97f60f4c9b387ad2b26307a164c547115a433416480210006087445790d304fe0d4c2f6836a873322843bc436ba93a560c6918ccb07b61eb4139874d1aaa04ac2e4890327ad0b261a9827f115e434c001801f00422fec1e982730f5a307c3a6812b0ce217242a78c1b0412165c0fa8ffa843b000c644801f00060d4c010827f043a0dac010801f06a6000c13f821d183a180c3808d970802348c6c793670eae241c86690c92b06074ca3593a9016a19cc164885b0a4a354c10c934c86d719c44f18604860736f46c7421d8e0222b445790cd2192434c6cb8c1d2b06021ca3593a9016a19cc164821d0606589cac84303a19243341b9946b0a8e) (q (ReplayFast.packedGroup 6 0x54c55842138796063c4fe8a8a82a7140418689bf0c0904de5a482fb1675040605d8101145a26840018b00820302ec0808dbb000623da080c0bb183a0f5c05d849911de1814a2088ad115e1ae4866949d1602200c2f4801d017617f42e481011711049e45786b91006040683e81e10bbe096200ec153020242f409b94610c76151c09383a10b324ae43ac90d91172007462a412782a604dc31d8547024e139c139869f217a0cc458c86cd277e596209bd0bd02a617e4080821307425b64218813709f716643ac90e4886332845298dc68427054c09390bd020209a41098f0723320fbc6b7421382a6049c85e8101079607ac49a83ef157104de2a3851522ea16c42678136832f0e7c20c41538862065c08090bd0426148c0a985470a2e0e842cc92b91f4e3f3445c879510da4874b398418842742f40018431032e04041e582130a621eb43a687c70a8e063c5794431832e04041e590bd0862145c9d983a109a21064432886b21a621843d681e728b21d34614961f0a8d1346180830d17c110c60018101042609a41c6cf070971084e1e583a112a6341c4948546832f0cc40cb85f50f06009c00185ed14420b8c1dd88a7038a261c8e5814101f6161c2c685bb2489080e1e583f30a6224d49b38dc6832f151c08090bd000609cc61a89531631040610185f902021e0c752819722ea4b142d884cf10e600143ee4197840602ec0938d8f2db22c02091c3bf21e1040610185f90176040409193d71b29048e10181270176048c273944f08621da40cb412381763654080c4d10176080c09383310e0213ec13e8501204e10342fc83e9039a099488d8ebd02463bd41b394451286040410994c505ce1ae41c686d7214e163c38844fb81761c0481380bb0406151c093870109a20cc42fe81cd015e0414091850107ae1814a2088af11621ae486987fd2d2e1eb4266874d09d6114450784d31b42531437c867b0d0a1e941c88b010b3242748fa908a89a3151c24cc0bb041709cc6c74127881a17e419880030416049a101c0bb0932080c21784fb1b29126605d8701217a409a101c203088b456400142038176080c0138f8f088a296c51644458006363cb6c8b08840702ec2fe854706a212fc30188ad219a0bdc101442f817628b21a8d0bd00050a2e1868301195d09a61868301158d085e4e78b48840b000c54e41f780062aec9ff8a8c803b21b400e41378bea45d42179313229e04143a68534817702ec9828137051600840f8cc6d03d634f209bc13701760a2c0f88499299e151c9828f010b3208120f8c0bb260a02eca67813725f20a2c78384990c0a22bc8698803234617e48cd86f30a8e17f40fb91a504e61eb43d781eb15821d3435c8a8508a2512404b84ea826f02ec203813707c20c3c2134137826e0a2ca6785470b32085c2808607115e22c486987fd09a207c210bc137299e151c2cc828b257222c43fe90111add04de05d93050516000c7838137000607de1458b1e817745cc10b80bb00aa101c2fc89b902fa02fc14585991e024ae445688b110921ff4222876904d2392c0fb901116c907de20385f9137211143b4919b144e07dc5a8426996e6289c6b741f787c207da05dc21702fa02fc1348189299e151c2cc967517fd01a603480bb1b9909a610b8269004e151c2cc8f01257222c43fe83510a1a152e80e81cc8a1b404459d4351a57222c43fe850c84d3085ca6785470b3224341348e4b17b2166472587b718b509a62cc828b04d2310c2fe80cd2e064ecc77d96411dfd09a695c88ad219a560c67d421786a2085c02a83310bf20f84145826883ef17e40fb421786a20a2c2a58217004e151c2a8818915b60f5c28094410c0a09cc35c88af015e2b54869855e8aa30d4410b80270a8e152c05f828b0aa21edc2808aa10c0a09cc1eb88af1556510486980af0d72157e3d6874d0bfa033447f969709d6134c77d455195d60f5c2a842178a962b4c2a580bf231e0d4414584071b7615443db850115422a0c9e986050d761afc457880321a65124a339253013a0264085875129ae2a8c10b8f868aa32bac55882730fc2560cb3a8b2509f213f4407858f0c6a2c522a5d33d06a109fe2fe8331127e09fa1a8c3510932152c2a8835100aa157c001948f1521157e0018021231e0a2c5638a9904ba0a2c9f5880125f62bea1a8d4cf0006008428b854b0aa209741ed8b1b06a22b922a8c003157d152e0018ad286a30ff41a88af28a2f000c554438591fe24ba145d0ef13a6157ca67854707c6152c2a8828b019a145c2f681c902ea0e140c48ec917fd0e161c293b718b50e160ba80cd1d920e149db8bd28a2f152c2a88ae50abe1544145854b11fe0334a67854707c6101c0ba94d71dde17b40e48eed089e145c0fa91408abf157c2a5873a8abf152ca6785510a8e274c06681751dc63d1447f815102aa2fe47808b3a8aa343bc010454ba1de000a2a2d585219503ce9eb85dd243a1df4378874701e514ee3be8a3c8a6f0c64992452da8c20152293c3a110da211c9bb90fc8a4b16642c093568a471a94283834b088e17142b684bd00ae02ac8d08ddb2cbd07268f592f10391147600993108a374facb268cb08a334a94a2244ebad2e4fa42e2931282e7014c0b941f387aa0cc40f9929d1c3e13aa28bc0cd11fe596c566450d8b3213460a887ca870b166419181550eda) (ReplayFast.packedGroup 6 0xc09f8ad5021e3c5a0f2cdbb2b8633420dcc189037236ec00196d9223a2a1a0dcc189098a06c20abc01d08822dd20a1c13101fa560c05e9675101e050c0ab80bf027e2c6478b8ee3031a1d920abc7e109fa560c407880302ae205448f83fd0f761b5c27c80031b761b440dc83150e6106f604c8649136906e650095c31aa9055e00e8bc11b6e27f49f58d9f01ae32c20a1d0d30b22167c0a18dbb0006055c9b38a88826304c41a88cf503125b6456941318262560c40790d306a202fc0dc81bd1b7609b469b8cb91ad106f6ac18815123e4bf47fa8af483730d44ac190cd115a203c86982ad26ce2b92098c01d0262062468282732db236ec0018adc82630074ac190cd115a0d446e4801d055a2c8207ec0fd026230ea0a9c3dd07fe18148c49453115e1b8c370876b1006434c83e81bd24a6143c04c8755043d04c607e81311b76054c0f681eb179d04c628080fd02a604c40dc8189153e3c042cc8b370c0e22c43fe81eb0a962f3a0dcc50126c2247c43086070b322aa2098c1530262140407e85fd088a07b43028189166e22bc9e9880321a61ae477b81e124a61724166415381fa054a098c0fd026236ec00181b903da062432c8bee837304c46dd8003028603f400e8fec826303f409880e503da054e00e8c3c826303f409881ed031209cc5f74131803a31141398c0881fb03f400880e50286054cac1880f219a200c86988ad1b7a4d5c09895c30372492453941b9ab0643344568dbd101e200c86993570262570c6ba41318022008400e8de11b8204c4a4c85c7088e58b43368bcc82a703f43db80e481fb03f467d80fd02a636ec0f58c5a82a714040a980fd03120f5ca2086050d7e22b41908088836306241398b6c82a703f4080c01d19f903f6ac180fd101e434cb3a87e10b1e13e408084390a520f5c5114101ab06205448f95bf219a22b408081e5003a18f2080c0031b7636f46e340fd8f6e00746ea40bb803a378452283b90b2236ea048cbb9003b024400e852d017600841f280910d1602ec0088091003a062421783f105ea03f48cc935d09fa1d341d59559185103f600e81b08177007405d852d012102ee04880bb06b2007408080fd1542054c3ac8bf88203054c05d80fd01220d641f9801d26962b9207ec0910006268405dc01d0201024604881b90042004407e82030372008405d8dbb1ade42f46ca8c3b13fa05744f2880c840702440dc8021002203f44ad820b012206e410188af0a020c3450190d310060044010840b0f6612e44c08b3b2d66566485986b90d7e1aec08294a312fa36847268fd90cd21ce41cc420b858206e2101c09103720084008820301fb0eac07e8544840706e401080bb0d9630748638dba8373007469e8153003a10e4186919907de345a0a9c01d0176348a080c10117fd024600e818901220fc402a81011c8e4ecc8cc4101812200741994091803a0154217401d8122040410183a1003a296c90e85471f4e166483a401d820202440be873b0406040400e88d924060fbc0dc401d82025b6400e820302a6024400e8547009a2ec2101c091020205f405d820314b6518417b854684070244080817d01761cec516415392a6166486c8b368123040410180911e022372048c01d017604040be820324d60a5420681530662082c2a38dbb1d4a05b41f580910e320f1c3a182130bd216c42a6421387425b645df87df16b1082e0808153074213ea101c1530202080c46c8f012d4a36ec26842038202084c0a9817d003a0cc41058547247e080c2f485b10a2a4b147e4854c84075b641018b428427054c05d81010426236478096a51b76402a109c10102a6007405d820b1b762222105c3a112a6166410b4153817604041098f01024f36ec81341018202049c39d8127163e09640a9820a84b3049c13f420b824e02ec58041278202103400e8003004e36ec09384e728c21274a2786270d9e0f5c105827d04b21724ab4839106ba181427c83b1092241a21aec307137d0966139825926ae13bc6d5427d800636ec139833117621724ab4839104fa219443590d310c218149ab82d189f22f2c5d2427d92122b2a12cc8b9084621b436e420b89ce000ca3088c1289e007405d83d70d3e36ec20685f9173209cc6c785c92ad21d7c1c89631041622bc302824b89f20b42105c80321a63bdc3d6833d03e608ba093c1010416049a10ec3ef0789082e10583cb0bfa087412585c902961814457880321a63bdc0f087ad0f5e041404b874d0d725a7a125c331086508760a9820a8297052c294420b803a2edc125801d061a1404302820b0439092e1e5801d04962dcc4f296c084970f2c00e8501126a25441f78b64824f02ec0938212841709f4125412787ae082c2e48d95041617f42f4835d2882049c302420b8006082c6dd4213817600745cc410184b2040400e838d070a296c4d085470426145a1c6c01d000636ec4d0838d04e62d0461a85c91f9a10542cb860509f21904614438d803a000c4d080cd1dc636ec1e5818f13fa02f45b2427f803a2a4212cc10104b236ec0018269071a145a12cc101003a09fc78382590c0a22e443683cb066234bc8ad941a84ff0f2c24c93b30c0a22bc45c880321a621b43d687af13da1d3435c850d02a63bdc0f08105012e09fa286c01d167512661e5801d07e627f449a8bb68863447455542599506))) (q (ReplayFast.packedGroup 6 0x7b4302814b176d035e0d583b4813f22b445790c910064c548bf409b817e3694034c04f01aa02fc02a821b00d204b40a981e70c06163c2cc81e30796378c432880321a64c541138ba480d3086c02780d507fe02fc02a80d700d2163c2cc85a30a8e17dc04d8de305ea218c86487b90ed2138c8ba935d099e003e3a6800e8137148c6c2406981ae086c02780d5017e015403485470bee436403485470bda05f429185b11b0a08d40378e9480d3436438083ff143a0f5c8228603230e5bdc45688b3024a1b8c370876b0a461fac17686c31b0a278c3108f8b00d2027c04d87d7064a144c084814d01e9035e10d804f01aa0ffc05f805501ae16642cf85a31b76363c6d586a507960e84283933508561b5c35c88f281af013c06a80bf00aa035c301421b817e015402780d504360ab410f81e7003a1bec12585990a8e36ec3e0831b204e413c1e58de312d22194a9a961e849702fc02a804f01aa086c301421f9b8e118c6c7421b915a22e4864886d26c2378c6ca41e5915e22e4401886d262a378cb6c8b9a82af22bc401931502ad078e6c88b990f7e36120a9c12d055a0ffc6c79203176104b645788b9100621b498a849a81af22e44368de31d4d035602780bf00aa035409681531522447458c81e3157e035c6dd41e383c64ffc9fe8df314da1ae42c784f9053e2c3206bc1ed163e24dc13880d7024a4d5c5864153809e04b406a80bf00aa000c6dd81e50b924cac2f481ed176e29440a5815283cb000c6dd80bf025a013c02a932b03da09cc6e341b9a656000a096c0d5009e0ffc05f8055066206e45808a9105ea04b44b9953d2dbe394c55f858f09fa041424986d12cf22c320dcc04f017e015400f80031b7606e41e5896705ea0bc4432886b21a621849ab8dbd03ca2f1c1688bb08373000c6dd8b99143a13146c785e90b92092c0a9412587ae0ffc45688af2192434c3dd87b90f5a1ebc37186e10ed61d5433a40d5817e015419880d506a242f409281b9157d035602780bf00aa0d4458083cb05ea0bc443290d326ce2c643d687af178e1d3435c84f909fa033c586404f817e015400e804f2db2035410d85470416024498a87bf100622bc10f42398a0e2f2a06ac0bf00aa013c2f680d5056a49842a381050b3215ac95c421783d6375206ac0bf00aa007402780d5042e039486f886b10c2148c10fc1e71b650356027801d01aa36ec6cb8dd514a632a210dc01d1e022ee210bc0bf00aa013c109d6d9041700746e44205803a352a092c4050bda0f8c89b9261114e162a06ac04f0b3202fc02a801d01ca0e844e78dd4809f03f405f805504160cc4001804f01aa17a404883ad265617240a58605115e200c86993fb20fa4a7433640d5817e013c00180551b7609cc00e83ad024a35da027c0bf00aa0f5c105801d01ca1b74102886509f2434c0278bcb1af5013e1f882f526ba1d543a883d70dba219440180031b764654950886d10c624d41028273003e00745338bc11ca6512408a810b067a026406f80d510aa098436288d10f9222ec41f821b08b6174c2ac804e8417082c22280fc841702fc02a801d06a22c9c1399367165a244c15a886d16162b7c85e8ac8840b0fc465142038f7e33a20c4c5a31749055eb6c8bb08263007469f412d963e118c57240fd803a2c82072c01d1b2d02fe0728bed01ca062409680bf0406103c5a080fd1b76010409887bf040a055c98a93eb17a1055e40188af02ad08161028df3154d04c61468431154103f6072812d017e03f40c48203168204c410593bf1efa113c780859904722f42105c315142904c6098893b1e023002101c12d017e039407e87010426085c1ff82031b76082a101c3ff040625cc0f24217817e00745598c09184e327c9014213831203945a0420b983a25cc5ec4203954a3c045fd412d8312039407e801f000636ec09686d104060f8418a8b4101ae206c1e182a3012e51244008803219222bc97e93571819080e3808b41183a07961ff82f529721694a9e80a910ca1dac3b785572a8a215c37081bc825b000c6dd818901ca03f400e8b4b07ba079462285c90406309c1d680d7025a30ca101c01d193e0bd49ae91991ca61d3427e8105298e30ca0f2c0031b76039407e801d1b7a164413988af0672302418a83ad1775062607280fd06a206242a381e5155216c42918c290b4601bcb8a41e5817e03946b5418981ca0d4485e80bf03122f645ff81b9a77e4eda0c4c0e506a202fc5ff80e50591055e0f38c2882632aac1398aa081cb03940dc81311c86055c6dd854716d6316c3df8df319d1055e0ab8ff715a5055e0c4801d16ea3c0456e41318372039407e8701000636ec0f28189026210041eb835502ae434c9ab86030c0a163c27c8a2319d104c6001801d16ea04c41ee80d70b920eb4679812d89fa04b20f2c0031b7606e407280fd07fa560c05e880f219a2054456891f26ae0794ae1931b0f761dbc3b586e12cea155c42b84c9037a1b4486d8b8a837b434c40183dd2892494ca17901503790796ac190cd115a4d5c00e96750fc2163c27c8bb91ac636ca0dcc0e501fa1c0472190bd0372148c62d89d119d213f445e41b99c8604020abc3d7115a22bc864832103d2434c3dd87b9208a1eb43b7876b0d521d544704143803a35ec3024131803a2dd44fe8ce681cb04c40a1818901ca055c0dc8b6d03ca) (q (ReplayFast.packedGroup 6 0x461c82284f90ace1b5c2fd4125803a011400781391a8e167c07ed0d71a3d01be0078045027201bc07e8ff71b7607c207ec0450272003c60381eb217a2f42037c01d1a9e07ac85e8c7680d3167c69b404f801e011409c82ad0c0e14046a2400f808a006c03483a101fa013c080800f07ea378c431886510d64324869886126d61da43bf95992572163c3a68547291614540b78a31245d003e00d8045009e040403780fd14ea01a409285470bee16c48ba809f099a21941a290d309c6003cacc412587424ae445c886d13fd013e07e806f009e01a402281251bc621ac43081e70a4630a2092c0fd00360074022806f14ea013c03483a117c60c0420c886b10c2079c2918c3281fb006c022806f0e0201a41e583a10552084c1fa8de3266a218c432886b2192434c430936b055a19cca3d95990d5219243a88a3f11c1033eb6c8dc880df01bc034804501fa378c435886110ca434c1d083f528f6566430286b90e9a13e406785288203030c3d540fd803a01140348dd5040a0e84186944d083102fe1808cbc80df01a4022806f1bc621ac43082ad017e009c145846d1b8d02fe022806f00d2378c4358861055a151c1a4945880df01a402280bf004e05f400e806f148a294c21b406f87425b6403740bf80d20f2c02283a102fa0074121806f02260ab477588af116222e41d988430ffa21b41a381990482106204fc139003a3532037c01d139e3782027c06f009e006c022806907960e841f9941b10c6254c1548547013e07a429185b10e2e455c471837a813f0114027806900de0e841e5941b10d62184291814280df007403483f3008a0e841e5941b10d621841568865202a372400d82a9060e1fda027c069008a0f2c0378e75009d01be022806907420f2ca0d886b10c208143024069808a17b409c817d003601bc1f180bf14ea0c4c080809f00d2151c15a85230b62072404087e50b4603f45eb4069813e0404034804500de006c05f831314ea0f8c2f6813902fa1664a5b92b911621ff40968bd30a460492096c3e30bda498411988a7238a04141c895fb10b9027e0808069008a5b64037801b017e0c4c53a83e30bda04e409690050a8e0ad404f8bda825b097c608410180d20114b6c806f003602fc1898a750bda04e40be8ff70a8e040429185b11322020445681e7192a049e03682fd1cc504061f1809f194102fe037804502fa5b641eb81270b32168c2a38dbb056a02fc08093b30c0a22bc86987ad0e9a587c1478bd682033c540f58bda817f011409385991b76151c2d183d7020205dc6b78db1072e0c8c05f4101808a049c2cc8dbb2db2371c28081eb0201049e022806f0c0622c43fe85ed203a4982092c1c90213020407e40bfa33e568405f410380da3902080c2b3194102feb178f352c3d01be05f8045003629d47538523027232249df806e81fb01b46ee406f82fa02046c2806f1bb902fe02280bf0b32049a05fc0450bfa006c09c83d7208a1ae430188af21a61eb43a680bf204e0fa413280af054a4a7427540bf80d2180c457888b008a5b646ce81eb191636eca5b84aa80d3006c0348f4d01c901a61eb80452db200740be80e5017e01046dd82b500d2081430288af21a61eb43a6961f042e05f400e8ed7190e435c5f140bf87ae011400e8599257222bc45890d30ffa1ebc35c80bf03d640446c140bf803600740228a07257222c43fe85992022321a034c01d1bc207ac6584045817e0114380806906a203f400d82a915e624dc1c9877081fb006c0228a750bda0d440088b0107c60c4c0e48f7b157d03d630288ad0e02006c154840103d222f455f404580d20d4400d82a9008a03d408082cb072636ec13480fd12921dc2080ca3b15f501161a881011e0e0d4485e8ac7129201a447b801b0552007445e86051562011415a8546820342f41a882c281fb11b403440f5802228ec57540d587ea13ca05fc35108c1027e0e48f7a80d30d4407e405599da3062027c2511add006e05f80550036013c0348f01262a151c40188af2db2079c101810280d303d405f8069013e013a034c04f003602fc02a810100d203541e583a107ea378c432886b1006434c4309315055a2db43bf86050b1e168c27c8c588203040403480d5009e02fc02a8de310d62184156801b03ce040c2918ce88207006c67a410180d204046dd87ef003628cc05f8055219e3372080c04f003602fc02a859900d233741d083f50efd013e00d804f15a6026e6dd8002809f006c080804f03722b4a027c04f017e0404202801b00aa17f404d8a332ab603d430288af1006434c0f08097266e5a5a080c01b15a601a404d804f017e006c02a80d507ea03d41e2860526ae13e43208ce881eb006c5b540d58036337204dc04f017e006c02a81b1098a33d2027c01b009e1114569404f8036013c67a406980360402027c103017d006e05f80550662013c1ff80d502fa01a4202809b01ea04242c785990b3e168c6dd8547003604942f48515025a24643dc8769291615343a6814d174a29b464a414dac5a04ec1a5412d9006434c98a8ba507ae08e2092cbb119424c541ea825d10024bec6b4410981ea035405f804f00aa04240928e3d0a8d0496a5b8f01171904260ab860281eb02fc03480d5013f17b415a83e324c2071c20f8a7a8137013c06a80bf00aa026c04f82ad0c06163c2cc8dbb01ae) (ReplayFast.packedGroup 6 0x356007859f0b22026c6dd8aeb2d122ada064cd25135a351204fc00f15c901d60078d22808b00140078b7c8053007469f800f801e011403a8029013e36ec2a380c901aa17a43df8d19115e181427e8c95161a3e946af40d5a23a006c58c85a3262a48644058ea712260c4ca1786b9233a36aa064c00f008a00a404f85471b76163c06485e91a3222bc0a58604819344740029217262a200c45780d6813f44742c785990b2e2c6410c8b0c8123165c2cc858f0036024410c8b15135a140401e8afe812316642aa801b0bfa2c944d68501097e00f677c8604805301d4022800f000a0f5c04f8dbb0a8e032401481890b1e0014547859d09fa2a4c30280f50bd214544578a8321a617dc3d691750e9a13342a6803c8053163c00d85070122167c06a84472c3e4fdc3af875b0052400a06ac0051761032600280c90b3e035407085a316aa07ac5d640e1800a587c3a689e522921eb206ac005034103260028a8503d62a6204fc005096101d6022800f003a006488e80750a8e082c3df8dca80eb163c00e85990b2e394442f8b170bd213e428384470c0a03845994045800601141d680c8808b003c02280750036000c01380d506221b4404f83f52a8a0f1436b90330c09027e007858f013e01bc1e440d5813616442c780d507ea26b41e286050296371a06ac09b0b2e163c04f806f1b16140430288ad21924bf46a8409f8dca026a03ac045001e026c2cb858f003a01d46d9806f8bd201ba03ac00f01361644105406f888e03fc3204045801e026c2cb80030b1e006c022809f118e000c0138005003601bc03a8ba480df001403789e50b4d027e0018027000a2eca022c09b0b2e164400d8003004e163c002801d175e2f0403a88c7008901d6223831106961a9428380751e9249b425e4045803a00145d18bcd008a0c3430288b910da065a034c3fb0ee61404a29404f800a2d02007c00f01aa013c0348603115a22bc8648803262a027c06780e71d0a151a073c01d27d6275a04fc603115e200c98a88ad2192001400e82d512be07dc4e28dba80d3003c06a83d70c0622bc45890d30ffa1eb43a680690a8e17a4a8481052e0e02460028a9080d3013c30188ad219200147fe404f801e035400e804f00d2033c04885470a2a1efc2d885e920fa22bc6bd860680d30354002801b003a2a6c5ca839707ae01a46dd854716c216c47258bcd06260bf48244069803a001495c8155115e22c429290d30ffa2ebc3d694b30329013e00780d5003a01a40738dbb0a8e013c28a85b11afa17a483e910110ca027c56440e7803a3c043018afd043a2c2a034c00507ae007454d8ba3074201a206ac0d50c0622bc4018ef721a60b54a7692530e9a0cf42e481f31eed035604d801b0006099400280e701aa100c18783e10c0622b48648a0d25fa4cfc59d40d581ce026c002801d0c0622b445c90c910da035417040e78136000c002801b003a2e5430188ad1172432443689ed118e0b82067c1010035032688a801a8123007478093ff159100660028090801f006c0078603115a22bc45c90c9100621b400c83d501ce4c540f0964d25fa025c57a8003208a0b5435c80c92262355200cc005001e180c45c886d115e434c45690c900360d5c1fd89ed25fa461c04d8dbb0dae00643ec8a9316b20f5c822824f0d720c4c8ce8e770211006600281e51519003e00e80fd001e0494301835d06c1003e07e801d001e00644058913019e0074664412581fa006c0018101861e0f844e4860281fb001400e8bc12db209cc04d8a9a81cf36ec04d8603115e200c98a964d27fe2b02037c005173101a6002801d10ea2e52007c01d1e02003a027c005003a2e8c9ff8c92808b007416b40199b76007428d400f898a2c9a002c00f008a04e400d800514ea013c00c806900de168c291856713de31aa034c045001e04e4034806f809e264c00cc01b000a01bc12f80fc800b006c022806f0202003c09c801901ce04941fa81270b1e16642d18dbb0a8e17dc0b080050681049e073800f008a04e421c90630c0d049600c801b003a01140378101001e04e4092858f0b32168c2a38d350bee0016b17856d000a04d41b34125801e011409c801d1a9e26bc073c06f001e011409c80e70b320492073c06f001e011409c80e7024b36ec2a382b51a5207ac63440e7809e003c0228139200a03f485e8439226e319c04b9404809f003c0228139026100660078045027201a409280e707ea013c45c886d0032011445790d3001e04e4636801b07d209940578971139a5aca092c0e7003a01140078139135e353a073c06f001e011409c80e70b32167c2a382b51a49039e0228139001e01bc00d84090bda05f407e83e324c210e489b88a7012e472c0ec80b300da039a07ec0450272003c691406f808a04e40078bff024a006c022806f14ea1c040078139055203f463689e9117a148c2b340fd824a01bc00780450272007407e85a30a4634d207ec00f008a04e400e80fc824b006c00e804500de29d40078139024a049c6048c0117a20fd42cf83cd1455049e0228139001e049469b801b008a01bc53a800f02720ab445c886d29ca31b2092c01b008a01bc53a800f027205f40928bfb18022f44189859f07b6411435c919d0102049a092c01b008a01bc53a8701001e04e41548125080234dc6918c6d13d2167c18983db117a))))) (q (q (q (ReplayFast.packedGroup 6 0x11600d8bed001e006c02292d705e2218c43290c921a64d9c622936118850116001955f18822fcc3ab82f5073e272a00dc01b0b92013c43d8044809f006c2e4800f081e0f5c02292d722b21fbc18d8f8d07e6105c43190cd0642081c0e9401b87ae003c022801b07e60c1c20b886521a64d9c67a401b8b9a0fcc20780bd05ea006c04b90bb2b4501160018cf9001e0f5c1cf802680870f5c191933303a900e63f68c44803702f417a970d1469003e007844d0035003e001801b07ae0014a3a932b264a4ebc82c82e707da003c01c8bf318822f7c60a875709b100e600180430eae34046b980bd0071010e021800319aa31840ae83230ee60e5418188410711010e00180bd007235b200fc003003d00f600180bd19f100e61fe83d702ba0c8c3b981d52722203c40988110fe220f442682af071d006e00d90bd0a6d006e66e801d0072006ca3a8571007a310c2e681ff1f2246d40669703110a30c42c98efc807b42f42b883e303fe0eb499c91b507da221461e9361123241c4a7c8bd8803700e400e92d70036309a01cc01d017a0ff401c947525da15c404b932503fe0b9c8da80cd217a00f46b7832303aa203cb548ca6807b01046e48757007a32a2020c6df1e0500f612e82868073007496b8d952b7e365a013c2f507e2538cac14021800633e200fc1f51905007600187d2803742f43f7831b0f66033437d83a70d923bca00cc0031ba5003e0018c4f1a1e47646c080bd05f100166c980038036000c010800f144a0012008c26507ca233cadd829c800b000c01080110036026c13883e50662006400f83f507a224d405482e7000a245448c81fa800b007c1e8801907ea000c008809b126a0074010802707ca00146b787730f6246fc2c88bbe80530b9c48a401f8032000c0108011004e026c00d89f7003a007c1fd877328a651542808cbf0895007e00180210022006c4fb8d528033000c0088021004e007400c83d1003e00a41f781c1126a32fc05d4029803a000c0108011003627dc00c801f04ca009c00781cb01360f940028a131b060c3428093d30c0a1ae445788b31172226c40190d310fe21b4a33944906ee106404e809907224e6c19587b11dea35dc0538d090b22043429790010086001c32f87f51ace057c2e78f68803f00641e88005003a2e5417d8bcc8033000c0108011003627dc072400f8006004404d8021003627dc1f2801d001e0064188801f0052245448c886514125ba2014c04f003f000c0108011003627dc002801906221c04007809b04e20f9419895c306aa24540698b888033003c00180210022009c1f2801d0032007c01483f503821ec44d682788053006400180210022006c4fb800f0136302c0348c24803f006400180210022006c4fb8005167a0f4409b4019803a000c0108011003627dc002800f0136009c1f295c306aa35bc869825117120f74a1787b10d7e0aac2c88088801f000c008801b004227dc1f2801d0032003c1888915101e219400f8055184d007e00180110136008400d89f7003a52744fe8d5c801f006400180210022006c4fb801d001e3144613871311e1003e00c89fd0006004404d8021003627dc00e8da9056e3572001c00f003600e400f8313008a000c9fe94e70d7246742b34003803e103c001806f0082011401e893b0052003c63785e90f7e31ac05181e680df011401e8029001e1664335403d8006027a014c01f0006003c6dd8029019e03542c785910b2e2b9c10c8ae2805300140078dbb000600745c380e71511007e0078029003e01bc172803c80df007c1ee80290006003c6dd806f07ea027c2bf8599257203048df9045115a22bc354876f0ed607a486984db24a501be01c8dbb003e1b4400d831107ba000c0078ae10afe4ae469288af1006434c48a91170376494c14b81050e9a587201ec00f02c5007e0148003001e00145448b7907ea007c5a7830113de578c4b892a109f213f43a6858f0b3e1ae45bd949b16fd007e00780390e0209c40698dba800700e400d8003149a00e404d801f0e02003c01480d300e900e6007803d01ae024401c8c7527fe37cc1a0858f043100e604880d700de00f400780050a02523c30293d3156e22bc45986b91006434c43f94672892494c08280970e9a269c21e84470072168c32f409181c2035c03780c9007a14846dd8091019d039e8028b7681c301bc064800f000a00745c38d4f15da523c63b80d59b761664067406f819200f4007801b0006009c1f0830f01aa4cfc07080cf10f2163c037834281c3003c064800307c2006c18780d5267e00145c289f516710356064801b00060c3c1f0800f000a00745c38d4f122a140481740c9807a148400780f501c2039c1ee80d5019236ec0488603208a22bc35c880321a6519ca249253020a025c3a689a7088e404a07ac00f003e026c07080f501a634a207ac0e101ce0f7404d803d001e14044d694410c0a1ae445788b31006434c43f94672892494c08280970e9a531c4d38d21087a165c32f40e7801e00145c28a3b16f103860078005003a2e1c6a78d2b11e20fbc68f40d5870e5a2469440c998d226b463a403d801e006c01480d701c203546a280c906d6140401e8c6e81c3035c00780e1019e000c9ff8c6f12762ada070c0d70052003c21989ad1a45035e0078005003a2e1473885011b76181445690c9059d) (q (ReplayFast.packedGroup 6 0x8340924059852a0164935412b8256052c1e7812882570f2c1ea812a803f007c0d542b3807a0112157c161029604acb38817681530c1c05442ad8a320f1a155c131019e2d5a127c24f02ad000e001801a854b024c29c413b9c5204ec785429fa2c645aa0c8c191090e11ec7ae429d82a20554607429780d2006a149c39b074206aa147c38b05d5089e2958226851b06c40d58e9f03110a2e2539164850f175c953427fa3f216d422b427d9d8241ac7ac905a84f329f48f38ae084ef0eeca77426d84da370c80b8a8083233d9c7b284711ec106360c88f3c830738140c1817f031a3cf20c1ce330306383a139c5ef04df160c2eb930684db370c136848908e23a0a136ce7908fa41e20f6c1ed02460ff40b042618bb2498a12fc7631989029e8dc916b08ca029c004861a84b31bec4b48f9283a70fccab281d284ab4f242f8840d2bae00aa128d583225a203c033880314de06d2127cb57021e093c037825517c2094412c85e3269e32f420092d1196a0544909425996ae01bc127825504b109462c785b70b86094465a425596ae095443d858f0b6e170c5ee829917b5095612a85c310f509565ab833102fa04fc650810f23c209540be8c7b0b423c442db817520323202127c06f0be64bdc2f9824f16ae097c8f0825884bf097c65785a11939097e2c7860c84b332bc64282558eae1372128c299195d093e5ab810f074601b43fd946684974a3c3e2424580420c4c00e4225842a08948f6413baa3e04ea121c623286d09064938e0f03163c1211cd01b1ea2158c814423582a2055460b421b8a121cd20ebc3d304ba0ba40fa937b0505033e15a821b080a08d42a3800f29be50c40eb85d524c203dc1208239019e017c89a841f2de609bc1ad81c28437151c00792ad0486086c0884243a55a013a10dc54702aa3fe4202823503ba175489a91c700b60a4c956821b00da3842120d2ad12d6007211ac2352d4d08e61f188a6846b0c4c956801c8467195c32e8734832f065c7bf8162846312d401a8456844f122c897886e843f3f1c2ae8fb8843b1aa433c400380062ef210dc00323c508660019208842f000c6984213800654ea105c0032af1081600196548407000cb5541ff80064e9a0fdc00311f907de00195e883e3000cb0a41ed800653fa0f5c0030b55079e0018a0a83cb000c55741e380062b120f0c00318c107660018bf283ab000c56c41c7800629fa0e0c0030b5106ee0018dd68373000c66a41b180062e4a0d5c0031a3506860018d588333000c6c04197800631020c7c003164506260018d7282ef000c6cd416f8006377a0b2c0031829058e0018c0482c3000c611415f80062c1a0abc00318e5054e0018ae8829b000c6a1414b8006349a0a1c00315f104e60018a96826f000c641413180062f7a096c003195904ae0018b9e8253000c5c141278006140a092c00316e1048e0018ce28223000c58e410d8006369a084c003189d04060018cba81ff000c67740fd8006326a07ace3b152a3f32073c5e721d201d2072c789230103862f991cf281a47fa06bc0d701bf102c96e40d7908a4f3206ac3bb2535034e2e496668193000c64187731965027e0018dd08137000c5da40918eae12da047c00f013e151a03ac00f0a8e16fc03a80031b2600e600785470b7e01d4001800f0a8e023c4f890bd05c61f4c9ed8a2107760fb40a280bb0dae0cbc1c88317007202c42d7408fa17a003c2a3809b226602ec0478090813742f400785470b7e026c095959108364f649f683bd0076029406984ed02ca015c064878f29f5026e001809b17be313c6028c4106020b4a04dc09b00061f8c69d40d39afe06b492d80a502c9033e2f680ab0046048c0e340c982564f642d98a57035e05ac05540c19cae40b406f8eba817f000c3498c8e8177000c9ef40b180064802054c0032c6d028e0018dae813f17bc0ff4091800633e469d8dc5166235b203ac5e72785011e03881108073000c1e8841110c620dc67c8d6d23c602f415d400f8006003c9e48046801f00e403a800f01624b5c5ff8d3f2b86345a01cc00f276201d42e6887b00ea4b5c2e685e72d2a07fc30a85db217a028c04f80910071028e2f3812b06da4f6204fcd97013e354a048c0911ade0fd4b808c7c813f4bf45b789188073365c3898d7100720c3405f40398726434401c40919bd613440944075800634ec03a93b1001d01d6001800507ae003c00e80b114ea53fc03a8c1517be0e4c18087ed01222f24620874d189e04ac2e4922f0bb64f5a03ac003000a0f5c03a409b8006244c43694e519490156001805510c902461eb8277082501d60c78d6c801f003c03a93c91986010603a93c9001e4b5c04d92ad26ea4c942a180cd012214245ff80bd008234f204dc0750bce5a5404880752792003c04d894d17fd026e9e48d22812301d496b93c9001e34fa03ac003001e566a034c003008d006e0018d3a801f003c475800319f2000c03482f50036000c03a8dd28113000c6e240758462003a037c003194901a6001800f13d6364a02ad0d30fc5013e0018d6c803704a46b6400f801e113400d8045800630e2007c01b001e103c022804f25ae4564b39831b00aa2fdc0948be680ab04ac48b809725ae4564a5c8f0b10c62194864824517c24d845f1404f80060f5caaf8bf3189a0bd48ac93d917be025c360825514c9) (ReplayFast.packedGroup 6 0x33c8f98174806f00dc2848b1f23e64bb401b84e5217a2afc36080cf15522bcc2a3817502ba3daa01bc6150bce4dcc579916725da4bfc01b80cf0ae2151c0ba91df0b862aa4012815d2e4e1ed42bb879108ae06420abc5e504fd018e34680630bde452a06ec2691611030606080dd1be104a605792db0e65041e183830b05e6339207fc46725ce06cc86140fd86c605444bc4047808e131c01240f1804a117c7d940e7a28e48cc16d40e58a0e114a06ec0e301ba3afa039c073004903560a1839302a502e652c8024815f13041368024815b0b1401240a3804a020419b409184a643e4417881e810b3b944ef8eb6805b04a40fa928f055253640928fe08057019c12283fd09f20b9ca2e4029826e0cec0ab4025804a36140518085005a00ac0148ba5136645a41614085812234b4042802d00524c545d24091815a02440168029174a512404b83a9015e0354a3493eb192e350467595bf017236d206ac3a900522e940169449012e00ac9f58abd1a822b44adf8b1501730af418a86d101a902be04880ad0752028c0148ba5005a512404b9467020a0f7c01580af162e2c3c2f285f124f6101ca67919b0f024fac6af90090a8e2af4144949d0a22379444d8eb9101e58ac42b40af815a0ea40518029174a00b4a338105005651a46db927b299e0dc49328081048102b60148ba5005a29bc12f80a2812300b4051802b00522e94553931528ce51a45fe810504be30aa016c085015a02440168d5e8123028c048802b00522ff48b482cd017100b64d9802d100102b640090cd233e357a048c801219a02b41ba80a3015a00ac0148ba5015e2c4455385e50be645a43088091161d02be05780a322d200a45d2810f066200ac05cc13f1e2d02be0568801109230b40578db319ee357a057c0a3100a22340568c2d21e64c3c615402da19a00b2056ce6f014502160158b0c805b467c614402b805617349ba9325075a02143d187a90e5200b2042c0850f1a3f64015927b0bca4ca46d982630a8d02160568085075a445496995251f4d02b6056802b284a25a4aaa40ad889a00aa042d325005617349ba83ad07be4eac1e08403015a4cac39487cf2a5a1e9c91c8084815b00ac2e683ad0d66357c9d58403278a1d740568db30a8e1dcc7ec95292d5902b69d58403005617349ba83ad0bde4c1c2eb80ad015e09bc2c387a702d645c2057c78d010b1f14aff836500664372015c029174a00ac9f588071066028410b83d9264a08fc122402b857603f2014c02b003a00a42f69261020a44d404b802b217a03f410b8f4d01fe357c1ca832303ad00ae01485ed0ae24bfc85e8d5f260e151c6d9800f0ee63f643da802b0c2a1e543c88081138e47b2015c0290ae217b498380cf1b66357c2a387731fb21ed41f190bd25da4bfc28484e5224200ac4b48403084e4e0c016932107524e4c014800f01020f8c163822e805743ac7e88c310d822f5a014cd85004b00ac6d980a3284a028c6af802507e200a418683d1082e219c3fe93b50b1e16dc2a39011161900960128ce8805300a45d283cf014602e46af8085276a170c2db85cd1b6a151c1648b14810b242c05140298172028c96b810712162c52012c0a301723aac01481cb004a09c4042402981e230a2012cc9501e2028c05c8eab004a2e9401480af081e028c0738107162902be18683f307a2105c43190cd22360fa4051840b0be209940e680af03fa53d46df836f1bca03942a341fd814617c49c987c28053103c05180e7020e2a9a012c0f10172028c0148eab1862086c1f2840f27b6035c01281fd0da60fbca4180971075086e0db80a30be24bdc19f4029814602e475593db0a8e00a410d8863219a0dba10dc9d5043634ca014c3f3079e0f941b7880f219a218c0148416843727b46af40f18172028c20485f32346035c3e1804926c6183c7e792df046e3e1a05cc02b1b6502d61d78e2a8057357c1e88a110146357c43190c925fa151c2db85ef005618346d8409d8da2086a015c3d1013a028c2f28701081e02d45d280e7217a0964938802b03860c7c64a82ff1a5902d618483f5082e218c8648865013a02d42a392fd1abd02d64019467020a028c2d68dab28d23a7c58694631a59027604e8ba5081e028c07390bd0e02103c18f808104ae2c3204ecc2906120fd41e7841710ca434c401886303d2432486694ad03a251ac9d480b9016a1b6c36c944928ce50bc929809d01e21afc30e42cf863a1c3c18f4259a17a0c3438087b3081e0c6c12c42cd820a4bfcb4342c982aa0e6c2ca42638ee6357a12ac39d1a25074e1d281398746052a001c0030272054c08b818e832306447b38f5f08ea3d8a0cac29707e6192c43190cd02b7467c027415980d201d2083cd5f07360fbc299858f0b6e151c0aa815907a2041c4c788670ffa065408281cd02b65c045eb415b88763e9a0acc1590a6616dc2a38d5f289e42f412a87692e3e34f4886972882b30f4429985b70a8e30a46af839b081e25849e082e71d56035c88680af04ca0fa43934085985236c4a148c94804b42f41388c290a8e2e94183800787e60f440e984171ca64a849ae886310ca1aec86681e910060744a24815b02b2021401280070faa1f449b2826309961fc442b873d067a0ca2161c1b72d0e519a160c0790102015c25e42bba656007215bc01b056b07d403741258362))) (q (ReplayFast.packedGroup 6 0x490c06c40418c52004c2e0402b803e08ac2a382f1005300b400f971f062600a447f806d005608ac2a391e10102064414e402b8052007c01683130a120c5430a826100560104040951b0966450a020c0b301b2004c112879d23f900a6016801f2e3e0c541898041006e15c4172822b0a8e00a40ba8091010a023460c4085810a2f62048cbe7011b05547634085981e05543b9828e8053007c020857100525c7c04283a91811021600f802d008200dcb8f80290456151c03685090c2a05d42e58795075202047108bf88083021400f971f005a01045a04085862a007cb8f8bd880830afc0368aa8805b113400f402ba52a499c14d913c8053007c2848029062a0cc4b0693b68053007c11585470a124dd4b8f8315062600a462a8bcf156a0e5c72e891b16ae15c46324029803e08ac2a3850926ea5c7c18a8bd900520e8c1ca8ab8805302f41fe802915720544623806d14f24c045ab402986460ae200fc31505ce091414b8331003e023401583b704ba00b40e594730556028c09b8029072a0834425884f1086208c9de8253025a019c1a58070805b0914015825d011a0a5c19883150626010409880bd05ca3b2a015c08d003e0a5c198831506260214015802d0083583494782010a0e548c03882b31c0500b618a8245052e007c04683d706620c4c1d680910082069417f802c81235364110805f1bd2034c0d940419eda04da015c2450082151c19885ed24c2046c5d4816b07c607241d6804506fe16fc1a780bd2b9600ac02b8ee91eea09bc7734085803e51cc14b83d7048a0c54042813701460fdc191938706750216067808d052e0f5c122831305ce021409281b107ee0c8c1ca92fb2d522074416883904a643e406882ea810b0c4c202955b019e023414b83d7048a0b9c0508283105a20d497d90b7218a06242f4808503e217e402c896d090a4184aba82ee810b0c5414b833107ae0914173808d01420a0c41692fb106a42dc8628189277e06fc0f38831104220dc00f833510aa0844193833d03ae1ae436186bd023e18840388091041e28bc05b83ad010a3902051c7690192513c080408d862a0ad414b401f85f617b4930831505f60f8c14b83310bda072406782450626041400f81e303ca02f404680a30d4a148c4c280c71c01028e0fa824504ba0f5c1c889f90285023612282fb019e007c0f280bd052e0c540f181f507c60cc42f681c90626020403880cd1bf1007e18a82fb07c60a5c19885ed039202c44c2808d014601c400f83971c55028e038810507c60cc42f681c90325023617d80cf052e0cc418980b1018e261c4c2831507c617b40e482450206028c20e9137114e2ea48e580450a0e02f46fb8ec501f245b40c386c7011a3b6407590ae82070e8c14b40a3814602f476840b185f6148c10c40a38162040a00fc331003e0e8c051421980e20204082831505f60f8c14b83310bda072406782450626064c1d182188327033c1988245072201141fe80bd0326053c00f8e248433390410c80bd019a37f217dc2fb052e0cc40fa831503c61c0412742fb852e0cc418a82fb2c1a3df217fc0a121f256049f542fb852e0cc418a8507010201c471293bf25e2000c706429d853a383a074c07101d10bde0a881cb02fa4784040807302ea383a178c00f006e05448f0819101020bb60398e0e85cb0c4c06642158dd639320f5c15d2b2e426a0d2c21525ea47b20cfc1eb0002067c0d482ed006a069422b85e50c4e188c4cb846905c21e2c17841a58002067c0d481a5145245942a382e51e8d0bb60d481eb05ee0bb217cce27265107ae0d4800105ee06940be86151f9e3f3478b84af03d63eca17bc00103520bdc25d861485ef00040cf81a90f260bdc3088e2709520bc217bc5ef2df60bc67a3854685d30ba47dc8fc704be3eba176cfcd1f660b347e742e985d20a141668fa885d33edc1318fac85cb1e3c66242e38bde18548ed84a529290b862f785850bae184216dd039207e097c82342d7a06e0a1481a421f843e3cfa000c3ad000a0b5c000804e851b06ac0d885e9051a06241d9937885af01a411e4001881e01a4095809b00360e44033832313fe21a4411886521a6200c43183ef060e3a745899467289253b442a86ad022a042c04c800104a50b562378696838311bc0e0412788de049a012c48d00490b4e34a802485a3123c01242cd89160092038c07100490b2627f8024858f122401242c5890e0092161c59b00490af62c980248527120c012428989020092142c47f00490a0623e802484ff11ec012426f88f20092136c4770049098e23a802484bf11cc012425988e2009212bc4970049090624a8024847f0f2c29340e7a2c6039a09ac0cf0089010e1fc804281c304d4070423d881e01d2020c2a9008108c62be874483fb195c118411f8ce2047a0ebc3db050905162f3891700624382026c04d27b644142db81fd0f064b44983861504e6389c030924522e21e7c8f08766809b0514026801c828b18ec00e81450f063f640eb81fd0bea248c9eb82e3019a0acc1dd823d047e261c8ae915f07063b1211fcf4b043508f60b281950285086e09f80031d8505162fa87830b7e00749eb8145019a0accaef832f0f3e3b6c766823d2a2210a46fb40d58526035210bc1530502078a0fece6f00d1075ea678004839b1684012409f8d4a12ec8ef809e8323) (q (ReplayFast.packedGroup 6 0xeec0ee83e723a242f42f680cf24b603dc070971d0a0a14240c980df001647740618093011605c462b91750486507c0b540df87ce496c1dd85f303ba03dc07095d723a2032cb8e85090a0a17b485e81c3077e01442f995d7053e02e406f82dd0d02507c13d8ca7022e0524081402d82aa00b472441a3921a05da0c9c0cf059d04061d2810082db179c2f980ab09ae03dc0b6895d29f9064672c8e5b04c639820c3d02b1cae0a4c8184171a5d20eec2f985e722aa245c8ff82a521c105ae25680d281c345ec29e80e080a301440298e55116e245a028c5f32456077402883bb2ba505660678159022105562f385f3019e0ebc1ad8e3f0f3a1842083c1070135037e33d86a7223e012406f40e381c642020a4c7071fa9031e0638e331f6609b47db40c7818e00941448fa88117024c04584f481bf18c406f921e827338b41628e34826f382c13f8e06826304dc09882c7058a39b209bd0531cd20b4483241319cca090482a4129858e3eba092cf67058e3d8208fc061239a05e208dc79d14d1046608c8259050239f208cce89058e41ea08bce371f6209b47dd410f9c763ecc1368fbe8123024471840d19c6a034471940e981d2043c7d782591f71043e162827f1f51041e087829681ab0c04098819503c502c606a80b102bd040e81d904104da398a074cfb51f56098c7e140e39d2209b48484037822203a4485811101d25c7c5908b1b006e2a440818abf15524fac40090cd01c60dca081d71f155200a428487370dae43ac57940e9822203a421f810301ce2afa081c111006e2a44a478b1e81d3044408b80e9157e4c1408340e9806e2a4458f86c1285e00dc54880a1163e243c18287eb28ee02cc08182c901d1045e01b8a91028e2aa40738abf0142035c01b8a9106e64034407410782ea537c20285f32861040e00e85e50be6291a07cd253285e4fac6f640e78bca039c59093070a8e03e498286fb019a23fc0ba8edf2bc21f6c1b1815d15f503e685e8b1f164209c45808aa915220c34ae1800681cf1ecc06bcb2101ae01342a381751e8a038e8d48aa881af2c8408885e524520444026840d0bca17e406b84d329f9035e088840d25ba461406b8049009a468c56b845d01bb020405c40db87d60ab2069c2db05ae098c166903c80bf4c9406e932501a61014804805f0a0e1a9439980db0d0a111cb7c40db8d4a141c8fb932501a6101480480db00bf033c02f80031d51036e22385c5200617a421640d381ba141c06d8ff32d8e583406940dd80e202046f740db8566033475140c98192034e15b8f6e81934a3c73140c180524c9205ac0cd05663b3a058c0d5027102a61798020813b06540ec4095832a011202fc405019e402409f401181ba09a41828aba8003000402f80d30161000600080b503f6004404a8ed101b63e72008c0b5012a00040088dad016a07ec04e4011800202d40fd80a903ee0b9c00888b5012a0302008c1fb00160024ad98011075e3aba05ad1df00bd027604e8f9c812b02dc04a409d816a13e4064805f0292038cb72809c816b038c715805f0b96039a04ec0e31c55025603483ae80bf040c075800100be01c403480b480bf017c07582e70a12032404e92db0456025204ec2e701d6027462b8509019203e4081810d01d60324317950105ce00041d7832d0eba041c0579295060e0bf44648aba820f1e743c982870e95027607585090192040c00082e7020e0ebc115809d2da604367cd8f9d050238aa083c2e70a121cdc36b809d0cf603ac0648001045643d42a3810d060e045c1158547058601cc07585090192040c083811902aa0bcc66541199c261e7470d411785b20852086c30715de0bcc5678eab144a2c2c8758aa48207000417380e702060c1c0868aef06160bcc17e8b09159e2aec284822b1d56289439b85471616235c55240f9931a460c07c410d860e0e746a9410784565c7c7ed4103860e040613c91e704a903e60948733046629aa075c0010101039e05b81fa81a7142c02f40d1859a38b2000c0b7275a000443d805e81930b9c73540c79c5e097c71640c585e60bf40f040879232203c3de8353010d02de9d680b1860e0012000c001075a000417380828147003c2a340919f860b447d540018b9a1724000806900ea04640348307011b0abc0d0400180020ac4046400180024eb4083408d85ce4c940fb800180020b9c992805f860e017a042c2e9007e1ad2000c44d08120b9c8998085264a51842a380a904ca039c046887d018a00043c980a2800300041739325012210d492880a39fb20c1c0868773034102460008f47043e45840b8408d85ce44cc99280a900d2151c0429133081209940739461264a082c7cd8f9f0aba156c79b8fd924a213dc37782a70d4a1c741378f9c810b44cc034840905ce151c00793250b9e17242568071041602140d1879503523f6470785631c5d021671581a71e1a022400d81170135017e1858d94804703dc71f805f27164e54343802304d607ba023c00908ad01067d18e39030a3d02016c79714b900ae16080468053007c28485e50056184c014801f0bde0bdc2a3402b805600b400f971f062623fa015c01f045601040148547005600b400f971f062a0c4c0ba95e102ba46b456688a3157101062a3802902a2007cb8f83132bc200ac016801f0a125c7c18a83130082185413080cd227a) (ReplayFast.packedGroup 6 0x1a410584110006010c04d823d004600f2021ce8510c900f604a81108073007401380690006000410583d10822219440180390046139c04d873b0ebe519c2e4810508a2153a01cc01d009a151c00083d1004e01a4105841110c64334027949d0089009e0ff83f307e20fbc0dc946102c9009640194670216005ca0888a50d5a012c36288d50fa100867078dff1ac1006e0338d61030a063200cc257004a4222009c11901c5003e007801900360aec05b81cb09f201bc0108a63056629c40e5801b016e13e415d806f0042298c15980b3080200a4283809b289220044038803219a1fac1d6805f14320dcc0778013077e0da403382df010e1c74027837d030d008604b80a1226e026a00dc069001e00a40e5850709f2080c088807302b6203c40180210036096c13282b328ba009c00b82f30371009e1798266804301bc08882fd0a0e01cc03480290191006e36883e129560a8caa8809a801f141c00d8eab001e009c01c831327020efc010403980363aac002801b1d56009c034807501362684027806f04162c4a013c01b1d56072c01387b3000a065406b40279d56141c1898f4d14b6020c088809b0426151c1c8829705864dfa010d5370699006e284802700360b9c01094ab04b600f403482f304ce06e402680430a8d009e010809d0035008600d80b7004243bc0494021816e029a00dc0690a0e003c3d984f90042103c1f9801b013604ac02a80d7009a17242a3803904a20e44013403984ce43440dc401b8042103c0348039003602f4046401b8396008420780690072006c28384f9019a42f4769807f0412137c2708ea0804300840388004804313e404d800521de00f4045401b8036008415d808902460684034814b016e013413a80648113072c00d8021057602dc283800f087a0224034820b01360f740f68411004202dc43190cd009a0194ac1949d0371008600d81cb0a0e008404d90ef00d207b405880a7022201cc083805525e6053c0d0408d811a0752053c00505ea06540ea408d832a048a010d0bd0037141c00784f9007a0234049809d00fe00841ed825d0222141c27c807301da01a43f3801b25f6013a04ec2e72c7602ea049c50709f2026c062803d118601fe0f0807f03c5023601e843d016e022404d808b918601ba044d3ed014501fe039912c80ab026cb95829680a30fd4860936a800701a400d80550006001403f8051000a02247bf8023013501fe0cc81891fe2050a02ac069003601a403a809b223a0222028c06900a2026c001807f02de05dc0a69219031e02dc02a96ce80ff0a5c04d80032c9a200c4328005040a13ca028c00500ea01440b1819502a501460018051186a07947f8810880a3000c0ca8b21031e1d5c85e80d52bc5000e028804d0a8e000c04580a3011a01a404d807f05ce003c28380930dea487429d80f2812707b4049819707ba43440f58266812706ac0c4816503725a6cb26408d80d20232045c07f05ce000c026854700d2024c045407f8006014403f800f0a0e1a940888e8b019a0acc0028ecf05ea027203fc00f0a0e014405b86a51d1602d2001c4070052402402687012c46489c1f19325006e000c09f824f05fa3c2a007c07f009a003c05b81110ba202960399714801f013400785d10182013400785d10146026c028806900fe151c05280a705320a5a053c177029a43440c4400f80a201a403f804d0a8e003c04980a30136029414b90d105320622052cc350532058a049c05100d201342a38111032a30d40b1875727ca044c11f888e801f01fc026854700a2024c0a5817702c20684157800f03f2057a049c07f009a151c0288029008a013c0ae8f53264a05d203fc04d0a8e014403f82bd186a063c05180b701360624034949d029a203c868880302ee4fac15d812c80ff073416181ba80e300a4b1d40518e760a540a3926b00fe01a403a809b016e17e42069461289e50c486a95750ed208c404980db00a20014105828d00e245dc133407f80524c9439d407185521b440db80a5081a17e403882bb005243ec8c682a101ca1bb4a278575014e1e4c21d8081015901c615481b7014a1b4403f807109e101fe15488c100d21b4494e82a12c9e139c224845524d656541174071803a0aa405291a3289e1a0c20686d10a0e1c7439080a7054215d40fb80d300e2064401994db023a01fa052c06905660334877821b04163b440cf80d91bee141c038402d8052020a011c02300d200b2045c14b0346057a028c5f90bc100b60118051005a141c00e402d805a020402dc0711c7501460168051019e0eba028c5ed217a070c0678023000200b402d831f0e02022c0e980a50d4a148c8f6951f130a496c055805700a1029604080711c55022e011815880b73e247b781d3042e02fa028cf711f3a3e6c7d086470cde09fc16a88cb110e049a016c0cf00e9008e047971d217a030ca4f80cf0bda022c0e288a725d202949a08c57062e47fc1e080510be6135c28285090bc23d0c016922b149223142b986270c5e54b499086a7004500b62f690bd00a2022c45392e9014a07148ff80c31f7a3d0c067934118ae0c5c1e0805b0059030e2f6808b038a229c97485f30186135c4b181410a721842061c5ed2386022c0e288a725d202949a080c32456032c2e189868187170c8e5408b8be60eecaeb81dd011605b4b8e408b8be6)))) (q (q (ReplayFast.packedGroup 6 0x11e021806b0c52006e22b862709a6594a005c03f00d600740338039004a002c02396ca801700e400e803f00d6012c05d802509c2496c26f802d0aea00a4033801b00b2002c004955d0c65016601f8043003a019c01c802508ae1bf43d084d30f6a418414a80592569006e0ef807f00ea024c1e082772aba30bc62b83170036061a025c0351755011eaae81db03ba1024a91403f805a00740128575005200e401f81fd241a046c00d810c807f00e4016801d010202fa016c067004a00740234029803a019c012803f008e01cc00f804b005a0074014805c80e700fc033801d2df500a60418029003e012c046802d0072019c01b801d0a8e08d403982c91d2100fe00f802d003a004c00f804b0072019c01b803f241a108201fc01d004a15d400f804b005a00e40338037013200fc8ea84570f4201dc04d87b480ef04fc8db83df2b5d007e01c801e809700e40168067007a012c020c05f02e900b601c801d005a020c020808100ee02f41f08319018a024c9618222818b019c0648040817b01040338039084a10140ba407780ce00e44d98174808300e40338037003a009402084032706109404083df00ed010600e802d008600e40338037004a02f4020809b12ea01bc3c093a5027e485490f969d07c210848d9851d09e90106033801d011a00b401c8041006d02f6046802d0072019c01b801d012e010604086fb008203f4176409fae06081c37d894b1faa0d8c36f83808133026404f8d9902fe062c1408f548143387413f8e18813f026405e8d990302387413f8e168133028404c8f2d05023cca04cc0a10132090479540218042428474b8281212d00ee033803d013e00ec06280250072557450d403b818a009401d84570c4e15cc03384e900be032601c8174818b15e4074405d80ba049416882411ebd030e04882410251030614082931ecd02fe060808b811602fc1408e988183428c84882931d2102fe13f808a817b39a4733827f1cd902ee021806b007e150427084d302ce178431380bb01f601a428f40bb807e03ec870813c816b00e40d987930169011e23384650c46011a053c46708ca0054b6140a1826e3822010c0211d0e09048474099852609fc704408ba13209047444077827e108200cc0d1003242ac168908480bb386470a82c51c39014e03f81dd00ba43fc204923d0add011603b804d007a01f433e831d063e029c02280990a8e176c7a38053018e022c05d819d0f3248ba03ec0a100ee0eb4359867d014e1a04058854700a606bc96580bc80a7014c0bd807c817b09f429f822d047102860638077075a028405dc6b3016747540da40a1806a067c86e91d50d65022e13284e10d0219ec26f96cb0aea002c00482772a85021618c86390806442a03bc729009900ce01e8044804f00f404e400180d2009c000804c804f01a4036805300ae02cc2eb80448003009c0cf806902fa000403b8031006602147918f211e4e44ec1668f28810b15540428f99044e3e7a042cfa122763e6a019c19f000200cc042855322761f12042c0331ee602144d5822d1f0502160cf807700d20212000c07d094a12ec0008fb9004e3ea40be855500d2067c013819b011601f47db8645044e070444f88cd04763c6ca3f86870cd23cc416a8703049a091c7978f1d286a3c62045d05120b641741138f22800301f40348000804f01b4034808b004e073c94b408b806a02ec332808b014102ee2508f73017612840cf8f9a817707f425082471f71012632a80490f4500061718000811f023c00040b785c2000205ac2f9000102ce90d800081635cdc00040ad81ce0002031c063000102aeb2b80008153051400040a784e60002050c1570001027e1308000813b4ca4000409b8ae2000204cd6950001025e93d8000812b3e440004093a6c60002046c43f0001022e68a800081135c3c0004087a6ea000203fd22b000101d68e8800080e3477c000406fa3220002036c5ef000101ae304800080d316e400040678b6e0002032c5f10001017e2f9800080ab1424000404f8a0a0002026c6150001012e3098000808b184400040438c16000201ec5e5000100e62e68000804f47e400040258b860002011c023004a3a3c1628e96804b0b4416390a08047421c73d824120fd008613f82931d1d007e040801d8b96000200dc10104f1005e2d28b00801f130c056400580360082000c01d0002007c9928069000a044400e8001003e041c007801d0002005c1f093810151005e002806902220074380801705fa093a00bc0050222041c034801d0002007c007c06d0275001600080cf000a0acc066801d003e1c0400b800f1d9e39ac075809f29b23b6c11b8ecc802f04d4000400580023d3400e40038aa608ba000c005003a000c3808069004e000410583d10822218c432880321a60a5c00b819503d204442e480750136519ca2493eb022a042c04c942f24a653b4324874d067a1fc40f986ad27f61b140cf88d11c4a01ac3e44017852e000400e870107a2009c034820b08222194869880310c6212401c8003007a071c08481990046026c02a946728924faca179253022205a400b8115013219243a885470d5a00943ba80f8807b0a5c000801d0e020f4401380690416104443290d3100600f42a382cb0b4a4cd43b7876b03ce0594011809b27d650bc10e9252807b000400e83d1004e) (q (ReplayFast.packedGroup 5 0x3a6c252917c804f1a743cf4025801201b4010c18323ca45942528020802f0044036854700120052008c06d0081000e005805f00aa0194056801100061da400b4003801601b402f804f00aa009405680110012151c18f8002804b006c004806d06f25bec3d34023aa3e05ca010c0710037006c02d401f801200ca00ec4a50099006e0cf80808033003c01b400d801a00bc0544017802e2c82001d60b1fb100060008013001206cc0d680ab00320b4cace80030a8e006c3c984431e8d006e11788ed043d000e0008009016a000c05b4019800200240d983ab035a00640638799016a239404780892ccd000605580090002151c8b280159f9a3efc2ae8f44800301a4000809d08b20a42007c009010e013c00f8027001e006c8b282e90162003c992803524ba006c00a819f0026441c010830f003a1a0c0424021801e441c01391650026027c76a8edb050a3b6200fc01b001e009c00a819f054d0076007819f0f4d006e992800f033e009c254804900fa4a6200ad325001e067c0378097278a4e9448095f307c2092a007c3ad01560054013800e802b005400983ad264a012405580450d4d005600a84a3010d005633f802708d604ba007c7a70f524c64059800e80270154005c04d00130074009800900161e7490580148027002c3ce801d2416004c016808a8027009400e800b0f3a002490585750f2a019c7ba802d0042151c01d80130ac639fc124908c802b02440618138802700a401f400980161e7400e80670072004c22e805500363f4c0048b1f1faa1c0c7e74009803a002c3ce8039002615e401280670516119c00484650c46115c0118015008601ac05385e109ae438486185470f36014c00f40239e7e3ce41688e0e803f054461a899f1fad006e0128067003a01ac0218013014e13542f040138026002c3ca8fd900ce012c2a3401380161e7400e80670072009400f80b9008601acaae801a8017007401c800b004603740098067003a00f426b828b21fe3b7201ec023002601ac01e800b003a019c01285e1014e03c2011c067008d004e00e800b00ce008cb7d801f0025008e005801d00e602bc2bc805d00b20074033800b00e600e406b87b3015e4c648b7802280e7002c00e8067051603a202cc131030a04e47184047803a5bec00e800b003e043a01fc0a11c2d00a60608f6504823d8a005c02d003a019c01c8025007e151c005804700521e447ec804b91be3d12014c03f008601ac033802509a61784014800d0a3e4e5c3a087a0805300fc035804309a6178402a80250072019c00e800b008e02ec01484570dfa189c3d0851f0ed2005403d842101ae02b458080110b49) (ReplayFast.packedGroup 4 0xc0518065177200062008003000a0034008800113a9004603685472b86000c0518b8c8003218c86681d1028e0002006c06d0a8e570c6a9400580da151cae180131add000e036805f02ea005c002800d0006002407a400d8036129400540058022003400b800900da17542ed800522ca3a6c25282290055001600b8003001201b402f811f00120012008c00d002e000c004806d0baa176c33f913b2df6127c8a5854900c21e64002400d802e000c036805f001a49d43148031004900360068011003a005c001800900da00840bc80ff2186452c8a6869d0f49008602f800d0022007400b8003001201b400d943f004a430c8a5914d004d007600b806300060024036805f250a04cc090920524ea001400d835b0016128c1174011801a005c001800900da017c008928502420d7c902800500ae3ef2008c00d002e000c004806d00be0044314943f234e008c0bc4011801200440c1835f00090046004806d0039003600b8003001201b4006813f0022008200ec01d22c9004602f8011002e018c004806d0c520184973914b0d3a013425292b3045d00360018009005200340bc80950035003600b8057001a01e2014c011002e01b44c3914b0c5e3522008c017001201b400889872296453401384668023005c001800900da00440c191652276))) (q (ReplayFast.packedGroup 2 0x151c18683cf000e0fd4597805110c62194435876f0ed643243dd86d900020024036854700be17542ed81bd20fa21642888c34800f019402f80011879001602f80131876000603280010026375403280011b2e001403680650002151c4ea830d10c621948668803293a001c9f58ca8800f09c4003400580da) (q (ReplayFast.packedGroup 1 0x2c035806d0002003c02f81750006129400a400380be0004007806d02ea002c03580f500310006000806d0006028c02f8b410002017c60e800500da) (ReplayFast.packedGroup 0 0x3e01b42a3800b00d601b40008019001e000c16180a48007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39065 : (runProg 6 (evenMask 217) (s39065,get4 s39065 0) p39065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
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
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h46 h47 h62 h64 h72 h80 h84 h91 h102 h103 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u13 := (R (R (R (R Z6345 u16 16) u64 64) u80 80) u128 128)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u125 := (R (R (R (R Z6348 u16 16) u64 64) u80 80) u128 128)
  have good : Claims4 f s39065 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3451,(R (R Z7563 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R Z930 u84 84),(R (R (R Z4483 u39 39) u91 91) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1569 29),Z5240,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z6742,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3661,(R (R Z7747 u64 64) u128 128),(R (R Z192 u72 72) u84 84)⟩,⟨Z1114,Z4720,Z1114,Z1114⟩,⟨Z1827,(R Z5448 u91 91),Z1827,Z1827⟩,⟨(R u113 Z2605 113),Z6849,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3861,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u8 Z1215 8),(R (R Z5004 u39 39) u103 103),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2050 8),Z5567,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2840,(R (R Z7162 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z568,(R Z4205 u91 91),Z568,Z568⟩,⟨Z1376,Z5121,Z1376,Z1376⟩,⟨Z2235,(R Z5701 u91 91),Z2235,Z2235⟩,⟨(R u124 Z3030 124),(R (R Z7412 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3510,(R (R Z7617 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R (R Z983 u84 84) u91 91),(R (R Z4524 u39 39) u103 103),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R Z1653 u80 80),Z5262,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2505 49),Z6777,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3733,Z7806,(R u8 Z261 8)⟩,⟨Z1144,Z4924,Z1144,Z1144⟩,⟨Z1848,(R (R Z5481 u39 39) u103 103),Z1848,Z1848⟩,⟨Z2666,(R (R Z6886 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨Z491,Z3886,Z491,Z491⟩,⟨Z1254,(R (R Z5035 u39 39) u103 103),Z1254,Z1254⟩,⟨Z2136,Z5598,Z2136,Z2136⟩,⟨Z2876,Z7238,Z2876,Z2876⟩⟩,⟨⟨Z600,Z4233,Z600,Z600⟩,⟨Z1425,Z5144,Z1425,Z1425⟩,⟨Z2257,Z5738,Z2257,Z2257⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7438 u16 16) u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3563,(R (R Z7659 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u20 Z1001 20),(R (R Z4623 u39 39) u103 103),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1735 u38 38),Z5293,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2523 49),Z6795,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3771,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1175,Z4959,Z1175,Z1175⟩,⟨Z1867,Z5511,Z1867,Z1867⟩,⟨(R u62 Z2749 62),(R (R Z7021 u64 64) u128 128),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z509,Z4101,Z509,Z509⟩,⟨Z1322,(R (R Z5065 u39 39) u103 103),Z1322,Z1322⟩,⟨Z2177,Z5632,Z2177,Z2177⟩,⟨(R u113 Z2927 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4344,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1489 93),Z5177,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2279,Z5785,Z2279,Z2279⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7461 u16 16) u80 80),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R (R Z7704 u64 64) u128 128),(R u65 Z129 65)⟩,⟨(R u29 Z1057 29),Z4656,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1800,Z5426,Z1800,Z1800⟩,⟨(R u113 Z2556 113),Z6823,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3821,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1198,Z4980,Z1198,Z1198⟩,⟨(R u102 Z1963 102),Z5536,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2802,(R (R Z7080 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z536,(R Z4144 u91 91),Z536,Z536⟩,⟨Z1350,Z5101,Z1350,Z1350⟩,⟨Z2205,(R Z5666 u91 91),Z2205,Z2205⟩,⟨(R u124 Z2987 124),Z7356,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z776 u77 77),(R Z4424 u91 91),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1528 93),Z5218,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z5849,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3339,(R (R Z7500 u64 64) u128 128),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,Z7571,(R u65 Z19 65)⟩,⟨Z934,(R Z4492 u91 91),Z934,Z934⟩,⟨(R u93 Z1593 93),Z5246,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2466,Z6756,Z2466,Z2466⟩⟩,⟨⟨(R u1 Z207 1),Z3707,(R (R Z7758 u64 64) u128 128),(R u1 Z207 1)⟩,⟨Z1122,Z4908,Z1122,Z1122⟩,⟨Z1831,(R (R Z5456 u39 39) u103 103),Z1831,Z1831⟩,⟨(R u113 Z2615 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z462,Z3874,Z462,Z462⟩,⟨(R u20 Z1219 20),Z5008,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u102 Z2070 102),Z5573,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2846,(R (R Z7187 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z575,Z4212,Z575,Z575⟩,⟨Z1383,(R Z5127 u91 91),Z1383,Z1383⟩,⟨Z2239,Z5711,Z2239,Z2239⟩,⟨Z3042,(R (R Z7423 u16 16) u80 80),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3524,(R (R Z7632 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R Z988 u91 91),Z4551,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5269 u39 39) u103 103),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2509 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z290,Z3741,(R (R Z7817 u64 64) u128 128),Z290⟩,⟨Z1148,(R (R Z4929 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1854,(R (R Z5487 u39 39) u103 103),Z1854,Z1854⟩,⟨(R u49 Z2682 49),Z6905,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z497,Z4063,Z497,Z497⟩,⟨Z1278,Z5042,Z1278,Z1278⟩,⟨Z2150,Z5604,Z2150,Z2150⟩,⟨Z2885,Z7242,Z2885,Z2885⟩⟩,⟨⟨Z611,Z4237,Z611,Z611⟩,⟨(R u124 Z1452 124),Z5151,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2267 u60 60),Z5749,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7444 u16 16) u80 80),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3572,(R (R Z7672 u64 64) u128 128),(R u1 Z101 1)⟩,⟨(R u20 Z1005 20),(R (R Z4628 u39 39) u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u102 Z1750 102),Z5299,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2527 49),Z6806,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3794,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1180,Z4965,Z1180,Z1180⟩,⟨Z1871,Z5520,Z1871,Z1871⟩,⟨Z2764,(R (R Z7067 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z513,Z4105,Z513,Z513⟩,⟨Z1329,Z5069,Z1329,Z1329⟩,⟨Z2183,Z5638,Z2183,Z2183⟩,⟨(R u113 Z2939 113),Z7313,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z722 u77 77),Z4367,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1500,Z5183,Z1500,Z1500⟩,⟨(R u124 Z2284 124),(R (R Z5822 u39 39) u103 103),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3317,(R (R Z7471 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3617,Z7712,(R u8 Z146 8)⟩,⟨(R u93 Z1077 93),Z4671,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1814 u103 103),Z5432,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,Z6831,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z376 8),Z3826,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R u20 Z1202 20),Z4986,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u102 Z1968 102),(R (R Z5543 u39 39) u103 103),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2815,Z7088,Z2815,Z2815⟩⟩,⟨⟨Z545,(R (R Z4160 u39 39) u103 103),Z545,Z545⟩,⟨Z1355,Z5105,Z1355,Z1355⟩,⟨(R Z2212 u47 47),(R (R (R Z5680 u39 39) u91 91) u103 103),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2999,(R (R Z7382 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4437 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1534 93),Z5224,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z5865,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3393,Z7516,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,Z7580,(R u65 Z23 65)⟩,⟨(R u20 Z943 20),(R Z4496 u91 91),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R Z1627 u16 16),(R Z5251 u91 91),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6766,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,(R (R Z7775 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1133,(R (R Z4913 u39 39) u103 103),Z1133,Z1133⟩,⟨Z1835,Z5460,Z1835,Z1835⟩,⟨Z2628,(R (R Z6862 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨Z472,Z3878,Z472,Z472⟩,⟨Z1231,Z5015,Z1231,Z1231⟩,⟨(R u45 Z2084 45),Z5583,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2864 u64 64),(R (R Z7195 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z585,(R (R Z4223 u39 39) u103 103),Z585,Z585⟩,⟨Z1413,(R Z5132 u91 91),Z1413,Z1413⟩,⟨Z2243,(R (R Z5726 u39 39) u103 103),Z2243,Z2243⟩,⟨(R u124 Z3086 124),(R (R Z7429 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3530,Z7637,(R u65 Z63 65)⟩,⟨(R u20 Z993 20),Z4564,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5273,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3760,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1164,Z4933,Z1164,Z1164⟩,⟨Z1858,Z5493,Z1858,Z1858⟩,⟨(R u113 Z2708 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z501,Z4081,Z501,Z501⟩,⟨Z1307,Z5050,Z1307,Z1307⟩,⟨(R Z2158 u46 46),Z5612,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z2890 u128 128),Z7261,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z615,Z4313,Z615,Z615⟩,⟨(R u29 Z1468 29),(R (R Z5165 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2271 124),(R (R Z5764 u39 39) u103 103),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7448 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,Z7688,(R u65 Z115 65)⟩,⟨(R u20 Z1009 20),(R (R Z4633 u39 39) u103 103),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u102 Z1755 102),Z5309,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2532 49),Z6812,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3810,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1186,Z4969,Z1186,Z1186⟩,⟨(R u109 Z1917 109),(R Z5525 u91 91),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u102 Z2776 102),(R (R Z7071 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z519,Z4119,Z519,Z519⟩,⟨Z1337,(R Z5090 u91 91),Z1337,Z1337⟩,⟨Z2187,(R Z5653 u91 91),Z2187,Z2187⟩,⟨(R u62 Z2953 62),(R (R Z7331 u64 64) u128 128),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R Z4389 u39 39) u103 103),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5209,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2290,(R (R Z5828 u39 39) u103 103),Z2290,Z2290⟩,⟨Z3321,(R (R Z7479 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z3632,(R (R Z7729 u64 64) u128 128),(R u20 (R u8 Z160 8) 20)⟩,⟨Z1095,Z4679,Z1095,Z1095⟩,⟨Z1819,Z5437,Z1819,Z1819⟩,⟨(R u49 Z2579 49),(R (R Z6838 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3842,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1206 20),(R Z4992 u91 91),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u102 Z1973 102),Z5547,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2822,Z7110,Z2822,Z2822⟩⟩,⟨⟨(R Z559 u91 91),Z4168,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1359,Z5110,Z1359,Z1359⟩,⟨Z2218,(R (R (R Z5686 u39 39) u91 91) u103 103),Z2218,Z2218⟩,⟨Z3017,(R (R Z7400 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4452,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),Z5229,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2411 109),Z6720,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3401,Z7532,Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,Z7602,(R u65 Z27 65)⟩,⟨Z954,Z4515,Z954,Z954⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5257 u91 91),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2493 49),Z6771,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3724,(R (R Z7786 u64 64) u128 128),(R u8 Z249 8)⟩,⟨Z1139,Z4917,Z1139,Z1139⟩,⟨Z1840,Z5467,Z1840,Z1840⟩,⟨(R u124 Z2659 124),(R (R Z6873 u64 64) u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z483,Z3882,Z483,Z483⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5029 u39 39) u103 103),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u109 Z2116 109),(R Z5592 u91 91),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2869,Z7206,Z2869,Z2869⟩⟩,⟨⟨(R Z591 u16 16),Z4228,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u20 Z1418 20),(R (R Z5140 u39 39) u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2249,Z5732,Z2249,Z2249⟩,⟨(R u124 Z3093 124),(R (R Z7434 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3538,Z7646,(R u65 Z67 65)⟩,⟨(R u20 Z997 20),Z4575,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5287 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3764,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1170,(R Z4954 u91 91),Z1170,Z1170⟩,⟨Z1862,Z5499,Z1862,Z1862⟩,⟨Z2734,(R (R Z6958 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z505,(R (R Z4091 u39 39) u103 103),Z505,Z505⟩,⟨Z1315,Z5060,Z1315,Z1315⟩,⟨Z2166,(R (R Z5626 u39 39) u103 103),Z2166,Z2166⟩,⟨(R u49 Z2895 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z4339 u39 39) u103 103),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5171 u39 39) u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2275,Z5774,Z2275,Z2275⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7455 u16 16) u80 80),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3593,(R (R Z7696 u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R u20 Z1015 20),(R (R Z4648 u39 39) u103 103),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1765,Z5421,Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z6819,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3816,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1194,Z4974,Z1194,Z1194⟩,⟨(R u102 Z1956 102),(R Z5531 u91 91),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2789,(R (R Z7075 u16 16) u80 80),Z2789,Z2789⟩⟩,⟨⟨Z525,Z4124,Z525,Z525⟩,⟨Z1345,Z5095,Z1345,Z1345⟩,⟨Z2193,(R Z5658 u91 91),Z2193,Z2193⟩,⟨(R Z2970 u60 60),Z7346,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4396,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5214 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2315 109),Z5839,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3331,(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3641,Z7735,(R (R Z188 u72 72) u84 84)⟩,⟨Z1105,Z4694,Z1105,Z1105⟩,⟨Z1823,(R Z5443 u91 91),Z1823,Z1823⟩,⟨(R u49 Z2591 49),Z6842,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3853,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u8 Z1211 8),(R Z4997 u91 91),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2030,(R (R Z5561 u39 39) u103 103),Z2030,Z2030⟩,⟨(R Z2836 u103 103),(R (R Z7127 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z563 u91 91),Z4176,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨Z1368,Z5116,Z1368,Z1368⟩,⟨Z2224,(R Z5693 u91 91),Z2224,Z2224⟩,⟨(R Z3021 u60 60),(R (R Z7405 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z908,Z4468,Z908,Z908⟩,⟨(R u29 Z1565 29),(R Z5235 u91 91),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2424 109),Z6734,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3432,Z7550,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3452,(R (R Z7565 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R Z931 u84 84),(R (R (R Z4484 u39 39) u91 91) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1581 93),Z5241,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R Z6747 u64 64) u128 128),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3665,Z7748,(R (R Z193 u72 72) u84 84)⟩,⟨Z1116,Z4904,Z1116,Z1116⟩,⟨Z1828,(R Z5449 u91 91),Z1828,Z1828⟩,⟨(R u113 Z2612 113),Z6850,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3866,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1216,Z5005,Z1216,Z1216⟩,⟨(R (R Z2051 u38 38) u39 39),Z5568,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2841,(R (R Z7169 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z569,(R Z4207 u91 91),Z569,Z569⟩,⟨Z1380,Z5122,Z1380,Z1380⟩,⟨Z2236,(R Z5704 u91 91),Z2236,Z2236⟩,⟨(R u124 Z3031 124),(R (R Z7414 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3512,(R (R Z7622 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R (R Z984 u84 84) u91 91),Z4527,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R Z1654 u128 128),Z5263,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2506 113),(R (R Z6778 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z281,Z3735,(R (R Z7807 u64 64) u128 128),Z281⟩,⟨Z1145,(R Z4925 u91 91),Z1145,Z1145⟩,⟨Z1850,(R (R Z5482 u39 39) u103 103),Z1850,Z1850⟩,⟨(R u124 Z2668 124),Z6889,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z492,Z4051,Z492,Z492⟩,⟨(R u29 Z1255 29),Z5037,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2139,(R (R Z5600 u39 39) u103 103),Z2139,Z2139⟩,⟨Z2878,Z7239,Z2878,Z2878⟩⟩,⟨⟨Z601,Z4234,Z601,Z601⟩,⟨(R u20 Z1427 20),Z5147,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2260,Z5739,Z2260,Z2260⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7440 u16 16) u80 80),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3564,Z7660,Z88⟩,⟨(R u20 Z1002 20),(R (R Z4624 u39 39) u103 103),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1736,Z5294,Z1736,Z1736⟩,⟨(R u49 Z2524 49),Z6800,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z340,Z3773,Z340,Z340⟩,⟨Z1177,Z4960,Z1177,Z1177⟩,⟨Z1868,(R (R Z5513 u39 39) u103 103),Z1868,Z1868⟩,⟨(R u62 Z2752 62),(R (R Z7038 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z510,Z4102,Z510,Z510⟩,⟨Z1323,Z5066,Z1323,Z1323⟩,⟨Z2179,Z5633,Z2179,Z2179⟩,⟨(R u113 Z2928 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4347,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1490 93),Z5178,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 Z2280 124),(R (R Z5817 u39 39) u103 103),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7462 u16 16) u80 80),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,Z7705,(R u65 Z130 65)⟩,⟨Z1065,Z4659,Z1065,Z1065⟩,⟨Z1811,Z5427,Z1811,Z1811⟩,⟨(R u113 Z2557 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3822,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1199,Z4981,Z1199,Z1199⟩,⟨(R u102 Z1965 102),Z5537,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2805,(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128),Z2805,Z2805⟩⟩,⟨⟨Z539,Z4152,Z539,Z539⟩,⟨Z1352,Z5102,Z1352,Z1352⟩,⟨Z2209,(R Z5667 u91 91),Z2209,Z2209⟩,⟨(R u124 Z2988 124),Z7362,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4427,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),Z5221,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2356 109),Z5853,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3340,Z7501,Z3340,Z3340⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,Z7572,(R u65 Z20 65)⟩,⟨Z936,(R Z4493 u91 91),Z936,Z936⟩,⟨(R u93 Z1594 93),(R Z5247 u91 91),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2472,Z6758,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z221 65),Z3708,Z7769,(R u65 Z221 65)⟩,⟨Z1124,(R Z4909 u91 91),Z1124,Z1124⟩,⟨Z1832,Z5457,Z1832,Z1832⟩,⟨(R u113 Z2616 113),Z6856,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z465,Z3875,Z465,Z465⟩,⟨(R u20 (R u8 Z1220 8) 20),Z5011,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨Z2073,Z5576,Z2073,Z2073⟩,⟨Z2850,(R (R Z7190 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z579,Z4213,Z579,Z579⟩,⟨Z1384,(R Z5128 u91 91),Z1384,Z1384⟩,⟨Z2240,Z5713,Z2240,Z2240⟩,⟨(R Z3051 u91 91),(R (R Z7426 u16 16) u80 80),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,Z7634,(R u1 Z44 1)⟩,⟨(R u20 Z990 20),(R (R Z4559 u39 39) u103 103),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5270,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2510 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3756,(R (R Z7822 u64 64) u128 128),(R u102 Z291 102)⟩,⟨Z1155,Z4930,Z1155,Z1155⟩,⟨Z1855,Z5488,Z1855,Z1855⟩,⟨(R u49 Z2687 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z498,(R Z4075 u91 91),Z498,Z498⟩,⟨(R u93 Z1286 93),Z5043,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,Z5607,Z2151,Z2151⟩,⟨(R Z2887 u128 128),Z7257,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z612 u80 80),Z4240,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1455 124),Z5152,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2268 u60 60),(R (R Z5761 u39 39) u103 103),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7445 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3574,(R (R Z7677 u64 64) u128 128),(R u1 Z102 1)⟩,⟨(R u20 Z1006 20),(R (R Z4629 u39 39) u103 103),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u102 Z1751 102),Z5302,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2528 49),Z6807,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3795,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1181,Z4966,Z1181,Z1181⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z5521 u91 91),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u102 Z2770 102),(R (R Z7068 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z515,Z4107,Z515,Z515⟩,⟨Z1330,Z5072,Z1330,Z1330⟩,⟨Z2184,Z5639,Z2184,Z2184⟩,⟨(R Z2942 u125 125),Z7318,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z724,Z4372,Z724,Z724⟩,⟨(R u29 Z1501 29),Z5186,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u124 Z2285 124),(R (R Z5823 u39 39) u103 103),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3318,(R (R Z7472 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z147 8) 20),Z3618,Z7716,(R u20 (R u8 Z147 8) 20)⟩,⟨(R u93 Z1082 93),Z4672,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1815,Z5433,Z1815,Z1815⟩,⟨(R u49 Z2576 49),Z6832,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3827,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1203,Z4987,Z1203,Z1203⟩,⟨(R u102 Z1969 102),Z5544,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2817,Z7089,Z2817,Z2817⟩⟩,⟨⟨Z547,Z4163,Z547,Z547⟩,⟨Z1356,(R (R Z5107 u39 39) u103 103),Z1356,Z1356⟩,⟨Z2213,(R (R (R Z5681 u39 39) u91 91) u103 103),Z2213,Z2213⟩,⟨Z3011,(R (R Z7391 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4439 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1552 u126 126),Z5225,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2362 109),Z6713,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3395,(R (R Z7521 u64 64) u128 128),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,Z7582,(R u65 Z24 65)⟩,⟨(R u20 Z944 20),(R Z4509 u91 91),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R Z1628 u64 64),(R Z5252 u91 91),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6768,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z233 65),Z3718,Z7776,(R u65 Z233 65)⟩,⟨Z1134,Z4914,Z1134,Z1134⟩,⟨Z1836,Z5463,Z1836,Z1836⟩,⟨(R u20 Z2635 20),Z6863,(R u20 Z2635 20),(R u20 Z2635 20)⟩⟩,⟨⟨Z475,Z3879,Z475,Z475⟩,⟨Z1236,Z5016,Z1236,Z1236⟩,⟨(R u45 Z2096 45),(R Z5587 u91 91),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2865 u64 64),(R (R Z7197 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4224 u39 39) u103 103),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1414,(R Z5133 u91 91),Z1414,Z1414⟩,⟨Z2244,(R (R Z5727 u39 39) u103 103),Z2244,Z2244⟩,⟨(R u124 Z3087 124),(R (R Z7430 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,(R (R Z7642 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R u20 Z994 20),Z4567,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5276,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z300,Z3761,Z300,Z300⟩,⟨Z1167,Z4936,Z1167,Z1167⟩,⟨Z1859,Z5494,Z1859,Z1859⟩,⟨(R u113 Z2719 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z502,Z4083,Z502,Z502⟩,⟨Z1309,Z5053,Z1309,Z1309⟩,⟨(R Z2159 u46 46),Z5613,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2891 u128 128),Z7266,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z616 u80 80),Z4320,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z5166 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2272,(R (R Z5767 u39 39) u103 103),Z2272,Z2272⟩,⟨Z3211,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3579,Z7689,(R u65 Z116 65)⟩,⟨(R u20 Z1010 20),(R (R Z4635 u39 39) u103 103),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u102 Z1756 102),Z5418,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2549 113),Z6815,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3811,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1187,(R (R Z4971 u39 39) u103 103),Z1187,Z1187⟩,⟨(R u102 Z1951 102),(R Z5526 u91 91),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u102 Z2779 102),(R (R Z7072 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z520,Z4120,Z520,Z520⟩,⟨Z1341,Z5091,Z1341,Z1341⟩,⟨Z2188,(R (R (R Z5655 u39 39) u91 91) u103 103),Z2188,Z2188⟩,⟨(R u62 Z2963 62),Z7336,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R Z4391 u39 39) u103 103),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1505 29),(R Z5210 u91 91),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),(R (R Z5831 u39 39) u103 103),(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61)⟩,⟨Z3323,(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3633,(R (R Z7731 u64 64) u128 128),(R u20 Z161 20)⟩,⟨Z1099,Z4680,Z1099,Z1099⟩,⟨Z1820,Z5438,Z1820,Z1820⟩,⟨(R u49 Z2586 49),Z6839,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3845,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u20 (R u8 Z1207 8) 20),(R (R (R Z4994 u39 39) u91 91) u103 103),(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨(R u102 Z1974 102),Z5550,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2828,Z7114,Z2828,Z2828⟩⟩,⟨⟨Z560,Z4170,Z560,Z560⟩,⟨Z1362,Z5111,Z1362,Z1362⟩,⟨Z2219,(R Z5688 u91 91),Z2219,Z2219⟩,⟨Z3018,(R (R Z7402 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z883,Z4453,Z883,Z883⟩,⟨(R u29 Z1556 29),Z5230,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2412 109),Z6723,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3417,Z7536,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3498,(R (R Z7604 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z955,Z4516,Z955,Z955⟩,⟨(R (R Z1632 u16 16) u64 64),Z5258,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2497 49),Z6772,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3726,Z7797,(R u8 Z250 8)⟩,⟨Z1140,Z4920,Z1140,Z1140⟩,⟨Z1841,Z5468,Z1841,Z1841⟩,⟨Z2660,(R (R Z6877 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨Z486,Z3883,Z486,Z486⟩,⟨(R Z1251 u72 72),(R (R Z5030 u39 39) u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u109 Z2121 109),(R Z5593 u91 91),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2870,Z7218,Z2870,Z2870⟩⟩,⟨⟨Z593,Z4229,Z593,Z593⟩,⟨Z1419,Z5141,Z1419,Z1419⟩,⟨Z2251,Z5733,Z2251,Z2251⟩,⟨(R u124 Z3094 124),(R (R Z7435 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3539,(R (R Z7651 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R u20 Z998 20),Z4587,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5288 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2520 113),(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3765,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1171,Z4955,Z1171,Z1171⟩,⟨Z1863,Z5502,Z1863,Z1863⟩,⟨(R u62 Z2736 62),Z6971,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z506,(R (R Z4092 u39 39) u103 103),Z506,Z506⟩,⟨Z1316,(R Z5061 u91 91),Z1316,Z1316⟩,⟨Z2170,(R (R Z5627 u39 39) u103 103),Z2170,Z2170⟩,⟨(R u49 Z2908 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),(R (R Z4340 u39 39) u103 103),(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u93 Z1484 93),Z5172,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2276 124),Z5775,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7456 u16 16) u80 80),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3594,Z7698,(R u65 Z126 65)⟩,⟨Z1042,Z4649,Z1042,Z1042⟩,⟨Z1785,(R (R Z5423 u39 39) u103 103),Z1785,Z1785⟩,⟨(R u113 Z2553 113),Z6820,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3817,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1195,Z4975,Z1195,Z1195⟩,⟨(R u102 Z1957 102),Z5532,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2792,(R (R Z7076 u16 16) u80 80),Z2792,Z2792⟩⟩,⟨⟨Z530,Z4132,Z530,Z530⟩,⟨Z1347,Z5096,Z1347,Z1347⟩,⟨Z2197,(R Z5659 u91 91),Z2197,Z2197⟩,⟨(R u124 Z2975 124),(R (R Z7352 u64 64) u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4402,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5215,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2318 109),Z5842,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3333,Z7489,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3642,(R (R Z7740 u64 64) u128 128),(R Z189 u72 72)⟩,⟨Z1107,Z4695,Z1107,Z1107⟩,⟨Z1824,(R Z5444 u91 91),Z1824,Z1824⟩,⟨(R u113 Z2602 113),Z6846,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3854,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1212 20),(R Z4998 u91 91),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2047,(R (R Z5562 u39 39) u103 103),Z2047,Z2047⟩,⟨(R Z2837 u103 103),(R (R Z7151 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z564 u91 91),Z4188,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1369,Z5117,Z1369,Z1369⟩,⟨Z2229,(R Z5694 u91 91),Z2229,Z2229⟩,⟨(R Z3023 u60 60),(R (R Z7406 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z926,(R Z4469 u91 91),Z926,Z926⟩,⟨(R u29 Z1566 29),Z5236,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2433 u103 103),Z6736,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3433,(R (R Z7551 u64 64) u128 128),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3454,Z7567,(R u1 Z16 1)⟩,⟨(R Z932 u84 84),(R Z4488 u91 91),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1582 93),Z5242,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R Z6749 u16 16) u80 80),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3668,(R (R Z7753 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1117,Z4906,Z1117,Z1117⟩,⟨Z1829,(R Z5450 u91 91),Z1829,Z1829⟩,⟨(R u113 Z2613 113),Z6853,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨(R u8 Z1217 8),Z5006,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u102 Z2067 102),Z5571,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2843,(R (R Z7173 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z573,(R Z4208 u91 91),Z573,Z573⟩,⟨Z1381,Z5123,Z1381,Z1381⟩,⟨Z2237,(R (R Z5709 u39 39) u103 103),Z2237,Z2237⟩,⟨(R u124 Z3033 124),(R (R Z7417 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R (R Z7626 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R Z985 u84 84),Z4531,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5264,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2507 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3737,(R (R Z7814 u64 64) u128 128),(R u102 Z282 102)⟩,⟨Z1146,Z4926,Z1146,Z1146⟩,⟨Z1851,(R (R Z5483 u39 39) u103 103),Z1851,Z1851⟩,⟨(R u124 Z2671 124),Z6893,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z495,Z4055,Z495,Z495⟩,⟨(R u29 Z1260 29),Z5038,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2140,Z5601,Z2140,Z2140⟩,⟨Z2879,Z7240,Z2879,Z2879⟩⟩,⟨⟨Z605,Z4235,Z605,Z605⟩,⟨(R u20 Z1430 20),(R (R Z5149 u39 39) u103 103),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R Z2263 u60 60),Z5743,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3102 124),(R (R Z7441 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3566,(R (R Z7666 u64 64) u128 128),(R u1 Z99 1)⟩,⟨(R u20 Z1003 20),(R (R Z4625 u39 39) u103 103),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1737 u38 38),Z5297,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2525 49),Z6803,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z343,Z3774,Z343,Z343⟩,⟨Z1178,Z4961,Z1178,Z1178⟩,⟨Z1869,Z5515,Z1869,Z1869⟩,⟨(R Z2757 u38 38),(R (R Z7053 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z511,Z4103,Z511,Z511⟩,⟨Z1327,Z5067,Z1327,Z1327⟩,⟨Z2180,Z5634,Z2180,Z2180⟩,⟨(R u113 Z2933 113),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4350,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1493 93),Z5179,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 Z2282 124),(R (R Z5818 u39 39) u103 103),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u128 128),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3615,Z7706,Z139⟩,⟨(R u93 Z1070 93),Z4660,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1812 u103 103),Z5430,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2558 113),Z6829,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3823,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1200,(R (R Z4983 u39 39) u103 103),Z1200,Z1200⟩,⟨(R u102 Z1966 102),Z5538,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2808 u39 39),Z7084,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z542,(R (R Z4157 u39 39) u103 103),Z542,Z542⟩,⟨Z1353,(R Z5103 u91 91),Z1353,Z1353⟩,⟨(R Z2210 u47 47),(R Z5668 u91 91),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2992,Z7364,Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4431,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),Z5222,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5856,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3388,Z7506,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R (R Z7577 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u20 Z941 20),(R Z4494 u91 91),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1595 93),(R Z5248 u91 91),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2482 u128 128),(R (R Z6763 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z226 65),Z3710,Z7770,(R u65 Z226 65)⟩,⟨Z1127,Z4910,Z1127,Z1127⟩,⟨Z1833,Z5458,Z1833,Z1833⟩,⟨(R u113 Z2617 113),Z6857,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z466,Z3876,Z466,Z466⟩,⟨(R u8 Z1221 8),(R (R Z5013 u39 39) u103 103),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5577,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2856,(R (R Z7191 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z580,Z4215,Z580,Z580⟩,⟨Z1385,(R (R (R Z5130 u39 39) u91 91) u103 103),Z1385,Z1385⟩,⟨Z2241,Z5716,Z2241,Z2241⟩,⟨(R u124 Z3080 124),(R (R Z7427 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3527,Z7635,(R u1 Z45 1)⟩,⟨(R u20 Z991 20),(R (R Z4560 u39 39) u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5271,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3758,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1158,Z4931,Z1158,Z1158⟩,⟨Z1856,Z5489,Z1856,Z1856⟩,⟨(R u49 Z2688 49),(R (R Z6934 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z499,(R Z4076 u91 91),Z499,Z499⟩,⟨(R u93 Z1287 93),Z5046,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,(R (R Z5609 u39 39) u103 103),Z2152,Z2152⟩,⟨(R Z2888 u128 128),Z7259,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z613 u80 80),Z4251,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u124 Z1458 124),Z5153,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2269,(R (R Z5762 u39 39) u103 103),Z2269,Z2269⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7446 u16 16) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R (R Z7681 u64 64) u128 128),(R u1 Z104 1)⟩,⟨(R u20 Z1007 20),(R (R Z4631 u39 39) u103 103),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1752,Z5303,Z1752,Z1752⟩,⟨(R u49 Z2530 49),Z6808,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3799,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1183,(R Z4967 u91 91),Z1183,Z1183⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z5522 u91 91),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u102 Z2772 102),(R (R Z7069 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z516,Z4108,Z516,Z516⟩,⟨Z1335,Z5088,Z1335,Z1335⟩,⟨Z2185,Z5642,Z2185,Z2185⟩,⟨Z2946,(R (R Z7319 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4381,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),Z5189,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u124 Z2287 124),(R (R Z5824 u39 39) u103 103),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3319,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z3619,(R (R Z7717 u64 64) u128 128),(R u20 (R u8 Z158 8) 20)⟩,⟨(R u93 Z1083 93),Z4674,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),(R (R Z5435 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),Z6833,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3829,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u8 Z1204 8),Z4990,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u102 Z1971 102),Z5545,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2818,(R (R Z7094 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z551,Z4164,Z551,Z551⟩,⟨Z1357,Z5108,Z1357,Z1357⟩,⟨(R Z2215 u47 47),(R (R (R Z5682 u39 39) u91 91) u103 103),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3012,(R (R Z7398 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4440 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,(R (R Z5227 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z6716 u16 16) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3397,Z7522,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R (R Z7587 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u20 Z945 20),(R Z4511 u91 91),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5253 u91 91),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6769,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R Z244 u77 77),Z3719,(R (R Z7781 u64 64) u128 128),(R Z244 u77 77)⟩,⟨Z1135,Z4915,Z1135,Z1135⟩,⟨Z1837,(R (R Z5465 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u20 Z2647 20),(R (R Z6868 u64 64) u128 128),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z476,Z3880,Z476,Z476⟩,⟨Z1242,Z5017,Z1242,Z1242⟩,⟨(R u109 Z2110 109),(R Z5588 u91 91),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2866 u64 64),(R (R Z7198 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4225,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u20 Z1415 20),(R Z5137 u91 91),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2246,(R (R Z5728 u39 39) u103 103),Z2246,Z2246⟩,⟨(R u124 Z3088 124),(R (R Z7432 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3533,Z7643,(R u65 Z65 65)⟩,⟨(R u20 Z995 20),Z4568,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5285 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3762,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1168,Z4952,Z1168,Z1168⟩,⟨Z1860,Z5495,Z1860,Z1860⟩,⟨(R u113 Z2720 113),(R (R (R (R Z6945 u16 16) u64 64) u80 80) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z503,Z4084,Z503,Z503⟩,⟨Z1310,Z5058,Z1310,Z1310⟩,⟨(R Z2161 u46 46),Z5616,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z2892 u128 128),(R (R Z7293 u16 16) u80 80),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z617 u80 80),Z4327,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1474 29),(R (R Z5167 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2273,Z5770,Z2273,Z2273⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z7453 u16 16) u80 80),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,Z7691,(R u65 Z117 65)⟩,⟨(R u20 Z1011 20),(R (R Z4636 u39 39) u103 103),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u102 Z1757 102),(R Z5419 u91 91),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2550 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3813,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1190,Z4972,Z1190,Z1190⟩,⟨(R u102 Z1953 102),(R Z5527 u91 91),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2782 u126 126),(R (R Z7073 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z522,Z4121,Z522,Z522⟩,⟨Z1343,Z5092,Z1343,Z1343⟩,⟨Z2189,(R Z5656 u91 91),Z2189,Z2189⟩,⟨(R u62 Z2964 62),Z7344,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R (R Z4392 u39 39) u103 103),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u29 Z1506 29),Z5211,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2313 109),(R (R Z5834 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3325,(R (R (R (R Z7485 u16 16) u64 64) u80 80) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z176,Z3637,Z7733,Z176⟩,⟨Z1101,Z4689,Z1101,Z1101⟩,⟨Z1821,Z5439,Z1821,Z1821⟩,⟨(R u49 Z2587 49),Z6840,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z429 u13 13),Z3847,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u8 Z1209 8),(R Z4995 u91 91),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u102 Z1975 102),(R (R Z5559 u39 39) u103 103),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2831,(R (R Z7117 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R Z561 u91 91),Z4172,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1363,Z5114,Z1363,Z1363⟩,⟨Z2220,(R Z5689 u91 91),Z2220,Z2220⟩,⟨Z3019,(R (R Z7403 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨(R u20 Z894 20),Z4456,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1557 29),Z5231,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3427,Z7537,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3508,Z7605,(R u65 Z29 65)⟩,⟨Z962,(R (R Z4521 u39 39) u103 103),Z962,Z962⟩,⟨Z1637,(R (R Z5260 u39 39) u103 103),Z1637,Z1637⟩,⟨(R u49 Z2500 49),Z6773,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u8 Z258 8),Z3729,Z7801,(R u8 Z258 8)⟩,⟨Z1142,Z4922,Z1142,Z1142⟩,⟨Z1844,Z5469,Z1844,Z1844⟩,⟨(R u124 Z2662 124),(R (R Z6880 u64 64) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z488,Z3884,Z488,Z488⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5031 u39 39) u103 103),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u109 Z2122 109),(R Z5594 u91 91),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2872,Z7229,Z2872,Z2872⟩⟩,⟨⟨Z594,Z4231,Z594,Z594⟩,⟨(R u20 Z1421 20),Z5142,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2253,Z5734,Z2253,Z2253⟩,⟨(R u124 Z3098 124),(R (R Z7436 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,Z7653,(R u65 Z69 65)⟩,⟨(R u20 Z999 20),Z4588,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1712,(R (R Z5291 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2521 113),Z6793,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3767,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1172,Z4956,Z1172,Z1172⟩,⟨Z1865,Z5505,Z1865,Z1865⟩,⟨(R u62 Z2743 62),Z6974,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z507,Z4095,Z507,Z507⟩,⟨Z1317,Z5062,Z1317,Z1317⟩,⟨Z2171,(R (R Z5628 u39 39) u103 103),Z2171,Z2171⟩,⟨(R u49 Z2913 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z4341,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u93 Z1485 93),Z5173,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2277,Z5779,Z2277,Z2277⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z7459 u16 16) u80 80),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,Z7699,(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),Z4651,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1788 u39 39),Z5424,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2554 113),Z6821,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3818,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1196,Z4978,Z1196,Z1196⟩,⟨(R u102 Z1961 102),(R (R Z5534 u39 39) u103 103),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2794,(R (R Z7077 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨Z531,Z4136,Z531,Z531⟩,⟨Z1348,Z5097,Z1348,Z1348⟩,⟨Z2198,(R Z5662 u91 91),Z2198,Z2198⟩,⟨(R u124 Z2976 124),Z7353,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4404,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5216,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2319 109),Z5843,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3335,Z7490,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3652,Z7742,(R (R Z190 u72 72) u84 84)⟩,⟨Z1108,Z4696,Z1108,Z1108⟩,⟨Z1825,(R (R (R Z5446 u39 39) u91 91) u103 103),Z1825,Z1825⟩,⟨(R u113 Z2603 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3855,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 (R u8 Z1213 8) 20),(R Z5001 u91 91),(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨(R u8 Z2048 8),(R (R Z5565 u39 39) u103 103),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2838 u103 103),Z7154,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z565,Z4203,Z565,Z565⟩,⟨Z1370,(R (R Z5119 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2231,(R Z5697 u91 91),Z2231,Z2231⟩,⟨(R u124 Z3026 124),(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z927,(R Z4475 u91 91),Z927,Z927⟩,⟨(R u29 Z1567 29),Z5237,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z6737,Z2435,Z2435⟩,⟨Z3434,(R (R Z7556 u64 64) u128 128),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3455,Z7570,(R u1 Z18 1)⟩,⟨(R Z933 u84 84),(R Z4491 u91 91),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1583 93),Z5243,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6755,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z3691,Z7757,(R u1 Z200 1)⟩,⟨Z1119,Z4907,Z1119,Z1119⟩,⟨Z1830,(R Z5453 u91 91),Z1830,Z1830⟩,⟨(R u113 Z2614 113),Z6854,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z460,Z3873,Z460,Z460⟩,⟨(R u20 (R u8 Z1218 8) 20),Z5007,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨(R u102 Z2068 102),Z5572,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2844,Z7180,Z2844,Z2844⟩⟩,⟨⟨Z574,Z4211,Z574,Z574⟩,⟨Z1382,Z5126,Z1382,Z1382⟩,⟨Z2238,Z5710,Z2238,Z2238⟩,⟨Z3037,(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,(R (R Z7631 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R (R Z986 u84 84) u91 91),Z4539,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5267,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2508 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3739,(R (R Z7816 u64 64) u128 128),(R u102 Z283 102)⟩,⟨Z1147,Z4927,Z1147,Z1147⟩,⟨Z1853,(R (R Z5484 u39 39) u103 103),Z1853,Z1853⟩,⟨(R Z2677 u84 84),(R (R Z6902 u16 16) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z496,Z4056,Z496,Z496⟩,⟨(R u29 Z1261 29),Z5041,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2146,Z5603,Z2146,Z2146⟩,⟨Z2882,Z7241,Z2882,Z2882⟩⟩,⟨⟨Z606,Z4236,Z606,Z606⟩,⟨Z1451,Z5150,Z1451,Z1451⟩,⟨(R Z2266 u60 60),Z5746,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3570,Z7667,(R u1 Z100 1)⟩,⟨(R u20 Z1004 20),(R (R Z4627 u39 39) u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u102 Z1749 102),Z5298,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2526 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3793,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1179,Z4962,Z1179,Z1179⟩,⟨Z1870,Z5516,Z1870,Z1870⟩,⟨(R u102 Z2763 102),Z7057,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,⟨Z1328,Z5068,Z1328,Z1328⟩,⟨Z2182,Z5637,Z2182,Z2182⟩,⟨(R u113 Z2934 113),Z7311,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4352,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5182,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨Z2283,(R (R Z5819 u39 39) u103 103),Z2283,Z2283⟩,⟨(R Z3263 u125 125),(R (R Z7468 u16 16) u80 80),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨Z141,Z3616,(R (R Z7711 u64 64) u128 128),Z141⟩,⟨(R u93 Z1076 93),Z4669,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1813 u103 103),(R Z5431 u91 91),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2574,Z6830,Z2574,Z2574⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3824,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1201,Z4984,Z1201,Z1201⟩,⟨(R u102 Z1967 102),Z5541,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2810 u39 39),Z7086,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z543,(R (R Z4159 u39 39) u103 103),Z543,Z543⟩,⟨Z1354,Z5104,Z1354,Z1354⟩,⟨(R Z2211 u47 47),(R Z5671 u91 91),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R Z2997 u126 126),Z7371,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4432,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1532 93),(R Z5223 u91 91),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),Z5859,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3392,(R (R Z7511 u64 64) u128 128),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,Z7578,(R u65 Z22 65)⟩,⟨(R u20 Z942 20),(R Z4495 u91 91),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1606,(R (R (R Z5250 u39 39) u91 91) u103 103),Z1606,Z1606⟩,⟨(R Z2483 u80 80),(R (R Z6764 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z227 65),Z3715,Z7774,(R u65 Z227 65)⟩,⟨Z1128,Z4911,Z1128,Z1128⟩,⟨Z1834,Z5459,Z1834,Z1834⟩,⟨Z2626,Z6861,Z2626,Z2626⟩⟩,⟨⟨Z471,Z3877,Z471,Z471⟩,⟨Z1229,Z5014,Z1229,Z1229⟩,⟨Z2083,Z5580,Z2083,Z2083⟩,⟨(R Z2862 u64 64),(R (R Z7192 u16 16) u80 80),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z581,Z4216,Z581,Z581⟩,⟨Z1386,(R Z5131 u91 91),Z1386,Z1386⟩,⟨Z2242,(R (R Z5725 u39 39) u103 103),Z2242,Z2242⟩,⟨(R u124 Z3082 124),(R (R Z7428 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,Z7636,(R u65 Z62 65)⟩,⟨(R u20 Z992 20),Z4563,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5272,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3759,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1161,Z4932,Z1161,Z1161⟩,⟨Z1857,Z5490,Z1857,Z1857⟩,⟨(R u49 Z2693 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z500,Z4079,Z500,Z500⟩,⟨(R Z1304 u91 91),Z5047,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2156,Z5610,Z2156,Z2156⟩,⟨Z2889,Z7260,Z2889,Z2889⟩⟩,⟨⟨(R Z614 u80 80),Z4252,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1460 u84 84) u91 91),Z5156,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨Z2270,(R (R Z5763 u39 39) u103 103),Z2270,Z2270⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7447 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z113,Z3577,(R (R Z7684 u64 64) u128 128),Z113⟩,⟨(R u20 Z1008 20),(R (R Z4632 u39 39) u103 103),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1753,Z5306,Z1753,Z1753⟩,⟨(R u49 Z2531 49),Z6810,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3800,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1184,Z4968,Z1184,Z1184⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R (R Z5524 u39 39) u91 91) u103 103),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2773,(R (R Z7070 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z518,Z4117,Z518,Z518⟩,⟨Z1336,Z5089,Z1336,Z1336⟩,⟨Z2186,Z5649,Z2186,Z2186⟩,⟨(R u62 Z2952 62),Z7321,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z4384,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1503 29),Z5208,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u124 Z2288 124),(R (R Z5827 u39 39) u103 103),(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3320,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3620,(R (R Z7726 u64 64) u128 128),(R u8 Z159 8)⟩,⟨Z1091,Z4676,Z1091,Z1091⟩,⟨Z1818,Z5436,Z1818,Z1818⟩,⟨(R u49 Z2578 49),Z6836,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3830,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1205,(R Z4991 u91 91),Z1205,Z1205⟩,⟨(R u102 Z1972 102),Z5546,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2820,(R (R Z7106 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨Z556,Z4165,Z556,Z556⟩,⟨Z1358,Z5109,Z1358,Z1358⟩,⟨Z2217,(R (R (R Z5683 u39 39) u91 91) u103 103),Z2217,Z2217⟩,⟨Z3016,(R (R Z7399 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4447,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),Z5228,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),Z6719,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3399,(R (R Z7530 u64 64) u128 128),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,(R (R Z7596 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z953,(R Z4512 u91 91),Z953,Z953⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5254 u91 91),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6770,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z247,Z3722,Z7785,Z247⟩,⟨Z1138,Z4916,Z1138,Z1138⟩,⟨Z1838,Z5466,Z1838,Z1838⟩,⟨(R Z2649 u60 60),Z6872,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z478,Z3881,Z478,Z478⟩,⟨(R (R Z1248 u72 72) u84 84),Z5020,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u109 Z2115 109),(R (R (R Z5590 u39 39) u91 91) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2867,(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R Z590 u16 16),Z4227,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1416,Z5138,Z1416,Z1416⟩,⟨Z2247,(R (R Z5731 u39 39) u103 103),Z2247,Z2247⟩,⟨(R u124 Z3092 124),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,Z7645,(R u65 Z66 65)⟩,⟨(R u20 Z996 20),Z4572,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5286 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3763,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1169,Z4953,Z1169,Z1169⟩,⟨Z1861,Z5498,Z1861,Z1861⟩,⟨(R Z2731 u125 125),Z6948,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z504,(R (R Z4089 u39 39) u103 103),Z504,Z504⟩,⟨Z1311,Z5059,Z1311,Z1311⟩,⟨Z2164,(R (R Z5625 u39 39) u103 103),Z2164,Z2164⟩,⟨Z2893,(R (R Z7296 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z671,Z4328,Z671,Z671⟩,⟨(R u29 Z1477 29),(R (R Z5168 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2274 124),Z5773,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7454 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,Z7694,(R u65 Z118 65)⟩,⟨(R u20 Z1014 20),(R (R Z4647 u39 39) u103 103),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1762,Z5420,Z1762,Z1762⟩,⟨(R u113 Z2551 113),Z6818,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3814,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1193,Z4973,Z1193,Z1193⟩,⟨(R u102 Z1954 102),(R Z5528 u91 91),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2787,(R (R Z7074 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z524,Z4123,Z524,Z524⟩,⟨Z1344,(R (R Z5094 u39 39) u103 103),Z1344,Z1344⟩,⟨Z2192,(R Z5657 u91 91),Z2192,Z2192⟩,⟨(R u62 Z2965 62),Z7345,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z768,Z4393,Z768,Z768⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5212,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2314 109),Z5838,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3327,(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z182,Z3639,Z7734,Z182⟩,⟨Z1102,Z4691,Z1102,Z1102⟩,⟨Z1822,Z5442,Z1822,Z1822⟩,⟨(R u49 Z2588 49),Z6841,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3852,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1210,(R Z4996 u91 91),Z1210,Z1210⟩,⟨(R u102 Z1976 102),(R (R Z5560 u39 39) u103 103),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R Z2834 u103 103),Z7122,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z562 u91 91),Z4173,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1364,(R Z5115 u91 91),Z1364,Z1364⟩,⟨Z2223,(R Z5692 u91 91),Z2223,Z2223⟩,⟨(R Z3020 u60 60),(R (R Z7404 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u20 Z897 20),Z4467,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u29 Z1564 29),Z5234,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3430,(R (R Z7538 u64 64) u128 128),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3509,(R (R Z7611 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z981,(R (R Z4523 u39 39) u103 103),Z981,Z981⟩,⟨Z1643,Z5261,Z1643,Z1643⟩,⟨(R u49 Z2502 49),Z6776,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u8 Z259 8),Z3730,(R (R Z7802 u64 64) u128 128),(R u8 Z259 8)⟩,⟨Z1143,Z4923,Z1143,Z1143⟩,⟨Z1847,Z5472,Z1847,Z1847⟩,⟨(R u124 Z2665 124),(R (R Z6882 u64 64) u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z489,Z3885,Z489,Z489⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5032 u39 39) u103 103),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2133,(R Z5597 u91 91),Z2133,Z2133⟩,⟨Z2873,(R (R Z7237 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z599,Z4232,Z599,Z599⟩,⟨(R u20 Z1424 20),Z5143,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2255,Z5737,Z2255,Z2255⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7437 u16 16) u80 80),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3559,Z7654,(R u65 Z70 65)⟩,⟨(R u20 Z1000 20),(R (R Z4621 u39 39) u103 103),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1733 u38 38),Z5292,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2522,Z6794,Z2522,Z2522⟩⟩,⟨⟨Z317,Z3769,Z317,Z317⟩,⟨Z1173,(R (R Z4958 u39 39) u103 103),Z1173,Z1173⟩,⟨Z1866,(R Z5509 u91 91),Z1866,Z1866⟩,⟨(R u62 Z2745 62),Z6984,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z508,Z4099,Z508,Z508⟩,⟨Z1321,Z5063,Z1321,Z1321⟩,⟨Z2175,(R (R Z5631 u39 39) u103 103),Z2175,Z2175⟩,⟨(R u113 Z2921 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z696 u13 13) u46 46),Z4343,(R (R Z696 u13 13) u46 46),(R (R Z696 u13 13) u46 46)⟩,⟨(R u93 Z1486 93),Z5174,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2278 124),Z5782,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,Z7702,(R u65 Z128 65)⟩,⟨(R u29 Z1056 29),Z4652,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1799,Z5425,Z1799,Z1799⟩,⟨(R u113 Z2555 113),Z6822,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3820,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1197,(R Z4979 u91 91),Z1197,Z1197⟩,⟨(R u102 Z1962 102),Z5535,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2796,(R (R Z7078 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z533,Z4140,Z533,Z533⟩,⟨Z1349,Z5098,Z1349,Z1349⟩,⟨Z2199,(R (R (R Z5664 u39 39) u91 91) u103 103),Z2199,Z2199⟩,⟨(R u124 Z2986 124),Z7354,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4420,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1527 93),Z5217,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),Z5846,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3337,Z7495,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3656,Z7746,(R Z191 u84 84)⟩,⟨Z1111,Z4705,Z1111,Z1111⟩,⟨Z1826,(R Z5447 u91 91),Z1826,Z1826⟩,⟨(R u113 Z2604 113),Z6848,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3857,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1214 20),Z5002,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u8 Z2049 8),Z5566,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2839 u103 103),(R (R Z7157 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z567,Z4204,Z567,Z567⟩,⟨Z1374,Z5120,Z1374,Z1374⟩,⟨Z2232,(R Z5698 u91 91),Z2232,Z2232⟩,⟨(R u124 Z3028 124),(R (R Z7411 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z928,(R Z4476 u91 91),Z928,Z928⟩,⟨(R u29 Z1568 29),(R (R Z5239 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),Z6740,(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3437,(R (R Z7560 u64 64) u128 128),Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39065 ok39065)
