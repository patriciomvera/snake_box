import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s14552 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 91268994875406) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 101716973740197) (lf 7047258181) (lf 94568469331996)) (node (node (lf 1171471) (lf 135253218738246) (lf 1171471) (lf 1171471)) (lf 8389140541) (lf 7449960495) (lf 8264952087519248678956)) (node (lf 118208171532423) (lf 1925323) (lf 141304224686305) (lf 1835104)) (node (lf 860197) (lf 778323) (lf 3490145) (lf 828752501791981604))) (node (node (node (lf 13221601413) (lf 101165002326036) (lf 13221601413) (lf 13221601413)) (lf 93696104730989123407855638) (lf 7986864231) (lf 138548935098396)) (node (node (lf 783713206245908614) (lf 17181868148) (lf 783713206245908614) (lf 783713206245908614)) (lf 16980091037) (lf 141303419363565) (lf 131952938975276)) (node (lf 253979) (lf 7583965201) (lf 3244303) (lf 137998776729622)) (node (lf 130303739125901) (lf 9224371956932425629850) (lf 3342703) (lf 1130538759688732742))) (node (node (node (lf 13355835527) (lf 91270471270436) (lf 13355835527) (lf 13355835527)) (lf 4362543159) (lf 131957033582820) (lf 95668115193886)) (node (node (lf 14161191059) (lf 1071986461069115472) (lf 14161191059) (lf 14161191059)) (lf 12819226783) (lf 139104664576181) (lf 138550545711156)) (node (lf 122606218043535) (lf 134704470204565) (lf 3162407) (lf 138004548092012)) (node (lf 131403384971407) (lf 1810589) (lf 3506559) (lf 15973023854))) (node (node (node (lf 24740957921293) (lf 107764488110136) (lf 24740957921293) (lf 24740957921293)) (lf 2056381) (lf 13429734148749317144620) (lf 116558836432926)) (node (lf 117110136348821) (lf 15436792007) (lf 135805189939383) (lf 131953610063926)) (node (lf 1026919682631049348) (lf 9076798001593970114710) (lf 3162439) (lf 1044920335768289302)) (node (lf 368657) (lf 1585320401457315920) (lf 131951059927056) (lf 1098987169857306694)))) (node (node (node (node (lf 1138823) (lf 6125057700878335901710) (lf 1138823) (lf 1138823)) (lf 103916265447573) (lf 6778560549) (lf 98966515908636)) (node (node (lf 9961448974183116652550) (lf 15838576720) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 4094009373) (lf 132507192058031) (lf 7822284272944942678060)) (node (lf 963857191810515078) (lf 15906463885) (lf 141304157569248) (lf 117661971955796)) (node (lf 11611234443) (lf 1810635) (lf 3228003) (lf 137999850012710))) (node (node (node (lf 7231862348606289805445) (lf 17181081620) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101717107859607) (lf 16040927463) (lf 8855401011470265925660)) (node (node (lf 5435957263) (lf 1044936275599687736) (lf 5435957263) (lf 5435957263)) (lf 4362592287) (lf 140753663541484) (lf 7822284274044454305838)) (node (lf 1269899) (lf 12470512451469814947858) (lf 3424537) (lf 137999716253732)) (node (lf 1062952877763674276) (lf 6510321693) (lf 3449251) (lf 9530572814))) (node (node (node (lf 79174032212100) (lf 11006509092) (lf 79174032212100) (lf 79174032212100)) (lf 466997) (lf 16108036324) (lf 8264952079822667284510)) (node (lf 1220629) (lf 106115624304824) (lf 139104664330421) (lf 131953475846196)) (node (lf 999903581552459918) (lf 9002984002601856041108) (lf 3391797) (lf 138005219180662)) (node (lf 1071952929991475342) (lf 6510338079) (lf 86871082516496) (lf 972867688593031204))) (node (node (node (lf 9731940491) (lf 127555697705016) (lf 9731940491) (lf 9731940491)) (lf 2056383) (lf 15906726061) (lf 8855392005370522796062)) (node (lf 954862087049461892) (lf 5436399685) (lf 2072827) (lf 1572928)) (node (lf 127005875364007) (lf 6510288983) (lf 3178833) (lf 16845668388)) (node (lf 7583670289) (lf 1153045214564942040) (lf 117657408552976) (lf 127552476479568)))) (node (node (node (node (lf 1409392645) (lf 9076536752677232869390) (lf 1409392645) (lf 1409392645)) (lf 6936804533563976614036) (lf 15638241445) (lf 100066027552796)) (node (node (lf 87420906365063) (lf 127557845188696) (lf 87420906365063) (lf 87420906365063)) (lf 12953559213) (lf 131407344877742) (lf 117659287601196)) (node (lf 3825393685) (lf 129757137682628) (lf 3162371) (lf 131955757547606)) (node (lf 1053937981860438154) (lf 1827019) (lf 3195245) (lf 1130534359494672422))) (node (node (node (lf 4764852231) (lf 10066984982) (lf 4764852231) (lf 4764852231)) (lf 9076653869361651925142) (lf 16577847527) (lf 9298239962830412316700)) (node (node (lf 79724123619464) (lf 1062957271447371844) (lf 79724123619464) (lf 79724123619464)) (lf 4228243487) (lf 16577880275) (lf 1425454)) (node (lf 846763051944411276) (lf 16309215443) (lf 3440925) (lf 107762542510148)) (node (lf 1062952877763625100) (lf 15101305045) (lf 3391869) (lf 11141185574))) (node (node (node (lf 9664798852) (lf 130852890460196) (lf 9664798852) (lf 9664798852)) (lf 12416630964) (lf 15906726059) (lf 8855256897381701435422)) (node (lf 5704491029) (lf 140750441906360) (lf 1135041812513849524) (lf 9298023804341949300790)) (node (lf 10773348927599370608644) (lf 65426780905495) (lf 3522875) (lf 137998239399950)) (node (lf 385069) (lf 15101321431) (lf 94567664025616) (lf 891813890416492600))) (node (node (node (lf 9731940485) (lf 13153992772) (lf 9731940485) (lf 9731940485)) (lf 1400987) (lf 139104396091565) (lf 123155906297886)) (node (lf 3691241495) (lf 7047094343) (lf 1711436585662906428) (lf 9298113881832055013440)) (node (lf 126456052375686) (lf 794713) (lf 3424599) (lf 16846094424)) (node (lf 11289920813158069854226) (lf 1594336947366314084) (lf 7084261378811794538524) (lf 17180983376)))) (node (node (node (node (lf 11074084997) (lf 7305586274501646270484) (lf 11074084997) (lf 11074084997)) (lf 9002857884217955877012) (lf 16443547813) (lf 9298023790048298139676)) (node (node (lf 96217938911367) (lf 135255500439656) (lf 96217938911367) (lf 96217938911367)) (lf 12685058205) (lf 7584211025) (lf 116559775957036)) (node (lf 1261056277933637652) (lf 1062970471896088716) (lf 3449251) (lf 138554572243056)) (node (lf 7315234853) (lf 2056403) (lf 3162479) (lf 1130531062973005892))) (node (node (node (lf 11208302727) (lf 7231862349700968775702) (lf 11208302727) (lf 11208302727)) (lf 1515577) (lf 16577781927) (lf 8855211861385427648542)) (node (node (lf 1543675923) (lf 9076843028238220197958) (lf 1543675923) (lf 1543675923)) (lf 12953575599) (lf 68727329415221) (lf 105565196386356)) (node (lf 8117414155484147122316) (lf 119311307530437) (lf 3408159) (lf 16845439056)) (node (lf 7449468943) (lf 1810645) (lf 3359103) (lf 1114192))) (node (node (node (lf 13624254603) (lf 127554489745446) (lf 13624254603) (lf 13624254603)) (lf 1564861) (lf 68726792478765) (lf 7822284265248361283614)) (node (lf 117108525670547) (lf 14295801989) (lf 7986798679) (lf 138550679928886)) (node (lf 98967590576260) (lf 119311441649815) (lf 3506497) (lf 747682760361295894)) (node (lf 385041) (lf 1843297) (lf 95667175669776) (lf 1107993269600436292))) (node (node (node (lf 10537246853) (lf 17181474884) (lf 10537246853) (lf 10537246853)) (lf 1548349) (lf 16980484269) (lf 7084333445201925619756)) (node (lf 100615985488019) (lf 7047159877) (lf 9445872513899808129212) (lf 131955623329876)) (node (lf 466983) (lf 15034163414) (lf 3375457) (lf 2097307)) (node (lf 12282388627) (lf 1925351) (lf 8855148809891132719132) (lf 140753058725992))))) (node (node (node (node (node (lf 1106053) (lf 9530114062) (lf 1106053) (lf 1106053)) (lf 101716973740181) (lf 7852630117) (lf 95667980976156)) (node (node (lf 17043571204107) (lf 17181491270) (lf 17043571204107) (lf 17043571204107)) (lf 4094074925) (lf 7449927727) (lf 98967589650476)) (node (lf 118209782210711) (lf 1663115) (lf 141304224686273) (lf 1966192)) (node (lf 860217) (lf 12765570287955020955674) (lf 3514795) (lf 1044925283906158628))) (node (node (node (lf 11074183301) (lf 9932767252) (lf 11074183301) (lf 11074183301)) (lf 101717107957927) (lf 7449927751) (lf 116558702215196)) (node (node (lf 783713206178758790) (lf 8707691955289546227748) (lf 783713206178758790) (lf 783713206178758790)) (lf 1564735) (lf 141303419363561) (lf 9298239971626505338924)) (node (lf 1286299) (lf 62128917192721) (lf 3326223) (lf 1269896)) (node (lf 130304812884133) (lf 1810525) (lf 3482023) (lf 138004279394384))) (node (node (node (lf 11208417415) (lf 101166076067876) (lf 11208417415) (lf 11208417415)) (lf 466999) (lf 131957033582820) (lf 7084360459103108497438)) (node (node (lf 12013723795) (lf 8781713156148537688168) (lf 12013723795) (lf 12013723795)) (lf 1581121) (lf 134706483601589) (lf 116560312827956)) (node (lf 855771350710796430) (lf 9003002018649834406084) (lf 3227943) (lf 138004682309742)) (node (lf 131403384938639) (lf 16980353181) (lf 3539327) (lf 16509894774))) (node (node (node (lf 9887652990688889487364) (lf 108863999754296) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 1564851) (lf 139104396091627) (lf 131951999451166)) (node (lf 117110136283269) (lf 14362927238) (lf 135805928259798) (lf 138550679928886)) (node (lf 3691372583) (lf 1777753) (lf 3227975) (lf 1130534358420930582)) (node (lf 925741) (lf 1585320401323098192) (lf 1179664) (lf 1107994369112064070)))) (node (node (node (node (lf 1204359) (lf 7231862345302922264590) (lf 1204359) (lf 1204359)) (lf 134702591025317) (lf 15906709733) (lf 98966515908636)) (node (node (lf 9961448981879765196806) (lf 15972810832) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 8389107757) (lf 131957436268774) (lf 105564659515436)) (node (lf 963870386419851410) (lf 15906611397) (lf 141304157438144) (lf 123159530176596)) (node (lf 15772000427) (lf 2056413) (lf 3260771) (lf 1044926383417786406))) (node (node (node (lf 1105927) (lf 101165136543766) (lf 1105927) (lf 1105927)) (lf 135802102669479) (lf 16577798375) (lf 117658213859356)) (node (node (lf 5435957261) (lf 1153040264211398712) (lf 5435957261) (lf 5435957261)) (lf 532543) (lf 1990771) (lf 7896071250339426730030)) (node (lf 1286173) (lf 14430150867) (lf 3490073) (lf 91269868093478)) (node (lf 1062944631225090188) (lf 8389369941) (lf 3187075) (lf 10067443734))) (node (node (node (lf 79174032212100) (lf 118758262374436) (lf 79174032212100) (lf 79174032212100)) (lf 532537) (lf 7449976939) (lf 8855247890182446678046)) (node (lf 1946329107) (lf 1153027620231151800) (lf 134705544077493) (lf 138550545711156)) (node (lf 8191210140077751713934) (lf 9003002017000365523092) (lf 3424567) (lf 1130485979371716622)) (node (lf 1071961176664260750) (lf 778327) (lf 6420241635954756255760) (lf 972868788104658982))) (node (node (node (lf 10537246859) (lf 129754720993336) (lf 10537246859) (lf 10537246859)) (lf 1466539) (lf 139104396091621) (lf 116558836432926)) (node (lf 954862087519248516) (lf 5973270597) (lf 2056435) (lf 138551351017536)) (node (lf 127005338427527) (lf 729175) (lf 3277139) (lf 11141341222)) (node (lf 532497) (lf 140752589668572) (lf 131951059927056) (lf 130851011412048)))) (node (node (node (node (lf 4630814725) (lf 7969741115451901263886) (lf 4630814725) (lf 4630814725)) (lf 9002857885867424759972) (lf 16443613413) (lf 100066027552796)) (node (node (lf 96216999387271) (lf 129756868477016) (lf 96216999387271) (lf 96216999387271)) (lf 12953559197) (lf 1974385) (lf 131952938975276)) (node (lf 5972877333) (lf 120959836651660) (lf 3227907) (lf 138552827412566)) (node (lf 3020251173) (lf 2056415) (lf 3244397) (lf 1098979474550980664))) (node (node (node (lf 2617434119) (lf 118757322850326) (lf 2617434119) (lf 2617434119)) (lf 9076626847213796245654) (lf 16040911047) (lf 138548935098396)) (node (node (lf 9731948684) (lf 1107993268392165444) (lf 9731948684) (lf 9731948684)) (lf 516143) (lf 9224480056519836713138) (lf 123156980039726)) (node (lf 990878240020267148) (lf 14430134419) (lf 3490077) (lf 138001863737412)) (node (lf 1433647) (lf 1843421) (lf 3416479) (lf 12349145144))) (node (node (node (lf 1006739467) (lf 135250937036836) (lf 1006739467) (lf 1006739467)) (lf 12886417590) (lf 16040943787) (lf 100066161770526)) (node (lf 5704687637) (lf 1613893) (lf 1135041811574325428) (lf 116560447045686)) (node (lf 99517413499013) (lf 103367511432038939215151126) (lf 3350935) (lf 1130534357884059662)) (node (lf 4362461229) (lf 15101321375) (lf 9297933711458680799248) (lf 140749837500472))) (node (node (node (lf 95118293082253) (lf 118760409858116) (lf 95118293082253) (lf 95118293082253)) (lf 2056363) (lf 16175177901) (lf 131951999451166)) (node (lf 5838725143) (lf 7047159879) (lf 1711436585126035516) (lf 123158187999296)) (node (lf 1035927981531652230) (lf 123709622509781) (lf 3490135) (lf 15570526312)) (node (lf 12282405043) (lf 1892581) (lf 86871887822876) (lf 1044953869933412440)))) (node (node (node (node (lf 13221568645) (lf 675621313334919188) (lf 13221568645) (lf 13221568645)) (lf 9002857885867424645268) (lf 15369543845) (lf 116558702215196)) (node (node (lf 711647915559436422) (lf 17181769832) (lf 711647915559436422) (lf 711647915559436422)) (lf 16980091061) (lf 7584194665) (lf 9298113870836938735660)) (node (lf 153937533927446) (lf 129757137633420) (lf 3514795) (lf 85221547507724)) (node (lf 7315234829) (lf 1728667) (lf 3211631) (lf 138001997496390))) (node (node (node (lf 13355786375) (lf 7305649325995941199894) (lf 13355786375) (lf 13355786375)) (lf 35737953558581) (lf 15503777959) (lf 94568603549726)) (node (node (lf 3422724115) (lf 1062977062656868432) (lf 3422724115) (lf 3422724115)) (lf 12953575583) (lf 68727329300533) (lf 116560312827956)) (node (lf 10551960965571011592206) (lf 134704738771141) (lf 3440927) (lf 138003205914712)) (node (lf 61026049810447) (lf 16980353237) (lf 3383707) (lf 14496628824))) (node (node (node (lf 7453250302387237781643) (lf 130853024677926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1548467) (lf 68727060930605) (lf 8855301933377975222302)) (node (lf 117110136283283) (lf 125358554259588) (lf 7986667575) (lf 116560447045686)) (node (lf 125356406571173) (lf 9076798002144061571222) (lf 3522881) (lf 1130494776001740822)) (node (lf 4362461201) (lf 12986944728738600517712) (lf 100065222246416) (lf 108860778610758))) (node (node (node (lf 11610988677) (lf 13288210502) (lf 11610988677) (lf 11610988677)) (lf 4362575925) (lf 9298240007368016167084) (lf 7895990184446622285868)) (node (lf 118208171532435) (lf 7047159889) (lf 9335178535360133824700) (lf 1736788)) (node (lf 860199) (lf 15034163412) (lf 3408225) (lf 2097403)) (node (lf 1482805) (lf 1990887) (lf 86871887822876) (lf 101164465455116))))) (node (node (node (node (node (lf 1138821) (lf 130851414065166) (lf 1138821) (lf 1138821)) (lf 134702322573477) (lf 7315693637) (lf 6715425576528734748700)) (node (node (lf 25840603766799) (lf 14496235600) (lf 25840603766799) (lf 25840603766799)) (lf 4094074909) (lf 13503521126143666995246) (lf 7084369473998944649260)) (node (lf 118209782145159) (lf 15906463941) (lf 141304224555201) (lf 138554572243056)) (node (lf 3154485291) (lf 1827037) (lf 3539297) (lf 1130534359360454692))) (node (node (node (lf 13221666949) (lf 118757188632596) (lf 13221666949) (lf 13221666949)) (lf 101717107957911) (lf 7449927719) (lf 9298113862040845713436)) (node (node (lf 1187857) (lf 8707908128071660404772) (lf 1187857) (lf 1187857)) (lf 4362592311) (lf 141303419347177) (lf 138550008840236)) (node (lf 1302683) (lf 1513271053890756624) (lf 3375385) (lf 2056328)) (node (lf 130303739076749) (lf 6510321749) (lf 3211639) (lf 1130534363923857512))) (node (node (node (lf 13355901063) (lf 107763145932836) (lf 13355901063) (lf 13355901063)) (lf 4362543157) (lf 15638249700) (lf 98966650126366)) (node (lf 14161207443) (lf 1441187619047702584) (lf 139104664461525) (lf 117659824472116)) (node (lf 999886538786652302) (lf 8117540287063797563540) (lf 3326247) (lf 138005084962932)) (node (lf 855780147877691534) (lf 6510338135) (lf 85771570872336) (lf 2097288))) (node (node (node (lf 86321394720907) (lf 12348686392) (lf 86321394720907) (lf 86321394720907)) (lf 1564843) (lf 132507057873069) (lf 1294366)) (node (lf 810733704834072708) (lf 15436669062) (lf 135805928128694) (lf 116561118134336)) (node (lf 10847144912193109417990) (lf 53332287348821) (lf 3457353) (lf 1098963531296833558)) (node (lf 4362444817) (lf 141302345490649) (lf 138548129792016) (lf 140750777024582)))) (node (node (node (node (lf 1204363) (lf 7305649321597894688782) (lf 1204363) (lf 1204363)) (lf 134702591025301) (lf 16443580645) (lf 9297969746852769595420)) (node (node (lf 87420906365067) (lf 16509747280) (lf 87420906365067) (lf 87420906365067)) (lf 8389107741) (lf 131957436268718) (lf 9298023798844391161900)) (node (lf 963870385950048390) (lf 14832672909) (lf 1157563658807279808) (lf 131955623329876)) (node (lf 11745452171) (lf 1810587) (lf 3342691) (lf 1130531060959739942))) (node (node (node (lf 1543626759) (lf 107762206408726) (lf 1543626759) (lf 1543626759)) (lf 7010591510958326464662) (lf 15638257863) (lf 123155772080156)) (node (node (lf 79724190736521) (lf 8707908139066776682552) (lf 79724190736521) (lf 79724190736521)) (lf 4228309023) (lf 7986913395) (lf 117659421818926)) (node (lf 10478164998020038606868) (lf 16309199059) (lf 3375389) (lf 137999850471462)) (node (lf 1062952877763674252) (lf 6241820701) (lf 3219847) (lf 738672811387944982))) (node (node (node (lf 9195012228) (lf 127554355527716) (lf 9195012228) (lf 9195012228)) (lf 106115288719541) (lf 16040960235) (lf 98966650126366)) (node (lf 1946329093) (lf 140750441922748) (lf 1135041812513980628) (lf 7822284278442500816950)) (node (lf 1351717) (lf 9003002018649834291348) (lf 3359035) (lf 1130494775464869902)) (node (lf 1071961176664227982) (lf 6376054815) (lf 7084324422609508073488) (lf 140748629540902))) (node (node (node (lf 86321394720901) (lf 17181376568) (lf 86321394720901) (lf 86321394720901)) (lf 1466523) (lf 132507057823917) (lf 9298113863140357341214)) (node (lf 1237015) (lf 7047012421) (lf 2056427) (lf 7896161332227578953792)) (node (lf 100067236438150) (lf 6510288981) (lf 3424597) (lf 12349300792)) (node (lf 1466419) (lf 140752589668568) (lf 138548129792016) (lf 134149546344528)))) (node (node (node (node (lf 9463472261) (lf 8781623034677966864398) (lf 9463472261) (lf 9463472261)) (lf 9002857885867424759956) (lf 15906676901) (lf 7822284264148849655836)) (node (node (lf 96217938927759) (lf 130856380121176) (lf 96217938927759) (lf 96217938927759)) (lf 16980123837) (lf 7584211053) (lf 1409068)) (node (lf 5973155863) (lf 129755929673868) (lf 3350935) (lf 131956428636256)) (node (lf 59926403964941) (lf 1826971) (lf 3309933) (lf 1130512371275055172))) (node (node (node (lf 9597689991) (lf 17181098006) (lf 9597689991) (lf 9597689991)) (lf 9076653869361651826838) (lf 16040911015) (lf 6420241643651337650206)) (node (node (lf 9731948680) (lf 9076843027138708570180) (lf 9731948680) (lf 9731948680)) (lf 516127) (lf 2007157) (lf 9297978767246163886132)) (node (lf 990895282651873428) (lf 1744981) (lf 3522845) (lf 108862054137926)) (node (lf 3154436111) (lf 16980386013) (lf 3441021) (lf 13154451524))) (node (node (node (lf 9597722763) (lf 17181212708) (lf 9597722763) (lf 9597722763)) (lf 12886417588) (lf 9224444023324234301610) (lf 9297978755151535980574)) (node (lf 46732801187861) (lf 1459221260487139332) (lf 2023543) (lf 131953610063926)) (node (lf 125906229502117) (lf 122610110881943) (lf 3375425) (lf 828747553519894548)) (node (lf 7583686701) (lf 14967038111) (lf 7084333429808762830864) (lf 107761266982980))) (node (node (node (lf 10537279629) (lf 127556503011396) (lf 10537279629) (lf 10537279629)) (lf 2056347) (lf 16980484325) (lf 9298239963929923944478)) (node (lf 5838921751) (lf 5973352517) (lf 9445872513900345131196) (lf 131954281152576)) (node (lf 319525) (lf 123159866687700) (lf 3391835) (lf 16846225512)) (node (lf 12148170899) (lf 1925349) (lf 7822131141761518780444) (lf 1062968268442927192)))) (node (node (node (node (lf 10000375941) (lf 8559964871516177481748) (lf 10000375941) (lf 10000375941)) (lf 1499191) (lf 1892455) (lf 131951865233436)) (node (node (lf 783705509597364358) (lf 135255903092846) (lf 783705509597364358) (lf 783705509597364358)) (lf 12684992669) (lf 7584194641) (lf 117659287601196)) (node (lf 153937533927444) (lf 7584096337) (lf 3547567) (lf 137998239858702)) (node (lf 59926403915789) (lf 2056395) (lf 3244399) (lf 1130531063107223622))) (node (node (node (lf 10134610055) (lf 8781388851895389683734) (lf 10134610055) (lf 10134610055)) (lf 3825655861) (lf 9076870068535266164902) (lf 7084333437505344225310)) (node (node (lf 10134659219) (lf 1071984262045827152) (lf 10134659219) (lf 10134659219)) (lf 12819292335) (lf 68727329169461) (lf 131953475846196)) (node (lf 10551960982613777399830) (lf 119311307415701) (lf 3490079) (lf 127553751810152)) (node (lf 61026049777679) (lf 14832803997) (lf 3408255) (lf 15570370664))) (node (node (node (lf 1155085) (lf 135251071254566) (lf 1155085) (lf 1155085)) (lf 1548459) (lf 68726792429613) (lf 105563719991326)) (node (lf 99516339626117) (lf 1468229559387742214) (lf 13798700558169410289718) (lf 8855401025763917086774)) (node (lf 125355869642884) (lf 9076770979996205891734) (lf 3547567) (lf 1130512368188047382)) (node (lf 7583834159) (lf 1585320401457348696) (lf 100065222246416) (lf 972886380290703430))) (node (node (node (lf 11611119757) (lf 118760544075846) (lf 11611119757) (lf 11611119757)) (lf 4362575917) (lf 1957999) (lf 95669054717996)) (node (lf 118209782145171) (lf 1477237858288402500) (lf 210014640521278) (lf 138552693194836)) (node (lf 7046897703) (lf 778333) (lf 3440993) (lf 747687708499165220)) (node (lf 64324987297813) (lf 1990891) (lf 9297870667660967264284) (lf 118756651761676))))) (node (node (node (node (node (lf 1204357) (lf 135249460641806) (lf 1204357) (lf 1204357)) (lf 103916265447589) (lf 7315693605) (lf 7084360458003596869660)) (node (node (lf 25840603750411) (lf 15570108496) (lf 25840603750411) (lf 25840603750411)) (lf 8389107765) (lf 132507192090799) (lf 100067101294636)) (node (lf 819742003734659206) (lf 13624713357) (lf 141303419248833) (lf 2064508)) (node (lf 11745468587) (lf 1810643) (lf 3195235) (lf 1130512369261789222))) (node (node (node (lf 13221798021) (lf 134150351650836) (lf 13221798021) (lf 13221798021)) (lf 105015777091751) (lf 6912794663) (lf 8265105201110486532124)) (node (node (lf 44531361898509) (lf 8781623047872106397734) (lf 44531361898509) (lf 44531361898509)) (lf 4362592303) (lf 132507124990184) (lf 100067235512366)) (node (lf 1269907) (lf 5839167571) (lf 3408153) (lf 90170356465700)) (node (lf 846771849111306380) (lf 8389402717) (lf 3252619) (lf 9396355084))) (node (node (node (lf 13356032135) (lf 108862657576996) (lf 13356032135) (lf 13356032135)) (lf 4362543157) (lf 16108036326) (lf 7822230222052832739358)) (node (lf 7748434236364146507923) (lf 141300197728441) (lf 139104664461493) (lf 123157382692916)) (node (lf 999903581552459926) (lf 9003002018649834406036) (lf 3277107) (lf 135250333204598)) (node (lf 1071961176664260774) (lf 794719) (lf 85771570872336) (lf 828752500516913188))) (node (node (node (lf 95117487743115) (lf 118759604551736) (lf 95117487743115) (lf 95117487743115)) (lf 1564827) (lf 16980484331) (lf 138549069316126)) (node (lf 954862087519248530) (lf 126458200121478) (lf 135805122822326) (lf 131954281152576)) (node (lf 100617059360903) (lf 5973401685) (lf 3244363) (lf 11007123492)) (node (lf 7583834157) (lf 123709958095064) (lf 116557896908816) (lf 118756383326288)))) (node (node (node (node (lf 80273610948740) (lf 8560027918612425900046) (lf 80273610948740) (lf 80273610948740)) (lf 134702322458773) (lf 15638241477) (lf 7084369465202851627036)) (node (node (lf 96216999387275) (lf 2097232) (lf 96216999387275) (lf 96216999387275)) (lf 12953559221) (lf 131957436235950) (lf 116559775957036)) (node (lf 963870386419851398) (lf 15906414733) (lf 141303352131776) (lf 123159664394326)) (node (lf 15772016811) (lf 1827027) (lf 3178861) (lf 1130533259983028262))) (node (node (node (lf 2617368583) (lf 108861718052886) (lf 2617368583) (lf 2617368583)) (lf 9076653869361651925158) (lf 15638257831) (lf 131951865233436)) (node (node (lf 79724123619464) (lf 9076689904751377694788) (lf 79724123619464) (lf 79724123619464)) (lf 516151) (lf 16577896691) (lf 131953073193006)) (node (lf 10478164998020038606860) (lf 14295916691) (lf 3391773) (lf 101165472743480)) (node (lf 8707709974640019669132) (lf 8389369885) (lf 3375485) (lf 11006967844))) (node (node (node (lf 9664798854) (lf 129753378816036) (lf 9664798854) (lf 9664798854)) (lf 105565532897460) (lf 15906726091) (lf 9297969747952281223198)) (node (lf 3557007381) (lf 140750441922744) (lf 1135041812513980596) (lf 105565330604086)) (node (lf 3557138469) (lf 1761367) (lf 3391803) (lf 1130512367651176462)) (node (lf 8781505959233624260750) (lf 778271) (lf 94567664025616) (lf 882806691161735224))) (node (node (node (lf 95117487743109) (lf 108864805060676) (lf 95117487743109) (lf 95117487743109)) (lf 2056371) (lf 16980517101) (lf 9298122870339612098590)) (node (lf 2080563219) (lf 5973352519) (lf 2072701) (lf 116561118134336)) (node (lf 126455515504774) (lf 729173) (lf 3539285) (lf 16845930564)) (node (lf 3691421747) (lf 140752589652184) (lf 6641539521041959993372) (lf 135249057988688)))) (node (node (node (node (lf 10000343173) (lf 82473304375316) (lf 10000343173) (lf 10000343173)) (lf 9002839869819446395028) (lf 16443547845) (lf 105563585773596)) (node (node (lf 96217938911371) (lf 17181638744) (lf 96217938911371) (lf 96217938911371)) (lf 12685058221) (lf 7584211049) (lf 138550008840236)) (node (lf 5973155861) (lf 129757137682572) (lf 3416479) (lf 138553498501216)) (node (lf 3020201997) (lf 1728715) (lf 3342701) (lf 138001863278660))) (node (node (node (lf 10134560903) (lf 6125057705276382412822) (lf 10134560903) (lf 10134560903)) (lf 9076653868811560468630) (lf 16577781959) (lf 7084324430306089467934)) (node (node (lf 9731932296) (lf 1107994367903793222) (lf 9731932296) (lf 9731932296)) (lf 12953575607) (lf 68727329415253) (lf 105565196386356)) (node (lf 990895282651873420) (lf 102762974726248130400632852) (lf 3359007) (lf 10402988112)) (node (lf 7449468967) (lf 15101304989) (lf 3506557) (lf 13288669254))) (node (node (node (lf 11476770955) (lf 118758396592166) (lf 11476770955) (lf 11476770955)) (lf 11584834534455200006170) (lf 1941613) (lf 105563719991326)) (node (lf 99516339626131) (lf 15369674949) (lf 7986896983) (lf 1490998)) (node (lf 125906229436549) (lf 135804250415303) (lf 3408193) (lf 738675561106538518)) (node (lf 532527) (lf 123160269340830) (lf 95667175669776) (lf 1098986070345678916))) (node (node (node (lf 11611021453) (lf 135253084520516) (lf 11611021453) (lf 11611021453)) (lf 9224227824150015983770) (lf 15906676909) (lf 138549069316126)) (node (lf 47832447049751) (lf 7047094341) (lf 9445872513900345000124) (lf 138551351017536)) (node (lf 3825524773) (lf 14564376788) (lf 3318163) (lf 15838961772)) (node (lf 16308936883) (lf 1990885) (lf 8264852999531353325596) (lf 1071975467697684568)))) (node (node (node (node (lf 11074117765) (lf 90169885884436) (lf 11074117765) (lf 11074117765)) (lf 65424633159703) (lf 7047274535) (lf 1277980)) (node (node (lf 783713206245908618) (lf 17181818990) (lf 783713206245908618) (lf 783713206245908618)) (lf 16980091053) (lf 7584161873) (lf 123156845821996)) (node (lf 237595) (lf 6510223377) (lf 3178765) (lf 85222218596374)) (node (lf 130303739125925) (lf 1663131) (lf 3285391) (lf 1130534361642156102))) (node (node (node (lf 11208351879) (lf 9076536757075279380502) (lf 11208351879) (lf 11208351879)) (lf 4362543159) (lf 925801) (lf 95668115193886)) (node (node (lf 12013707411) (lf 1108013059601662032) (lf 12013707411) (lf 12013707411)) (lf 12819292319) (lf 139104664576213) (lf 1474612)) (node (lf 10551960982613777399822) (lf 134704738771093) (lf 3326245) (lf 138004279656552)) (node (lf 96218744414351) (lf 2072797) (lf 3441023) (lf 15838806124))) (node (node (node (lf 24740957888523) (lf 17181229094) (lf 24740957888523) (lf 24740957888523)) (lf 1548443) (lf 13429788193594314408036) (lf 9298023791147809767454)) (node (lf 117108525670533) (lf 127008023044231) (lf 135805995245751) (lf 123157516910646)) (node (lf 125356406513796) (lf 9076798002144061472918) (lf 3293509) (lf 137998776270870)) (node (lf 532525) (lf 1585320401457348688) (lf 105562780467216) (lf 1044943974328762438))) (node (node (node (lf 6346382602072256233604) (lf 127556637229126) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 4362575901) (lf 7584210991) (lf 7084360466799689891884)) (node (lf 100615985488007) (lf 181426532737034) (lf 210014103650366) (lf 1753174)) (node (lf 466981) (lf 761939) (lf 3473761) (lf 1130494776941264932)) (node (lf 93089501971846011145191444) (lf 133056612319460) (lf 94568469331996) (lf 6051207674188580175886))))))
set_option maxRecDepth 524288 in
private def p14552 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2262d385a3007600c600d804c805f00bc01c804d002a24c2000c001011100be02780a50b1a167c2c585ab10920de41ec88470062210402780b31092029441c8947061e10a4427802f10a100c601884470926148441b840f128e109c4a58429107e20f419281bd0ad212342b0816509b60b72423c59f108d252e2158444928b10a42224927852604d2422c2bb028520ee0fa80c681ef1ab407b86a68b17167c2c54839908e0ba4422452190760ba441c40018a420002477c397062523b61c883e691d70f4c0a244178682105a2cfc03b05c5022e01d808a8b17162c424458d9092167c01d858c901f0c0c02d480b857a23b22d9c80d05d2202a2d5c037046a001c0868109057e006c00a88d9070a0e44189459f8b3e21222d3c80f05e220322d1c80f05ee202a2cfc2e30b1b213417888468b17212c17788468b1315d422345838946111a2c0c065001d11064798440886323d421845758a0e01422b5c5bd11aa23822b3c2bf05cf0f4c46c408b885a0b9a017c02f01150916161824489ef13a427b412d823e04b209fc121027d15761e088ea825f047c097413d824204f209dc1210275052616081488a6b157429a45658b061602295c5830a55153e2d18564870716cc1c142578b66095a194c59f065107c62cf81f085ff169c17f45118b5614421f8c58d07e1151e2c583f08a2716241f843838aea0e0a194c56b06510bfe2b382fe84af153c12b41f18a8e07c2000c51300011446288800091cb0ff423d48df8246252a087c373021d0cb6275832c81d713a407545bb857223ba063c127018d12ce27584b28263048c0984133824604ca09cc12302711156276845489eb13a427a4145824a05120a5c1250295050e092814289f713a427d448f851a123a1afc04306bd06c61df88e4835706ac12e81b08b5b10cc1724553857a237a2a2c5530a89088e1118276886310c427145a1803608d2074c3c101d11676023890a80b301641d0459b80820b9a21cc4391289161e24283f10b3616b42c3456387720d1a2a1c42d00760b92291c3c7124d022e0da84270b7616742d085a70aa6158c2a1852305ba059407b808a8b77112c24a84848b2316b42c8454d802e0132257c5bb0a9a095a1a6c4af09c50d261a483870699252e1de813288c309ac0e24209885e251a101c209040609da186c44b08c10c1e1868307074125262d6858707e1251e2078444928b08ac0b849438a5e14e24a0c18f04ed0d7e217891e86bb0d741c7835e922f011c48b493f86560d6a11ac037009908ce11982630469228620684448a43169c2904107800e000c083482b8006042210dc04105c9085e10d825b042d043e1d883d107cd042e087800b0215091612288169053228442a81fd1051209600f8158902f092c35c44d389a6209443381111065134e2698821022a205a269c117022620aa072c0bd01c9134626983f709a103a6006806b01d124f61da850107d524ee20d81608b7f02f408445a981c208522a8c0550139139e274850a89cb13941fd84e6818b049406283a087df036449d43ed87de0e141f6454b84ae15742a84221844216fc2d4854a92770ef409a4137824604da49cc3d307cd0cb619684b28137015404d49378312003a49ac2b9059124ce0f98276926302cc027492f8ac215a22d8c187038915b62d4856c89630ffc27584b10741145e2d885170af60f722b0c5ab0ac12166497885902ea2132497c18102f62102496c38d073e0c4a220c429088124ae21a83fe89ef132427b492982420ab4078813c897f131425f83fe8a3316042c18558828f04940a344f986a6146429d40eb877e13e2073c0e7000e03aa168c019059f1064105815e80a30b4412c82ce809f0144001804e924f0f7c492c4ff124716e42bc49218afa14a62d48528923f08a40b8491d83e608ba48dc0bd02191666013800e8aef16ac2cc455f8aee157a29fc42d05c902fe05f82768a2b145429f405b8252016a489c4330876071a29bc9130a6d246623e81ca89171134245491788760b9248ac0bd020d244e2dd857881bf037c06c800e92230ff4267490f830e072a486c3b9068915ce2b983de921710ec17348ff824623fa484c32b0695241e14a82cc91fb048c47e45938b4e164a482c3b30625240e27484f8920314bc2bd457391aa15ea2b8c5830ae5146628c857091f3048c47c48ff878223f6149813691f70a4447448c58782231247cc3c3054204da47bc187038d11262158440888f111c1f9844891eb0fec1fe848a91e70fcc1fa848a8a37146c2db48f180ba115c47448e185122382477c291059123b611b826b039d23ae03c813691d3061c0d648e786060e82472c4e9053e11e427d48e38aae14be2d9852e829302640a440c5818a051a2a4c5b30a9106be03d8153035d23861d7845b09e5237e0f988dd830e0a5c13b455b823e0ebc096454191aa155a074c13702660a64074448f875e13c220bc41705b512362d58540814312341fc848e813f027c00480a08a3b14742ad48db817a003a46cc1250291235e195834691ab16cc2d848d38aaa23462dd8536919f170429ec5830a7916e62dd85b8919b01740d648cb851e0b22464c2970351231e2dc85bb0aa92316091807d053a04da299c3c90cc9146e28d8532826b048c09a43e3823e0ea413f812c87c304841e482a902790df61f1837d07c1) (ReplayFast.packedGroup 6 0x11f4236872a919f072c0e28435007205c2236c8cf13110f2e1e5897082ab11b40aa49a7877a269a4eac3cf1251274e001816c93a30a0427844e789ce1dea4e7c187053611c427d820b03512736287829b0e691fee23981aa833b21ac421819d0ff503ae23780ea939725e42e14931920e24c409e49199312246439549038a361cf21c2c3851205062e276818b04ed04c603e813083db07b425749c9856204fa4e1c8d509e5237609381f511b9265e04c89c281bb03744cb409d91b2015404e44cd899a08524e3c0d701ba003a2d4c2990b51271602e873c9387025c00749c183ee12ca295c52b0ab126fe0fa800e937b069410c49bb81ae003a4dcc56104ed1ffe00f87fe936f00fc0b849b583ee09da4d9c71f125102760a388d9007a02724d8c00d0219054e0a981aa935f080413b49a781c204e2496c3bd125925e628e82c492bb0a7403e81ac92930a644ae44b7852e038403e8138891312dc4a44487853204d20aac29702aa061c0d440e9890e12241ff402587820092002c00501d125c6159897892db0f344d34965879e25924afc28512bd241e1e789068edb0abc3b6473d851a1cf22b8c3ab0ae101ce14e807292bb0ef44ae415f8822057a2aec1230ab9052609281488b47009c2d1493b804e24ea4abc2b511a216e41e78907027a1354076835a925b04d409b805501bd24ae0dc8988920f0ad427e478b851a0ebc29788d5025a25c4247477d87560344146812c8edb0f2c4ab476b878e0f723b3c3c507520f7227cc4f902791d861e680f302791d6628189068eaf0f7449184fc8e8f071c0e5805512d91cf61d7812e8e6f0f0409b473588f203aa185c45709510c16182830b07411cc601b891a8e5f03cc07a86528e3700d439745738ae613ca1cac777072a1c8a0d2c01f034910e620584388d23007405841a5882a06940ae43958e621dac01c871b0d220e52398c71b02f21db2397c0ad029903de07b863e8e371c6c3988039006e1d640bd81750ec21d5c397892e8e63053400a804c8e371c6c001801502991c6e38d80ed04be099c136804d00721df4205894b088e08dc25282cd04a51c6e20a815d034a053401c871b0e5f11cc223472b879e04fa051c03f01451c9e1d7828d09e51c7e46982c48e371dcc0bd876a8d2300643c54439894a110a1cac76702fe1db20a6c14d125a049c094801b001d053639b89af024e04a40a687270b321cc41748734829b1c6c4d7873512561cf4138825f072a0e6c0a68197034e05fc395872f06be10e438f83610e8e0d4434849af925614fc3b949ad84be099c1644911922211ea495c127025224ac2cc873705ee1cc2495c1810e4d1136226892a9357054c0d349a9879226523c5c1270252003a3c1c2a905891cae39381750e551df63c1818102f61df23c1c78302ea1e2a4d3c0f3027513de1dd829b09ed26961d4895e934723e400e81cc934303ec080800e88c711ac23183fe933f130426383fe933b0afc1ea8103028d01861d4806093370afc07f814293330ea4030890107b914de29b837c804b04e40128314932f01e409c4995827e264e29b83dc80c30a24030812e8fa30ba43e8498f867a0c4a19bc32706ce0cda0e6c3c3131d07260e682650391264603a88f8931f0a8409a413380ea04ca4c6c333018d141614a8505059925fe01f816c8b6b25fc2da498b88fe262615a83cf09fd261e20a815c92e303244b841ff82ce09420c9c19303fd2466040891882b710540ad43e987620fa24c2c419082a13ea4c1c07511fd26061e883ea92ff15b419b446588da11941ff497d855613f22b8c287097a13c21a9c57106a50ed614f83b492f70ecc1f3406780de019a4bcc47f09fd019e033800e92ef07cc10a490387220c5a1dac3b5120515be19780c68a6b14d42b749038a02240a4bac28d075e115c27949738522256a4b8c4b5042925be476831692db00fc007496b806a028a481c471120525a6239896780ee06b24aac2c112a9259615a84fd119e04fa4b1c5050e31258626d871092bf033c096495d81c204d24adc2b90599256615c81ca92af136c27e43e987a20fa24aac09505cd0fa61b983e892a702540e54951803201322b8c5710b81253e20c815a80e701cc09b45278a5e149a4a6c2b7049a232a4a3c02302b124c607684d5046124be208891f8032057246dc03d11b505ce01f81728b5b01042d6490b85260b22428c01f02b9105e20d8416909f0f5446c48478086247a420c0230832083c0af44558aae0b1220bc02705b50096012841686030c0422a483f83e608c241ec42d0435147e216844482df010c0b7415183f60542288c0390099018e288851f00c520e620c815e906f0e141ad481187e60b92406c29711d1202603b83148fff10440ae45b3871e0f9a0b7c42f082205c40b7815f0aa605722d5c41b02bd169e14882c904ca06b22d1c41b02b9114600c815886370a641e08134862b0c541c4831a82e7070c21a817283430684228805685970adc165438387ba0e0c2bd458d83e608422c5c3690bd115860c783fe88a7114c02bc0570321148615d82cc891b0f0449344278a5e0f8a16ec25d026d02261d983108067036c063402f909200bc01988090072242c01885b2806716ac01787ff0b1621240198089011620342d98427081e013c052894b06f2111c40883d909260d4416e892f0649)) (q (ReplayFast.packedGroup 6 0x592244c29f08e213d221dc3c100ea04e2215c2a102710b2e12682ca82670f04099422d83e6093415b822c883f0acc40a435d81da13541ae417782ee1eca20dc2bb109d106615c85b088030b0446c436186c2156a1f8c28f05990e6615582c486c3146c393422792061c9a111c22704450d5e01c854c84eb0a4c4ad426f837a087e448888505e221f20e7c43f0ce506f60de888705e621ea0dec2fb05de21fa0dac18102fe21a20b2c17f115103de03b85a2808f13a4284402b8e4a254401a802b006e00e4139826904de07140b28795008e1d3c3c3875d0f3a06d4208894b046e1e8410f86a6808f2544027802b02ca1e5427684eb008e24bc20880f707fd05964a8802b0b46106c4ec804f01ef09a413980350072071401b826112d2028407b879b0e9e1e1c0de879e81ef09a413981c50142059407b875b0ebe1d2c3b181bd893206d435740f784d209cc0e280a101ee1e243a68791093206e435740f787260284134814b01ee1d443a98499036e1aba07bc0a1072609a41378399036a06f43d2842b046e0d8407b41bd836a0e4c1cc863f0d5e03cc24c86ad0f46252c1b0416585e205ec3c440478f320ba43d1402b8056011600c803b009900ae0158733083610ec396848902f61cfa015c4ed04e60e742758275072609a41c5826f005610ec25883ff0866011c022804100761c8411b81cf0e3a1cb43a48743043e06f435340478b220bdc4a887388057164417c8419082a0fcc200821b102200ac022804700761c84396873b0e821d1438e841f09221d0c22581bd02ca0d5c3a44165895a087c1f8854502c916463ba848988221e5a21dc4ed09d610ea21bc5910912117a1abc4eb086e0d5c271409d813a02aa248c4ed04e609a421985ad038a12423cbc4ed09d628223cac79705e20bdc3ca47978f360bb43cb4a0387e6138a4ecc4ed09d6106c1ff404980720122477c3b911de0d2a348c0170d21269623f85228ae711cc254445b8516116c2b9455f81a2156c480855e9073082c41c459580ea0c5216ac2d50b29157e1b2876685ab157c16a42ad80ee06aa078c0f1055a172a46bc3b106e6235a4a1c95f12861d82110c1ef0441171e1d485c681d70a540754923885a0b8227dc92306f90c062338300898b11d426284fa8b6b15c425e85b48b4b0acc31e44dd8b4a1372002c1230009249614289a4914f09c41ca845704be06b22b9c3a70ae520561e3892507b9204e4538813036e20524e4c28b09e1270e144812e937f0a044e149b1867a278a466c2a90ec116fe02185be8f171e2c39e826b11991ea604289c8887710ec1ff44c389861ea21a3c39707120d1a4d7c3c309f5269e14c89a680670cbc019432d83ee0cb24c9c9c702690b6e20782da8f4f0e9c1d286f0840b0a5c10247578536267c27d463d878e1d5a0fac071001d00ce0fa8032898702a43dc432d89860cb2312c3a707520e94312426384c6096410c423f847e197231ac6350c79029e3d487b9014e1e9a2e5c3c9132604f2103c207135d02ae3dc80ab0f4d00fe135825d043100f601e803f13b107662e581d8932b26fc13b4679807602d22eac1b9036a216a0ecc1d90cf207842ea48a7837206d445345cb83d6172a39bc0750e6d18f631e81d10c6d08fe11f86528e130db4377413f8e3e04fa31ac1d703be18d2266c3c90552265210ac215099917361b4836d0e11172e0eb81df0b95002600489b083b307640e885cc82b7168c0ad8825062927ee07989bb0ec124ee49d8161082a0c4214ec9fb13ad012600c804882630a74098493f87aa24fa4a7c2bd1405251e4a7815b104a24ec4a38318896310dc2584a1188e625724eac2b513a9272e15589ca923323442dc8918941f14244b94735853e1cd206ac0d50a3615c2506c24711c6257a110c0f50441282e14882cc941310b41ff4103857e040a503c2bb0eb1088615784db04421db2488c413122128160b381c482bf061c47481a9003e057a501c8d10b7224c4135891881ab0a141d680d50259280615282c491e30a341d7852f11aa23c248cc2b5123127fe1f984ce91e31cf447884f293fb14bc09645ab804e16aa4fdc0070016012241cc01f107127e64f3850e93ef007c00e821093eb1b7c26d870e93e7072c0e3803f013527c61e782b5027927be14d84c9077613ea395c2b50e55243616c80e312190c661dc8319072e0d2a465c2c11195275616288d313a927b61478934901f0634035880e93d711f404081c89397272c27f494189da25024dac3f908f503fe07f80f9001d05c60b88043038910d627589b482e3072c0e2843502e103761e0829901b927a6195830f069526ee29d81198a520462243c9490532048c1e0855d000a26ec2434931879e0ad446885b91261085610884190429279e1df846f09f5279615d88d893c70ee4188410387aa040c0a5417d82fa1eca4f0c0ed0231238e47182c489f30f3427c45278a4e04724eec3ad13b9277e1d6827f13bb034409649db806a00e40e2420584d608140d449b784961bca121c2430dbd05b6004816c81d7140c075411b823614ea2adc28d0ab5211e42389b7028511b615a846c8f9b1f340bd87f893b307cc116411b8a52046a3d7c015009112de1de84b68aa300d42a841778f6205dc3d7417d8f6205f43de45358a6a0cda4ebc037021923de00a81a688db061c0e288f70102) (q (ReplayFast.packedGroup 6 0xe9c1d486188c2b0ea41d2861491a70b6403d83148b2b01ec2ca48a98f6a1edc17687bc913b041407e800e906f0e1c41b447783e608da234c47708d20ffa26fc4e109be0ffa1c0c0d3070108ee13d823a91330db437d488d848e0db424840fb87aa0b0446c814701f6265a440c9210efd1e160f981690f09202e0b3880a80c7018c0e240b98b9a02e243bc431038d1b764b086dc90bb100c2c9485387ee23922c9c59306191e2e297878a901b0aec48545938b26144a3a6c2c1024a11cc14b818702aa203421a852700f603a446e874c90a30ebc4af458791fe15741f7806b01fe0e421a3c379068d148e12089b287bf0a2c15a83a707be148c2bc857b0b72235448389c909e612b4210840308b2161a427c5b9120e135446889f101da08cc0b3893103f201e2061c8f10af501f603e88fa81730dd444b40638186010c08640118a5e0a341d7855b025e02e4008806288cb061c15e855308da10d4293816908c9066e1d7852d0b5e066c393474b830e1d2a13ac50704e91cce15b824d0e65210610588c88eb309943ac482b849a27b2198c33113811e2615d83d51056106a134c3d51342052a0a2c7890e4901e60358079001d01661ea832b077a048c0a288d908162684134805880cb0f54408814500ca102a41dc2ab0e49200619f8800905710e40a3406580ca2682199c33301f6035c41d48118122023400743918582265c0a142dd900e0afc1de814311b203e41c8858105ba1fea403c0911335201623c81b106822022400c34110e51fee06f88de8f6302443d847c381fe1cc23d9c13300ea263a3d8c08d01be04ca3b1c8d50a5e156c3b1848e80a70f440294135861204d210ec21d09ca136c02447af8a0e282a3d2c3d3076e0faa3c3c2810f051dfe124811c8b6f0a3c499453f93de13244de451f83e6214410c438b91a216e43c3438186da15c41c585b7070215941d542dd8b020b7402d445b87a603fc0a3402580ea0a84237802513cd04d609181350741113e04a81c88827104c22783fe88230f4c49e435b85321cda104c2b30efd02a6191845a80a70cac1b9835a800300b40298000809302a444c804910ee0bdc44641b983f22632054c0a910a610440dc851f110106e602487a4815302a43e18039111a012443b82e90a7e2202054c17510b901263e180a910a601244038035004e0132024c04910a602a605481811131012604087c303721ec402441b9815222640bd885c8153223420789450f5e201c0548209100e22740dc885d039205d42eb88530f6303dc05947af8f5e00d43e147af8f5e214c013804d0f851ebe0ba820910b91e9643b82e911191e8e01a804c8f430a844d7479f800e000c086474380321442033c12700ce229a19bc92512020cda2cac1ab07c316ac18a416582ca2122089c27f0aaa155c468852f07c2044c09643bb88de16520cfc02b033d0b8e1dd82e2847b09ec3a14221847a08823cec0390f5d05be015816e8a570f5429546af856e1aba262c3bf098904ee1e7813a8f370a644c942078056081a3ccc2b70eb11e5e42081aa8f2b061c508449189220f723c8c29f08f2259a3c7c0770ff51e3611c89788f1326fc2ab478792561caa2eac5d5100206dc4024785857a08da3bfc32313491d8e25a87628ef714bc4924775879224a23b7c27f11c6277a3b4c72b13d626223b1c0c911ad1d7e2dc84ff878e13fa1d5c36d075510ae1e1842a8ebb0e9c4e4475b86720c1a2a0c3b312dd14ee15585710a821c921e6c3cd01e614ea142c28514191d4e216859a8ea30c7c18e85e0889b0c8c34941cb839611340e2474f88f214223a6c99703951c7e38f813c8e9711e44ae4301831e0c023a4c31f06f91d1607983690b951cfe160809502851ca61b483dc8b6b0f141d5452b866603ec1ad433786d21d9a0d1c33703461d8220ac187038a23a420a81a6858b047429582c48b2323441f0456d84f60ebc50642e787a60b9c46d81468a770aa428bc9bb027913b6155863c834715b429d419f833e068c13b443980aa007446d440b91b2096409b42e3899227a44f7404180820b8a1d5c3a507b90e761d383c70a2d0e2e1d585b4847708ec500431184822752130c40b094a11ea01dc261073a0e2c188803b007205d421c438b871600c41ce44398f1a1e1c1788788873b098439f802b03021ca21c5c2610eea00ac2c882f70edd0c46015876884c31dec276839d09d60e2c130842f07fe10e4207831084c31dec015827304c2111c25184a503521d140ba878f03321a523a2c02b04e609a40e387850efe06dc35841358182031412c81348e87091c28d4741857a061c0f9855311ba04a445389f7001e00f450241f580d207d22c0c06d0b01105620a844c8e77001c41547398f7a05ec3d8473383e624c228cc47913dd0e661d4876b0a320e62213c4270af51cb604a82c1121d1c9613d872486bb23442dc83e106ba25f2392c24705891c8616089528e3b13340dc881488030f54200439984fe0e6229bc2b50ec20da429b46a7856e1a9a357c24d12391ab61e389708d4f093441f45b1856a1d822d6c28913b9145e28b84f2864f0eac19380d30b691486147852085970a3c165459183022122200c0950801151615a881483370a240cd812e8a4f00ac13982610351146e46688d30f0513d607988348963277406885268923146416241658302) (ReplayFast.packedGroup 6 0x1e2409b405f849e017c1d486e9140e0aec050808d0dfe1c0c4ce809d08fe058c36b408d85660da405d405f849e017c04683c70752047c44c83dd0af614bc383877d0df5047e0e8869500ee11cc4698256811b0f6428485210dd1017e127828300be018607586e880bf0dc415983c709260ea408f88150b4a0f7424084830af614bc46a808d0bae01842f285cf051a0e74478873d0ab613c422e805f019612b4168c5470a260ca417f838280c30f1c1d483dd0af62354297812b1332018414684f1095a0b42046c3a90566205424184810b4a124c26b82e50bca023416842e5878e124c4cc870705a30f1c1d483dd0af6235440a828d073a2174278428386e20acc1d480bb85062052046c2b3030a0a241d4811f0ece20542d2839d0af215ec2c2848109b61174257852f011a02ec096424f8d7e093c35842cf877e13244f7832b060a2422152c1d303ba1a8a0f3c6f903ce1a3a14fc6ad0dc21db4314428388fe1c0a127c24f077a0774381807708e6054c12bc0b3016e0244026424f83ae07ac2ec424386461872119c29b099227e427b42138752236a030c69700c218820f7c2af0dc507b61ec837106f2225a0d5c3ab0df106a6225859283470dc43a4419f80ee11cc1f0878e81cb1a44072419383da24c20a5c075016501ce1e0807280b31ec402c41058fd21f9c17987da8047008c08280230e6a143c013c29f08f206c43c7896904d609944048027059e16ac0c98416818f031c408814a82a701bc0a94193853e13244f7821308ae0e540cf410588f201dc0d581b10b4e0b4405b40658a0601443ac81a880471a7c22780eb0de60194227846f0046090c4f782ab132218b43b7870a8047113c07586f3089e019414d89e7096a11bc4f7802313222674316870b03261c3a011c44f00ca11bc4f780eb0346008c38586710b5a14b417283310d65008e0d18065077e113c237829b13ce18b421d8075041a0c5c0e983030d66008c08241a38556113c032829b13ce12d423789ef03de19c4385870f01a20eb40d141ef84fa113c07589b700ca0a6c39b851a832716b406883ad0a69041614d89e70982131c23780e904660c044714023820a03f40114135897e279a032c44f01d61a7c36386f300ca152c12382830dbe0a940f7862d023e033c22a82830a92064c12b40658d3e1b1c2a5801f0486093c03282830de619c418886de80cb0f0c27488f91346210c232819907aa019409a886a8a97113c3cc86f303be1a7a228c1f50a3d03e615f8807028603e4059444f8a961c52057c82508a202ba1afc44106be113a0b1c16310b503e607c81f48a97078c34f451b8bee146c313451f862a0c5c16c8303001d11d623a88e288c3118411b401f85420f0c4c2801e83ef09ac0fb81ca88cb13944fa804887170a5c23242e5871614b2170c51f05c1086e172821b0cf1148e12a848904a5147e0208433122e072226ec2390f0d0d4e0768052855f0da41e382af09b60d4c1bf863c89b30ea424844d38216134a1a9c76d01ea0d4a16ec51d1075023615985a50a96135c26c81f080db201c16e808d125a1fec06f825b00da160407f856e89870f1439440b987b202e20f8c1f10a8d0e36274855309860e344e7435389b60d4a0b8c2bb030e02540b8873e89230ad43a2443785621d1213fc4ad086e1372089c2a90a45044613f83a907920aa408983dd092204442e54331929e0cc412a422d88b606fc11642418482184a011c5810045122615e893288d7023c049800e88c71bac1c086e487c713a409182a1057a07cc13b818d12820f0c0b481670eae267c01189c708d6147a08bc70901e21b3a089c27f022e044c3c1852d022a164208bc3e304fe044c08b8782847f094c11f886c866316e446882bd123227c44838769031e03b426a8169133e0cc4231875713de0dec41b447184aa21b40d6c249102d06a62818295091211c40d68839035116d61d589010b59109e06d80e3001d044608884268a7f0a6c29f41138752044a24dc49d09350d961b285b488b70adc2db4367857e116a10ec34f04390c9e1b383268baf05b437f404b814a012a21bc403086d137e154871e86bb0f1c1ae44c3852e1d0220fc3a7083d11a61c58578883f0a04248440b852e040a1dec1d30d2901661de83d500b201b4205434b8bc211fc2eb416188fe1b9a011c9c70855007e0b08023003e10aa0c5c4c90695040e46a810282db012c2f1409d92fe02720afc29103e616dc0c58937020a137c41f410392ea1e2a04ec10302da230204dc47f083d012e472804b12e6027203dc18702d211a4111404b91ca027415c818705220f643a788fb00f626744a689f302be130c0e1804b0e7101ee472809d07b21d3c47d807b030e0a440d482b90b7603ec261809b13b6219c3918206898710643ce84c2846705a4119486784a216ea3a7c4730e9d05e642b817910cd1e5e23c87970361027647288f7013e0aec1ea804f013923fe12882c891ef013c26148c18206274c134423389c208ca1a2c01b002e0d1245ec3a90c6506e607e81b891770c8c38144eb912205ec42b446989d611a4293404b830e276c025801911ed125e24d88bb092e230224dc495093622f205fc127017d0f6e069836d11020f6a472c8e50dd123c61d589010ef906be14b81ae91cb07ac2f148e3877e1d5a46fc77b0af5236e1d2862291af)))) (q (q (ReplayFast.packedGroup 6 0x8b4160805d077200cc4cb80e305b2051c1c7818b0a110176008834f0b9a0f641ba805700521394419804906a221f42ce875309d5015e422802983f60034014809500b900a61478011069e07ec00682c107b2015c04f894d0a121e7c0148063099227bc4c382190e6202d2031c1fb001a0b04008834f129a1e7c4f6835f07b20dd42e6889109d6211c1f9815d0302212a02ec1fb001a015c04c814100220d3c16083d9129a246c14e810d00ba14241dc84e909920d1c062405d80220d3c1ec83750b9a1eea02bc28f00220f141a781fb001a0b041ec805d1292015c11c824d13ca21141c7850909ca03b43cf8009053a13244f78519098a01fc4c389c106e2072c053826b0b8e08641ee80c9023215f202ec011069e0f641ba85cd0ea2221202bc1fb11960032014c26b00c5004637f811f07aa07ec006812d002204c4200828f011a0b040278147012e0ee4075840102da268402b82d906c600a402e87b9063e0f1c2e385c507ba240409b4029812e0a3c4d0893501c600a4484411f83f60034008840102da0a3c046811f026104de39e89c30ba5047e1b880eb0c4a047c3b54131802207ec006813108022534272817100921b740f1869c82631bfc1ec81310ea214244474131824a0f540fd800d0022175c20d8097013204dc147808d06e204c4442812507aa07ec00680110836025c04c813707b20dea09bc4e9084e0b3a098c3c7026e171c097c11f07b904b620d80108053082c014411f8af614bc37d861f0b5a1a5207dc29b08de279c26384c101d20c040e484a7085e267a042c1c511ea23cc21985608023004404286fe813f02541608125030e0a5c3968077086a1052042c1fb08020032021c187052e26aa008c1fb001a1bfc07d804300220d8c1b680570df500461ec81fb001a004404280fb07aa0b040a3850b112e0d64441809f05b221e4174888e81c3101422582d508bd027e1e387070c3e23c437d408583f600341ea82c111b2025c0a480fb06e20a6c4f381fb001a131c26080e90602267c20e83d9046611bc2778493000e06cc1bd8893112a112c042845f0b1e15dc2424085880a101c43985991095015e195890c80870f642878751111d0046160833301ba265c4078268801b004404286b1007a0da4147834f07b2047c15880f30ec210dc29e837f074e0ea42e084f909aa04b415b81f3049a027c35386af12ee084439d8043005604240068127132a015c26482cb0a1218cc25b80e080af09340f983a907460a3c02b80eb124e027202bc3a30c4a04c402b412d823e10dc1d3812d01d607ba096c12d12920ac43b0853d0b8210dc1d4834f053d04b615887610a7a170421b83a507961c32070c24d03e60a3c09189a701c203742d4806b0b1a00ac22d8453034206441fc834d0d4e1abc0b784a6823f2534081c2af0ca5015e09c821507fa015a042c08500221ac401e810303ae197421b811f11ad040e14d89e70992040c4628665042610da081c29b13ce1324081812d086e0e940e98698825b0a6c4f384c90506040e32e843701730e94377408580221ac401e80b9010a04b44628103086e04441d381dd0c61040e1538329098607742fc81030ce904b61b488c511ae10dc261865f0be2196c2bd857f0abe0a3429788d50a9e1964096812f09e613c4064805d08ae12d418c82d3063a10fc17e40b980221ac401e80850172054c1d382a511ad054e21b82ba81730aec4a482b10ec223442bc843706ca0e9c3d381d30d35021e32d80870cb10216008834f07b2143c042409f81920ac41e2834f086e03cc1bf851709f208e426a883f0b7e2472008c0110dfd021627b80b880230cc41de80851306004407583710792027c1d383dd01e215e439986d6813f22f41e483dd01e215e439986d880231ac44c180a5013e0dc41d383c907ba15e439980f10021027e4c1809f02a61c1c28c889882a7260c04f819300ee229c4c182b1079213a40d8851908f21e443cb84c7040a084c156815304ca0f742e5820b0af203b42dc898d02be03c44c586d4813f061404f836304ae226430f85bd065613241d4852f0ac6032409682890d29064e38283ad0c4106160c283a90bfe075430e418581e20f241ee85790562048404d861d0d261b540c28289056e09340c9409f813e1a9212bc98b0e05004636a80110c21027e0ea8718810b0cc4358803d010a1ac407583e10bca0e9c1b883c907ba095c04f43e187921ea446883c38af2068a04fc0f10bb5021604f80a10ea2222c401808506950ef601e8664875b0ea404d438388fe198a081c297050215ec2c2878d02050cc635881d70dd10ca61d383a90bf90c1605b87a301650bfe059896b016d0bce1d483a50be9021e1d2809a805b1a3437885b50c3100461d482b10792172c4d483dd005a021c2bd88d511c20042172c3a7074a1bf215dc2bb03ba074c31c42bb8cb6075431b428383a618ea13fc45904fd095e399857881b30dc4078403d807a1ac2058c3fb13fd01b603687b101b2050c4eb80b0807b00f435f424f8f86154442242438d0a16b43664163877214bc46a855b0e7a123c39380c900ba12d422b8347062d04de22689990485017e26d8612807b017c127803d0dd1047e1d383a512921bc201ec28f0c3e121c046803d0dfe0abc36b403d8576093401e899a8177136c2ee409d8d5a18ba046c3c1124e) (q (ReplayFast.packedGroup 6 0x444326406980b600f40048095021a0da41e2807f074e0f742bc857b0b7214bc07c80b3138a01a203fc05b007a002404a807f01d603e410e86b480ff046402d807e8233016c01e8009021a0da430582450731016e1a7836900b60c9c1d383c507ba161428e8119023e260c248883b0cb9047e41d88c513060434036868903a21aa2036c73704b204cc03a806c818f1cdc13c81330192091c15582c480b7016c08c8983021a26440634119866e187a02dc33700b603ac4c1863280b707ec1ec805b1322045e2858470818f1bdc11e867680b70cdc319833700b617ec11e861680b707ec1578603022e1804063805b0c1d045e0e9861681ff0b7430b40c7857e0efc23780770b2a1e441c2831704d606241cb80ff018e2014073410d812a052a083c075029600d405b40918122211401b80b482070c7437340fb81aa1c32074c3b90a3d038e1dc8450810b067c0ad406f89960212021c06f00850236149808c801b07ec00640dd879e0f7a06bc2bd109d0316153871c81870e941ed40b9922e216204cc3830c7d023e0a7843f109901761e4805d07b901fe00486b880b7016c309407981d617b2034c76d0c09016e3b688c7047500b632a876d0cdd00ae03c813880530cec03f400f83c207ac3454009801e0a5c0fd800d030e00241ec802912d211cc2eb816d035e23a44648527005600b428587790912043411f402d82aa061c15c89ed10562374103820b040213943a3839b096603a2015c18708e6232414b89e70a320e34105820f06ea134a014c00f052e07ec006818700120f64014850912e600b401585d702da139c0868779091100ae01683d903f6003400780290a1225cc14b818700ee229c0d3802b0912148c02d894910da01a4088824080d30dc446b83c901e20f7436880c30c1d016e1b8802d07b207ec006800f005214244b98297030e01dc45381a70056122402d852306f6092c455405b8f4e045a016c3d903f60034004800f005214244b98297030e00b42eb84e70ef21224081402d83f60034004800f12e60a5c0c38077114e069c0158489047d00a60c389cd036211e442089ec801f0dc404c83c9001e0aa4014824b083d00a60078099005a252401483a503be1a62014c1fb001a00a404c800f005a0c6c15480f109da13342e584d5010203b440789c7018a03ec371402d8222077c300400f81320f2400783a707ba15ec46a857911a203c4090808f0052124c0fd800d056a124440a863d13e21cac26a842101da03bc040802d12920c6c40789c7018a1a14366828b0eba09fc1ce402d91aa14bc0fd861700b61a2a007c099011e00a40168949017203c4007402d811e00b41d48616805b026407884910059016e04f873d032a1c9a016c099011e00a40fd800d005a048c14c89490636003c1d287a70d9a1bb427489e702320f8c15e81f30982083402d89b8801f0c6c06b80dd056a07ec00685cb135218f4076808109aa203c0078069018b0af40b3847680d303ec368402d811e0f6401682330dd500b604c82b50792023c01481fb001a00b430a846f07ba172c40a863d0af603b423e84d50a5e0c04034878511c5026604780090cba077c31d408f86e225340478099074e03c436b409f8842235424784ad11aa0a34393848f095e100c22581f081330024332408f8052023c04c894d130603ac36c877511a20f0c2f64099929a023c01480eb0c660ea41b880f10dc5023e01480eb001219da034c2430c1d016e270891c805300a402d8447113605ec0c0885f0e86215202dc7c500530f64097812d03f60034062800907b2041c1b88028808f0634047830300d2016a014c10b0066011c014850909ca0a3c15c89ed13de1314196845708ce0ffc1ca809f01c6080c0c6800f013205ac214811e813f13240858033026e0de41a4809f0ffa168c34e8197109504de4f7853f03ea024c0fb410783f600341ec8047025a031400480290a120a3c15c89ed13de131422b8447072a041c019813701c6080c0c6800f012602d41ab811e826f13241dc82e312120b642d1803f016e04c64ed804c820f27bc22b8395020e08d40988915012602d2098c4c906560b3c1aa85628133024c04c412d86e204b2097c94d0a1d04b61ec850902320f641bd84471122047c0c087bb0e86212a092c8cf0169047e42c891f0e7104661f983f508e9043608584f4818b1d4402787b8813f1cbc419409992b207240b58560810b038c0ab803e80ff168c19e821680bb27f42bd40119226166a004c011069e07b402e83d900122534014c2330a15002602e81fb001a002404a802906e2013c3dd402980220d3c1ec8378801300441a781fb001a00a43a682c102861e7c0048063846a02d2004c34f00121e7c4a483d9053a01fc053858b06f21eea02ec063129a0f64008834f00ba17341ba80290a161dc40fd800d024a0a6c4f380850912082c0df884b02ea215a031c06303f60034008834f0b9a0f641ba802904a6142c042c29b08de279c1df84c7098203a425383010eae10bc0bc406380220d3c0fd800d00ba026424385cd00521d341e2850300c50176008834f0b9a00a40fd800d0e9a0f1402e80fb00c71894097405d83f6003440783c100220d3c2e683d906ea0b040a1879b006e1eea02bc59d010a0722014c02900220d3c0f6402987b2143c0fd800d024a0f64023802900ae) (ReplayFast.packedGroup 6 0x12e025802b001a0f24013827b048e0aa409f8081101e1e0c2aa823d05861bfc4e5847d00b200241ec811680b30a844f381cd06020cfc06f805905be0d7202cc2a10269012e01383c9048e09ec3c185590aca0eac08986d3004e091c13d87830aaa0b0c004800d07b211c402588f90a15012e12a80d68057009c161800907b2143c2384027801a012c37480270dfe02340158795130618ec0f085c8804f016c013802b00b20e9c374800d06d20884261857d0a52194c14983c1124e20342ae83ef019208e44f0839080b7009c015805907021ba436d82af0dfe02343354027805601641c086e9001a012c3ca898300b607842e480270bcd00ae02c800d00961e540158493001a06cc34a831f01b900ae01586e900b2260c1d380d90bb900ae006804b0dd201641d384910dfe0e043ca829313061a540f083a7078e00342f3802b0af2046202cc04b0dd2016400680eb0f2a078435240598dd2260c03c804b86e2012c1438381074e016437483c707ba0e742bd88d509e212ec25c805d0dfe023433283c707ba15e42dc88d102421cac4f88989120e020c077842108960b4202ec05d001a1ba40258287073a115c03e83c700b2088437080a90d0d01760258287001a1ba41ce845700fa0e0402c83c7074e0f742bc8293001a017424886ff00561bea02ec00d00b602a438680270ce5016e030869880970dc4381804b00b21ba402d808d0cca0c8c1be857911a21dd436b405b8dfe088437186ff044200343a581e90d0d012e02d805d001a1ba4149805906460df42bc802b009607a4030c0270c7500ae2dc88d107821cac4f88989120e0204076847d09aa203c40580df037200aa02ec05b00b200343748323004e1bfc462853703d218ea02dc89900b20f1c02d86f901a622041d5405b86461bec1e380c280b3231437489830bd6078c2e8403d86e2073419f83351002212c44980e11129009e1498586801b1ac41b88059001a009c01e80a5078e187c19b89990bae1a5202cc059001a016c01e83c1011a249c37f80c906d203ac44084c3074e1c1a02cc02700b2009c006805b011a1bfc1b4806b025e170202dc137004f009c006803d00c20174036807f010e0ee4048805b05660f1c04c83a9124a0f7429683630b7213f426a86ff0656106c295881103ea0d1405b409980da187a013c00d007a01b4013857a810f03ac1e38625010e22641ee40878af614bc49281110c4101fe1e385c7023215ec29789250b8901b602e89830bc50176006803d00ba1ba441d80270aad0176006805d004a178a02ec00d007a01744c8806d113200344c883c7007a0f7406387a680db161428e883b08c5017615983c700b90186006803d00c2187c492852d0b7201ae356870280c3003403080a1078202344c18293124e23f41a5855d00d6093c3e04061801a00f4030806d013a03fc2e1406d85660ea449282850a5a05843af40618142003401e83d900c22644462850d113e11fc0b08705070200940f340618566003401e834b09fe170c28e883b0bbd01762f383a50296177a02cc61f07520824381402580b201b2006c05d0c820174006864500c2040c012805d0bf5018602e800d0c9a009402e80610cae20ec2ab852f124a17ca030c05d00c203ac3334061804a0acc02e809909fe16f4013c77b0c3d0096006805d0c9a04e44c183c700ba009432e837100fd009601283c700ba04e401389830cad009e13d82471396026408f8666804b017400680250c8a0e04330402580ba04e4006802505e60184043864f0c8e0db404d864b01d6009c0a0408785660f1c49282850a5a14bc2dc857b0d5a0eac334865901d619b2030c2f305660f1c2f785f506da052c04d85f1028617e2012c05d02720034030864f0c8e0e941b6809b004a192a030c98305660f1c33083a506da052c04380250cbd017635883c902420ac403083a7018a0a34096837100ba20541ee80f10b4a26a406585790af606ec04f412d818a0184081c9250a5e15ec09640c58c3e04e40068061074e260c08186b706e20312081c13900ea260c006806102060e9c158814706561ba4062883b028a0d8c2aa8457070a255a0a3c4910dfd040e081860902230e0430d4103874e260c08186bb0d6e0db4062410387021bea030c103028e1c1c0888060828f003435f89250a5a16e412b41038c3e04e40068983028e040c08f86eb033e074c34b41038272003408181530292077438241538d7a1ab41b8831d09f5052609c807508560324158827b048e0dc4162410393060584081898906e213ea0a3c2b1079204e400681470292009437e82e50d82052e13d888c8293260c3744147828e0f240ee84690355051e4c186e502c20e941b68544823f01d408f414381d617f20a0c2830cad04e633286b107c2178a070c01301c104de0ed86e8825f159445d837c825b0e9c299811986e20f7202fc05f0c5503e629885290efd0256128805080ff091c153841e80d3025407c405b80b601a403f811913060da41e283a707ba15e446880090d720024466864c8233016c1b483c500fe0e9c1ee857b00120d3c1ec860b02c623c4361407f80fe01d402d8069001204641d286cb0d86047e23783bb0f420d04215411980121244326407f80b601a4004807f01d6193c26c860c80ff016c034800900fe190c26c860680ff016c03480090c16))) (q (ReplayFast.packedGroup 6 0x276c05a400d876202dc4ed800d01c60c4c477808d0825009e00180110a0e0ae4282802b016e276c0138007009900ae00880030a0e0ae42828071005611ac01380b48057043c00089550216004415c856f04b623fa013c9db001a07d4071891111dd004600882b913b6153200ec315067a1502008c10f000602dc00e80b50076024c0fa82b9017e0b1c008833d0b1222a200ec0b5012602dc0fa80c101b6007415c84390762000c2838505000225ec04e8393127602fc1638027061e24441a14027888e035c077802302e605f200cc021016d003600d81308007000415c80948003000c15c850512aa000426a8019001a19dc38989070b8214f42d8400d80020064006801f87ee280a006c019001a124c15c80010006009c164822b10ee061c282818f08f6112400f40278926000415c80030a0a0974148887702d2138c1fb88530886007e2188022801b000c07083af003200344aa801f0e220264339401f8006038400c8955129a15d428380828033260c00680030572141400084d5004e006431989070b7a23542b8810f0c45006601380190572000400f802b0b7608ac236402b8926003400182b90a0a25340ad844700b1007e01380190002135400f85bd120d007e00188d511c21c9c22b810f001a15c400f8698804f000c4aa86648033000c4c1800d057214144a6810f09a2039c01387af0a0e006441440278e3203ec317400d929a00344c1860a801b000c4aa894d0c9a000426a894d00060ae4282800d0456009c48385bd11aa259404081c504ba01fc36488e10d95009e4a68027030e1a0a013c001001a08ac15c81c5010213544b2400d80060ae42828955000225342dd85750c8a1a0c36484d5120e15ac3654003929a00ac034803d1306016c00084d5120e16f4297885101350006001800900020032001c2b90a0a009c00180470e3209d43194047929a011c11c8955057214140138003025619dc38c86cb0f5e141c06783cf056a006435283ed029e0d8c40f851701ce03cc08787128007009c15c850512aa011c00182b90cee018c148846d00ce01ea031c1e30d49009e4a6804701c2009c001810f05c20ec44aa808500c601ac28380c5088e02a40634063804e043c4a6804701c2255403e40038006024c0318078810b25544a6808387da01f61b1806b8472025c32686c5009703cc0474001857a01ac041807d059a096c02380e1004e012c034894d03660294042823703860c2c0004085929a08a4042885f02ea2152041c09301060384013804b00d2253415e81b3014a09ac13981bf038208dc0578457000102be1dc84ef094e038c05e832f01fa0f5c1d080b1068d01f602382c700d6020c15e807d044a00ec13b407d808e0b1c0358083057a01f40e3803b044501f6013804b00d6024c15e81c3094208dc0fc80e280d7011c013804b00d601e405980b500e20132035c94d057a08a40e2841903920974057895b09462162025c94d09de1424035804a80030ebc14684f3044e0d842d780cf019a032c000807c8097251c025885480d713bc507402781c2009c4a684ef09a2038409580e700d60344067882681a313bc268882701a21b0a035c06b12e603840958047129a039c146823907da00641b180d509621b0a06ac4bd019e037440f406b81c201ac013c94d00560354013406b81c2141c095894d01ce0b0c03580eb0d86033c07240eb8256039c06880e5904612741b0406b8d9201ac38640e19306187a00cc159104a006405b40b18162228203cc047129a07fc04980e0808f0af4485861f008e014403085070e05011e023893504ba256404082bd04b608c40768721052a16ec3838079027614e446a88e10d2901e60f1863a808f014415e890b129a24d412d8291045e08c40b481c3015e011c07580e501e203d403c81e30d9103d612488431042053c067860081e302bc25180b50166005444e81b5005d03ae0578507016a02cc00a889d005e122c22080eb02ca1274077c6c9029e1a82075c0eb02fe060c45240eb915a060445140e1857a118206ec699029e1b0a06cc0d901ba22fc17488b481bb0bc417688b281b322dc45782f71171035e3e487c7022a1eb2069c0c705e21fca063c10505f60bbc3ef40c5870e16ca061c21903e6094a054c3450099027e40888ea813b0e24476406b81aa01ac4b186f481370024006409587e2025204cc2b51285025e06780f90ab5023e1e782b5023604f2025c04b029e00aa046c3f31369021e07980f50ca1020e093809303ea053203fc50712b5008e24d84970932127c46140098012008a03ec0090c9101e6004868080db0024192406b80121c52030c0090e01017615a83cf0ec616f429c8907027a13541a9405b801218b202cc719011e1a92025c0090d3d00f6004867080570024363402780121c2a006c7170013002435f837100190006468872b000227c200fc07711f500361e3801f001a187a00fc3a911be0f72006c00d00121afa006c00d004e091c02d802b00b20f1c155883b0aaa155c2ac85b911aa15944be84d5003e0e9c20f89d109860d8c25a86ff127e0cac08080df0ac5007e013883b0ab215940d1800d0056043400f85ec8057012c332401f8056016c01383c7048e09ec4e5847d001200343ca801f0542279c23784ef092600f202dc027078e20ec2ac856507561bea02cc097101d) (q (ReplayFast.packedGroup 6 0x142f188c503ca1a52004c0490035001e0448095018d000e1bb80018002013c00187b5013a1ee401282f712461ef2001c001013a0d8c19c800301521bfc01d8007012a0b640418009002e030c2e485df0496012a004c001000602a401d804f0e461d6c05540078002111c02787bd000602a4000803b009e014c04e87230f721d6c17880a700821eda001c003013a000404d808f012e002405d82390dfe013c1b182d7000e111421484a9061e02ac02585c88013013c00487b906421c0a004c053088e013c3de40038006001e04e8001009e001c2ce87cc800f1fc43fc82f10fc9000e223840f088a10a4000804f0ae6000c01481ad0fa5000e20784450852111c2b985a300020cec217833d04aa098c01f81c703b1000604e802d000e010c0598077007600043ad801d016602d400a800b006e027c026803900b201e42c181c90196175431a80f30cf6077c3554001800e02cc05a80150016027401b809f009a00e403b802d00b209b4133825f04e20e7c1ca81c500be115c01789e313620cec000821900fa025422380a10ee6008c01586c9000607f43b24007800e1c6c3914007807600b40038447001201d41824009808602b43ad88a8800f001c0168059001202b401a830501d200642528078801300ec02180b70eb600b405b80770022010c004849300b2027445484a50b06004a003c02d00b200ec021809d0136001c005832f060a0e8403b801100660c2445484470b06124c0048013803e009c01287bf1152212400987eb00f6066421081a9061a12ac256859700d614542068151099d00b604e80668057015c07981ce803b016404a844700f10006021800105b20cf419c833b00760c1407b830700ee085c1ca81ad0eaa1e4c3c0801d03fa066433f400185b2010c19c89ad000200ec183808305fe02dc048804c803b0b0c12a802d003a0274033802a8093026c3d9830300e100b6161825510c9007601d8447003a012400c85ab081e0ce402c878f088a02a42528583085e16ac12282c304aa00b40ce83070eee06643c0402d858609540bb81d7001600b433e401d85860954122801d0a8621841748862803b0074045809d016a20f40248025804a1eda021c0a900b1009e03787ee8037009c02a859f003606f401380550b3e087c00dc01b00c2110200dc0270086006c288844700da072403f80550dfd01fe1b588130d6101b60568093094a0302030c4a3012501560578084804f009c05a4033824e0cbc18340278086024c05b8055061e021c058808d004e00cc24984a300c202943f387f50fee1f74225842300da15a42bb807f090a1f2c0d980a280c31ee4043808d05de1eda019c087011a00ca021c04301020182046c08d015e019a065c831105e0ba44164059817a032c02c87c50dfe199407985a11069032e04b8093011e026c1bb408b81161d4c05a4083810e04a44734061810621cc43e82e911090016002806080bf017c0304037806e0182006c00d00c100060008060818f2604030409f813e018202ec05d00c103163d2806081870d9c03040c18a82018205fc3b500c102f61f48060817715d403040b192720182057c3d100c102a61f28060813b0dcc030409b8762018204cc50100c1025e1e98060812b141c030409387da0182047c3eb00c102361f3806081130edc030408787660182042c97b00c1020e041887b05d621c2041c2ef05ea21ba040c42d043501d600c807880930b6c00cc01b0031009617487b4802f139400b402186d60f3200bc0210091001603a8737004a04cc05b8259000a005c173407f892a112c0db8425090901f6061825480f7101c20488b08027212400987d480d701ac3eb40478496016a021c047008501e603c807b10ea0ba443f407b85ee0bc4437407990f621c4176888680e304cc08380de80df1f6417487e280d31ef403487b680d71f8417487ec80d30bc43dc404390ea010c44840678b3e010405a4059911e21e417b82e900b2226a031c53911a2102c2aa84dc80bf168c04481a51209016e1b784b080b3248c4414057887e1c42029c43f0bd5011e02382f705f22212023c87305f621c2021c2f5110d007e00f894a801324f4004403d8822002201bc03713ae159c084402d88d60722005c00700160132015c86910c60bc44324021817617a200ec7d10f9d004607b87ff1151003615587250aaa16e412383cf047a241c26f80ed09aa014c37f40039036207417888188003000415c8003030e16ec01d825111ba010c23581248007000c15c800d04ba0b24000894904a1000e08780110b3e000c28382b9001a0974164802b0022111c0008505003a02cc00a8511039223cc48f8858803b111c0e080ad037e020408784e50472063c1358955087a00742358251065a01bc1ff401d86c6043c08584e50ade032419e80d9003a017c22b811d06c2149438988d10b7225b401640118056043c0008955021600340c7826b000602d405b81c105c20044454833d004215bc2354011821e042c28382b90a0a098427280490f5600443e08499092a2222015c10f0006141c01582e10067111c013402b818a0ec4087800112aa000c15c800d04ba0b24283834502160944019846b00ae111c1374027820a031c06987dc8023021c36e400d8002000c08784e50022141c15c850512aa009c196810b0066003403881f508d6) (ReplayFast.packedGroup 4 0x28001000e01a2000c00100060022000c00500aa00040038079082e00c401c88588013006c0274007922e001400380450e71001e05c8005888e001400486e90016187c2468007018a01441498093059a032437f866504720d8c15189fa8017001402c800d00161bea006c0090dd20a34144870700ca1a52005c0090dd202ec11c805a801300140048707001600f4332800d0df602f427b811f0dfe1afc30f8247019e0082006c0090e0e002c05f869504fa2644023861e8017002438380bf0d2a07942f14009800a0a04004861f018a199400586bf0a76003437d400b85020014004861f018a199418886d70016178c0ed86b102460b0c007400b8012187c03981df0d29002616180050012016437d4005812a1ba415580990e0e001430f856d0d7e002437d80130d2a004433280630015004604d80108027025404c87070dd2001430f80090df6026c155819b11a2002c3328011800202c2005c76100ba1bfa004c6e90556092c3b7400581321c1c04a86e9000a002437d853b06b61afa004c009000b026438380950dd20a0400286650bc6004400586fa8023025437480050cca026438381db0d620a0418886d7024614ec35f800f8716003a005c949001a1afa002c0950dd2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14552 : (runProg 6 (evenMask 217) (s14552,get4 s14552 0) p14552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h12 h16 h24 h39 h60 h64 h76 h80 h84 h88 h100 h102 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4637 u39 39) u60 60) u103 103) u124 124)
  have u81 := (R (R (R (R Z4638 u39 39) u60 60) u103 103) u124 124)
  have u33 := (R (R (R (R Z4639 u39 39) u60 60) u103 103) u124 124)
  have u97 := (R (R (R (R Z4640 u39 39) u60 60) u103 103) u124 124)
  have u20 := (R (R (R (R (R Z5394 u39 39) u60 60) u84 84) u103 103) u124 124)
  have u36 := (R (R (R (R (R Z5765 u39 39) u60 60) u100 100) u103 103) u124 124)
  have u63 := (R (R (R (R (R Z5836 u39 39) u60 60) u103 103) u124 124) u127 127)
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s14552 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z7069 u16 16) u80 80),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1335,(R u49 Z2525 49),(R (R Z5099 u60 60) u124 124)⟩,⟨⟨Z300,(R (R Z7459 u16 16) u80 80),Z300,Z300⟩,(R u29 Z1504 29),(R u63 Z2802 63),Z5438⟩,⟨Z556,(R u109 (R u102 Z1905 102) 109),Z3304,(R (R (R (R Z5829 u39 39) u60 60) u103 103) u124 124)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R u45 Z2302 45),Z3762,Z6358⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7191 u16 16) u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1383,(R u49 Z2586 49),(R (R Z5170 u39 39) u103 103)⟩,⟨⟨(R Z351 u103 103),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z351 u103 103),(R Z351 u103 103)⟩,(R u93 Z1536 93),Z2868,(R (R Z5503 u60 60) u124 124)⟩,⟨(R u45 (R u29 Z634 29) 45),(R u36 Z2049 36),Z3385,(R Z5968 u4 4)⟩,⟨Z1131,(R u109 Z2328 109),Z3825,Z6596⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7398 u16 16) u80 80),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u12 Z1419 12),(R (R Z2675 u100 100) u124 124),(R (R Z5232 u60 60) u124 124)⟩,⟨⟨(R u65 Z441 65),(R Z7808 u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u93 Z1593 93),Z2979,(R (R Z5630 u39 39) u103 103)⟩,⟨Z768,Z2182,Z3498,(R Z6012 u4 4)⟩,⟨Z1190,(R u109 (R u102 Z2364 102) 109),Z3885,(R (R (R Z6789 u4 4) u16 16) u80 80)⟩⟩,⟨⟨⟨Z261,(R (R Z7434 u16 16) u80 80),Z261,Z261⟩,(R u93 Z1488 93),(R Z2757 u38 38),(R (R Z5285 u39 39) u103 103)⟩,⟨Z504,(R (R (R Z1812 u97 97) u100 100) u103 103),Z3045,(R (R Z5702 u60 60) u124 124)⟩,⟨(R Z934 u81 81),Z2241,Z3642,Z6270⟩,⟨(R u24 (R u20 Z1213 20) 24),(R (R Z2460 u16 16) u64 64),(R (R Z4879 u39 39) u103 103),(R Z6853 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7082,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1345,(R u49 Z2532 49),(R (R Z5119 u39 39) u103 103)⟩,⟨⟨(R Z323 u39 39),(R (R (R Z7463 u16 16) u80 80) u104 104),(R Z323 u39 39),(R Z323 u39 39)⟩,(R u29 Z1508 29),Z2820,Z5457⟩,⟨(R Z560 u76 76),(R u102 Z1960 102),(R (R Z3311 u124 124) u127 127),(R (R Z5840 u60 60) u124 124)⟩,⟨(R u93 Z1076 93),(R u109 Z2315 109),Z3769,(R Z6420 u104 104)⟩⟩,⟨⟨⟨Z87,(R (R (R Z7201 u16 16) u64 64) u80 80),Z87,Z87⟩,Z1394,(R u113 Z2602 113),Z5179⟩,⟨⟨(R u24 Z363 24),(R Z7706 u104 104),(R u24 Z363 24),(R u24 Z363 24)⟩,(R u29 Z1556 29),(R (R Z2890 u88 88) u104 104),Z5535⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z2107 u33 33),Z3434,(R Z5976 u4 4)⟩,⟨(R Z1143 u88 88),(R u45 Z2333 45),Z3861,(R (R (R Z6733 u4 4) u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z7403 u16 16) u80 80) u104 104),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u20 (R u12 Z1427 12) 20),(R (R (R Z2680 u84 84) u100 100) u124 124),Z5242⟩,⟨Z459,(R (R Z1653 u80 80) u88 88),Z2991,(R (R Z5647 u60 60) u124 124)⟩,⟨(R Z774 u80 80),Z2186,Z3564,(R Z6024 u4 4)⟩,⟨(R Z1197 u88 88),(R u45 Z2386 45),(R (R Z4781 u60 60) u124 124),(R Z6799 u4 4)⟩⟩,⟨⟨⟨(R u102 Z277 102),(R (R Z7438 u16 16) u80 80),(R u102 Z277 102),(R u102 Z277 102)⟩,(R u93 Z1492 93),(R u102 Z2770 102),Z5294⟩,⟨(R Z509 u76 76),(R u36 Z1819 36),(R u109 (R u93 Z3141 93) 109),(R (R (R (R Z5729 u39 39) u60 60) u103 103) u124 124)⟩,⟨Z980,(R u12 Z2249 12),Z3689,(R (R Z6296 u16 16) u80 80)⟩,⟨(R u24 Z1217 24),(R Z2484 u80 80),(R (R Z4891 u60 60) u124 124),(R (R Z6857 u4 4) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z7093,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1354,(R u113 Z2552 113),(R (R Z5130 u39 39) u103 103)⟩,⟨⟨Z331,(R (R Z7468 u16 16) u80 80),Z331,Z331⟩,(R u93 Z1528 93),(R (R Z2839 u103 103) u127 127),(R (R Z5482 u39 39) u103 103)⟩,⟨(R u12 Z568 12),(R (R u102 Z1971 102) u104 104),Z3317,(R (R Z5857 u60 60) u124 124)⟩,⟨(R Z1091 u81 81),(R u109 Z2319 109),Z3811,Z6436⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1409,(R u113 Z2612 113),Z5188⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z7743 u104 104),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u29 Z1567 29),(R u113 Z2933 113),(R (R (R (R Z5563 u39 39) u60 60) u103 103) u124 124)⟩,⟨(R Z718 u80 80),(R u109 Z2121 109),Z3454,(R Z5990 u4 4)⟩,⟨(R Z1147 u88 88),(R u109 Z2356 109),Z3874,(R (R (R Z6780 u4 4) u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z7407 u16 16) u80 80),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,(R (R (R Z1463 u76 76) u84 84) u124 124),(R u113 Z2714 113),Z5254⟩,⟨(R u12 Z472 12),(R (R Z1658 u80 80) u88 88),(R Z2995 u124 124),Z5661⟩,⟨(R Z908 u17 17),Z2209,Z3596,(R Z6140 u104 104)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R u109 Z2409 109),(R (R Z4810 u60 60) u124 124),(R Z6830 u4 4)⟩⟩,⟨⟨⟨(R u102 Z286 102),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u102 Z286 102),(R u102 Z286 102)⟩,(R u93 Z1496 93),Z2775,(R (R Z5304 u60 60) u124 124)⟩,⟨(R u12 Z518 12),(R u36 Z1824 36),(R (R Z3181 u61 61) u64 64),Z5736⟩,⟨(R (R Z986 u81 81) u84 84),(R u36 (R u12 Z2260 12) 36),Z3719,(R (R Z6324 u16 16) u80 80)⟩,⟨(R Z1278 u17 17),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z5062,(R (R (R Z6862 u4 4) u64 64) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z7179,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1358,(R u113 Z2557 113),Z5146⟩,⟨⟨Z343,(R (R Z7477 u16 16) u80 80),Z343,Z343⟩,(R u93 Z1532 93),(R u24 Z2850 24),(R (R Z5491 u60 60) u124 124)⟩,⟨(R (R u12 Z588 12) u16 16),(R u102 Z1975 102),Z3333,(R (R Z5869 u60 60) u124 124)⟩,⟨(R u24 Z1108 24),(R u109 Z2323 109),Z3818,Z6548⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7310,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1413,(R u113 Z2616 113),Z5218⟩,⟨⟨(R u1 Z408 1),Z7785,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u93 Z1581 93),Z2953,(R (R Z5605 u60 60) u124 124)⟩,⟨Z722,Z2164,Z3462,(R (R Z6000 u4 4) u104 104)⟩,⟨(R u24 Z1158 24),(R u109 (R u102 Z2360 102) 109),Z3880,(R (R (R (R Z6785 u4 4) u16 16) u80 80) u104 104)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7417 u16 16) u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u93 Z1484 93),Z2743,Z5261⟩,⟨Z492,(R u102 Z1756 102),(R u63 Z3016 63),(R (R Z5685 u39 39) u103 103)⟩,⟨(R (R Z930 u81 81) u84 84),Z2224,Z3618,Z6242⟩,⟨(R u24 (R u20 Z1207 20) 24),Z2435,(R (R Z4823 u60 60) u124 124),(R Z6846 u4 4)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u102 Z291 102),(R u102 Z291 102)⟩,Z1500,(R u102 Z2780 102),Z5420⟩,⟨Z550,(R u36 Z1832 36),Z3208,(R (R Z5819 u39 39) u103 103)⟩,⟨(R u24 (R u20 Z994 20) 24),(R (R (R Z2293 u76 76) u100 100) u124 124),Z3758,(R (R (R Z6346 u16 16) u64 64) u80 80)⟩,⟨(R u93 Z1292 93),(R u113 Z2511 113),Z5069,(R (R Z6873 u4 4) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1336,(R u49 Z2527 49),(R (R Z5112 u60 60) u124 124)⟩,⟨⟨Z302,(R (R (R Z7460 u16 16) u64 64) u80 80),Z302,Z302⟩,(R u29 Z1505 29),(R u63 Z2805 63),(R (R Z5440 u60 60) u124 124)⟩,⟨Z557,(R u109 (R u102 Z1906 102) 109),Z3305,(R (R (R (R Z5832 u39 39) u60 60) u103 103) u124 124)⟩,⟨(R u24 (R u20 Z1007 20) 24),(R (R u45 Z2312 45) u61 61),Z3763,Z6378⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1388,(R u49 Z2587 49),(R (R Z5175 u60 60) u124 124)⟩,⟨⟨(R Z352 u103 103),Z7517,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1553,Z2871,Z5504⟩,⟨(R u109 (R u93 Z654 93) 109),Z2050,Z3390,(R (R (R Z5970 u4 4) u16 16) u80 80)⟩,⟨Z1139,Z2329,Z3830,(R Z6608 u104 104)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7400 u16 16) u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u20 (R u12 Z1421 12) 20),(R (R Z2676 u84 84) u124 124),Z5236⟩,⟨⟨(R u65 Z446 65),Z7833,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1606,Z2982,(R (R Z5635 u60 60) u124 124)⟩,⟨(R Z771 u80 80),Z2183,Z3501,(R Z6016 u4 4)⟩,⟨Z1193,(R u109 Z2365 109),Z3886,(R (R (R Z6791 u4 4) u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z7435 u16 16) u80 80),(R Z270 u38 38),(R Z270 u38 38)⟩,(R u93 Z1489 93),Z2762,(R (R Z5288 u39 39) u103 103)⟩,⟨Z505,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R Z3046 u124 124) u127 127),(R (R Z5705 u60 60) u124 124)⟩,⟨(R u20 Z941 20),Z2242,Z3645,Z6280⟩,⟨(R u24 (R u20 Z1214 20) 24),(R (R Z2461 u16 16) u64 64),(R (R (R (R Z4880 u39 39) u60 60) u103 103) u124 124),(R Z6854 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7085,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1348,(R u113 Z2549 113),(R (R Z5124 u60 60) u124 124)⟩,⟨⟨(R Z325 u39 39),(R (R (R Z7464 u16 16) u80 80) u104 104),(R Z325 u39 39),(R Z325 u39 39)⟩,(R u29 Z1509 29),(R (R Z2834 u103 103) u127 127),(R (R Z5461 u60 60) u124 124)⟩,⟨(R Z561 u76 76),(R u102 Z1967 102),(R (R Z3313 u124 124) u127 127),(R (R Z5844 u60 60) u124 124)⟩,⟨(R u93 Z1077 93),(R u109 Z2316 109),Z3771,Z6426⟩⟩,⟨⟨⟨Z88,(R (R Z7296 u16 16) u80 80),Z88,Z88⟩,Z1395,(R u113 Z2603 113),(R (R Z5180 u60 60) u124 124)⟩,⟨⟨(R u24 Z369 24),(R Z7717 u64 64),(R u24 Z369 24),(R u24 Z369 24)⟩,(R u63 (R u29 Z1557 29) 63),Z2893,Z5536⟩,⟨Z671,(R u109 Z2110 109),Z3437,(R Z5978 u4 4)⟩,⟨(R Z1144 u88 88),(R u45 Z2335 45),Z3866,(R (R (R Z6764 u4 4) u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z7404 u16 16) u80 80),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u20 (R u12 Z1430 12) 20),(R u49 Z2682 49),Z5243⟩,⟨(R u12 Z460 12),(R Z1654 u88 88),Z2992,(R (R Z5650 u60 60) u124 124)⟩,⟨Z776,Z2187,Z3575,Z6108⟩,⟨(R Z1198 u88 88),(R u63 (R u45 Z2394 45) 63),Z4799,(R Z6811 u4 4)⟩⟩,⟨⟨⟨(R u102 Z282 102),(R (R Z7439 u16 16) u80 80),(R u102 Z282 102),(R u102 Z282 102)⟩,(R u93 Z1493 93),Z2771,(R (R Z5295 u60 60) u124 124)⟩,⟨(R Z511 u76 76),(R u36 Z1820 36),(R u109 (R u93 Z3150 93) 109),(R (R Z5730 u39 39) u103 103)⟩,⟨Z981,(R u36 (R u12 Z2251 12) 36),Z3703,(R (R Z6298 u16 16) u80 80)⟩,⟨(R u24 (R u20 Z1218 20) 24),(R (R Z2485 u80 80) u104 104),(R (R Z4898 u60 60) u124 124),(R (R Z6859 u4 4) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z7100,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1355,(R u113 Z2553 113),(R (R Z5135 u60 60) u124 124)⟩,⟨⟨Z332,(R (R Z7469 u16 16) u80 80),Z332,Z332⟩,(R u93 Z1529 93),Z2840,(R (R Z5484 u39 39) u103 103)⟩,⟨(R u12 Z569 12),(R (R u102 Z1972 102) u104 104),Z3321,(R (R Z5860 u60 60) u124 124)⟩,⟨(R u24 Z1096 24),(R u109 Z2320 109),Z3813,Z6522⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z7300 u16 16) u80 80),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1410,(R u113 Z2613 113),(R (R Z5190 u60 60) u124 124)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z7746 u104 104),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,(R u63 (R u29 Z1568 29) 63),Z2942,(R (R Z5578 u60 60) u124 124)⟩,⟨(R Z719 u80 80),(R u109 Z2122 109),Z3456,(R Z5992 u4 4)⟩,⟨Z1148,(R u109 (R u102 Z2357 102) 109),Z3875,(R (R (R Z6782 u4 4) u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7409 u16 16) u80 80),(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R (R Z1464 u76 76) u84 84) u124 124),(R u113 Z2720 113),(R (R Z5255 u60 60) u124 124)⟩,⟨(R u12 Z475 12),Z1712,(R Z2998 u124 124),(R (R Z5680 u39 39) u103 103)⟩,⟨Z926,Z2212,Z3613,Z6156⟩,⟨(R u24 Z1203 24),(R u109 Z2412 109),Z4811,(R (R Z6838 u4 4) u64 64)⟩⟩,⟨⟨⟨Z287,(R (R Z7446 u16 16) u80 80),Z287,Z287⟩,(R u93 Z1497 93),(R u102 Z2776 102),(R (R Z5307 u60 60) u124 124)⟩,⟨(R u12 Z519 12),(R u36 Z1826 36),(R (R Z3182 u61 61) u64 64),(R (R Z5744 u60 60) u124 124)⟩,⟨(R Z988 u81 81),Z2269,Z3722,(R (R Z6326 u16 16) u80 80)⟩,⟨(R u93 Z1281 93),(R u113 Z2506 113),(R (R Z5065 u39 39) u103 103),(R Z6863 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z7180 u104 104),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1359,(R u113 Z2558 113),(R (R Z5165 u39 39) u103 103)⟩,⟨⟨(R Z348 u103 103),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u93 Z1533 93),(R u24 Z2853 24),Z5492⟩,⟨(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u102 Z1976 102) u104 104),Z3337,(R Z5954 u4 4)⟩,⟨(R u24 Z1111 24),(R u109 Z2324 109),Z3820,(R Z6572 u104 104)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7311,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1414,(R u113 Z2617 113),(R (R Z5219 u60 60) u124 124)⟩,⟨⟨(R u1 Z414 1),(R Z7803 u104 104),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u93 Z1582 93),Z2964,(R (R Z5625 u39 39) u103 103)⟩,⟨(R Z746 u16 16),Z2176,Z3463,(R Z6004 u4 4)⟩,⟨Z1164,(R u109 Z2361 109),Z3881,(R (R (R Z6786 u4 4) u16 16) u80 80)⟩⟩,⟨⟨⟨Z244,(R (R Z7419 u16 16) u80 80),Z244,Z244⟩,(R u93 Z1485 93),Z2749,Z5264⟩,⟨Z495,(R (R Z1762 u97 97) u100 100),(R u63 Z3018 63),(R (R Z5690 u60 60) u124 124)⟩,⟨(R (R Z931 u81 81) u84 84),Z2238,Z3619,Z6244⟩,⟨(R u24 Z1209 24),(R Z2457 u16 16),(R (R Z4841 u39 39) u103 103),(R (R Z6848 u4 4) u104 104)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u102 Z292 102),(R u102 Z292 102)⟩,(R u29 Z1501 29),Z2782,Z5425⟩,⟨Z551,(R u36 Z1835 36),Z3209,(R (R (R (R Z5820 u39 39) u60 60) u103 103) u124 124)⟩,⟨(R u24 (R u20 Z996 20) 24),(R (R (R Z2294 u76 76) u100 100) u124 124),Z3759,(R (R (R Z6348 u16 16) u64 64) u80 80)⟩,⟨Z1307,(R u113 Z2512 113),(R (R Z5070 u60 60) u124 124),(R (R Z6935 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7078 u16 16) u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1342,(R u49 Z2528 49),Z5115⟩,⟨⟨Z308,(R (R (R Z7461 u16 16) u80 80) u104 104),Z308,Z308⟩,(R u29 Z1506 29),(R Z2810 u39 39),Z5443⟩,⟨Z558,(R u102 Z1956 102),Z3306,(R (R Z5833 u39 39) u103 103)⟩,⟨(R u29 Z1044 29),(R u109 Z2313 109),Z3764,Z6388⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7195 u16 16) u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1389,(R u49 Z2588 49),Z5176⟩,⟨⟨Z353,Z7552,Z353,Z353⟩,(R u29 Z1554 29),Z2877,(R (R Z5506 u60 60) u124 124)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z2054 u38 38) u39 39),Z3432,(R (R (R Z5972 u4 4) u16 16) u80 80)⟩,⟨Z1140,(R u45 Z2330 45),Z3852,Z6660⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7401 u16 16) u80 80),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u20 Z1424 20),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R Z5239 u39 39) u103 103)⟩,⟨(R u65 Z447 65),(R (R Z1629 u16 16) u64 64),Z2989,(R (R Z5640 u60 60) u124 124)⟩,⟨(R Z772 u80 80),Z2184,Z3506,(R Z6020 u4 4)⟩,⟨(R Z1195 u88 88),(R u45 Z2383 45),(R (R Z4760 u39 39) u103 103),(R (R (R (R Z6792 u4 4) u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨Z275,(R (R (R Z7436 u16 16) u80 80) u104 104),Z275,Z275⟩,(R u93 Z1490 93),Z2764,(R (R (R (R Z5289 u39 39) u60 60) u103 103) u124 124)⟩,⟨(R Z506 u76 76),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R Z3048 u124 124) u127 127),(R (R Z5725 u39 39) u103 103)⟩,⟨(R Z962 u17 17),Z2243,Z3656,Z6282⟩,⟨(R u24 Z1215 24),Z2467,(R (R Z4881 u39 39) u103 103),(R (R Z6855 u4 4) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7086,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1349,(R u113 Z2550 113),Z5125⟩,⟨⟨Z328,(R (R (R Z7466 u16 16) u80 80) u104 104),Z328,Z328⟩,(R u29 Z1510 29),(R (R Z2837 u103 103) u127 127),Z5462⟩,⟨(R Z562 u76 76),(R u102 Z1968 102),(R Z3314 u127 127),(R (R Z5847 u60 60) u124 124)⟩,⟨(R u93 Z1082 93),(R u109 Z2317 109),Z3774,Z6428⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z7297 u16 16) u80 80),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1407,(R u113 Z2604 113),(R (R Z5184 u60 60) u124 124)⟩,⟨⟨Z380,Z7718,Z380,Z380⟩,(R u29 Z1565 29),(R u49 Z2895 49),(R (R Z5560 u39 39) u103 103)⟩,⟨(R Z694 u16 16),(R u109 Z2115 109),Z3451,(R Z5980 u4 4)⟩,⟨(R Z1145 u88 88),(R u45 Z2336 45),Z3868,(R Z6765 u4 4)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z7405 u16 16) u80 80),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,Z1440,(R u113 Z2708 113),(R (R Z5244 u60 60) u124 124)⟩,⟨(R u12 Z470 12),(R (R Z1656 u80 80) u88 88),(R Z2993 u124 124),Z5656⟩,⟨Z883,Z2188,Z3589,Z6120⟩,⟨(R Z1199 u88 88),(R u45 Z2395 45),Z4802,(R (R Z6817 u4 4) u64 64)⟩⟩,⟨⟨⟨Z284,(R (R (R Z7443 u16 16) u64 64) u80 80),Z284,Z284⟩,(R u93 Z1494 93),Z2773,Z5296⟩,⟨Z512,(R u36 Z1821 36),(R u109 (R u93 Z3151 93) 109),Z5732⟩,⟨(R (R Z983 u81 81) u84 84),(R u12 Z2255 12),Z3710,(R (R Z6306 u16 16) u80 80)⟩,⟨Z1254,(R (R Z2486 u80 80) u104 104),(R (R Z4901 u60 60) u124 124),(R (R Z6860 u4 4) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z7154,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1356,(R u113 Z2555 113),Z5141⟩,⟨⟨Z334,(R (R Z7470 u16 16) u80 80),Z334,Z334⟩,(R u93 Z1530 93),(R u24 Z2844 24),(R (R (R (R Z5485 u39 39) u60 60) u103 103) u124 124)⟩,⟨(R u12 Z575 12),(R (R u102 Z1973 102) u104 104),Z3328,(R (R Z5863 u60 60) u124 124)⟩,⟨Z1105,(R u109 Z2321 109),Z3816,Z6536⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1411,(R u113 Z2614 113),Z5208⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z7757,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,(R u63 (R u29 Z1569 29) 63),Z2946,Z5596⟩,⟨(R Z720 u80 80),Z2136,Z3458,(R Z5994 u4 4)⟩,⟨(R u24 Z1154 24),(R u109 Z2358 109),Z3876,(R (R (R Z6783 u4 4) u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R Z1465 u76 76) u84 84) u124 124),Z2731,Z5256⟩,⟨Z478,(R (R Z1737 u33 33) u38 38),Z2999,(R (R Z5683 u39 39) u103 103)⟩,⟨Z927,Z2222,Z3614,Z6190⟩,⟨(R u24 Z1205 24),(R u109 Z2421 109),Z4815,(R (R Z6840 u4 4) u104 104)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R Z7447 u16 16) u80 80),(R u102 Z288 102),(R u102 Z288 102)⟩,(R u93 Z1498 93),(R u102 Z2777 102),Z5308⟩,⟨(R u12 Z522 12),(R u36 Z1829 36),Z3206,(R (R Z5747 u60 60) u124 124)⟩,⟨(R u24 (R u20 Z990 20) 24),(R (R Z2291 u76 76) u124 124),Z3735,(R (R Z6328 u16 16) u80 80)⟩,⟨(R u93 Z1286 93),(R u113 Z2507 113),Z5066,(R Z6864 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z7182,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1360,Z2575,(R (R Z5168 u39 39) u103 103)⟩,⟨⟨(R Z349 u103 103),(R (R Z7484 u16 16) u80 80),(R Z349 u103 103),(R Z349 u103 103)⟩,(R u93 Z1534 93),(R u24 Z2856 24),(R (R Z5496 u60 60) u124 124)⟩,⟨(R (R u12 (R Z591 u4 4) 12) u16 16),(R u36 Z2047 36),Z3339,(R Z5960 u4 4)⟩,⟨Z1114,(R u109 Z2325 109),Z3821,Z6580⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7316,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u12 Z1416 12),Z2626,Z5224⟩,⟨⟨(R u65 Z434 65),(R Z7804 u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1590 93),Z2965,(R (R Z5628 u39 39) u103 103)⟩,⟨(R Z747 u16 16),Z2177,Z3465,(R Z6006 u4 4)⟩,⟨Z1167,(R u109 Z2362 109),Z3882,(R (R (R Z6787 u4 4) u16 16) u80 80)⟩⟩,⟨⟨⟨Z247,(R (R Z7421 u16 16) u80 80),Z247,Z247⟩,(R u93 Z1486 93),Z2752,(R (R Z5265 u60 60) u124 124)⟩,⟨Z502,(R (R Z1791 u33 33) u39 39),(R Z3023 u60 60),Z5694⟩,⟨(R (R Z932 u81 81) u84 84),Z2239,Z3620,Z6260⟩,⟨(R u24 Z1210 24),(R (R Z2458 u16 16) u64 64),(R (R Z4846 u60 60) u124 124),(R Z6849 u4 4)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z7454 u16 16) u80 80),(R u102 Z293 102),(R u102 Z293 102)⟩,(R u29 Z1502 29),Z2787,(R (R Z5428 u60 60) u124 124)⟩,⟨Z554,(R u36 (R Z1844 u4 4) 36),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5821 u39 39) u103 103)⟩,⟨(R u20 Z998 20),(R u45 Z2297 45),Z3760,Z6350⟩,⟨Z1327,(R u113 Z2515 113),Z5071,(R (R Z6939 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7080 u16 16) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1344,(R u49 Z2529 49),Z5116⟩,⟨⟨Z314,(R (R (R Z7462 u16 16) u80 80) u104 104),Z314,Z314⟩,(R u29 Z1507 29),Z2817,(R (R Z5451 u60 60) u124 124)⟩,⟨(R Z559 u76 76),(R u102 Z1957 102),Z3310,(R (R (R (R Z5835 u39 39) u60 60) u103 103) u124 124)⟩,⟨(R u93 Z1070 93),(R u109 Z2314 109),Z3767,Z6416⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7199 u16 16) u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1391,(R u49 Z2591 49),Z5178⟩,⟨⟨Z357,Z7614,Z357,Z357⟩,(R u29 Z1555 29),(R (R Z2889 u88 88) u104 104),(R (R Z5524 u39 39) u103 103)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u45 Z2084 45),Z3433,(R Z5974 u4 4)⟩,⟨(R Z1142 u88 88),(R u45 Z2332 45),Z3854,(R (R (R Z6716 u4 4) u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7402 u16 16) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u12 Z1425 12),(R (R (R Z2679 u84 84) u100 100) u124 124),Z5240⟩,⟨Z455,Z1645,Z2990,(R (R Z5644 u60 60) u124 124)⟩,⟨(R Z773 u80 80),Z2185,Z3559,(R Z6022 u4 4)⟩,⟨(R Z1196 u88 88),(R u63 (R u45 Z2385 45) 63),(R (R Z4765 u60 60) u124 124),(R Z6795 u4 4)⟩⟩,⟨⟨⟨Z276,(R (R Z7437 u16 16) u80 80),Z276,Z276⟩,(R u93 Z1491 93),(R u102 Z2768 102),(R (R Z5290 u39 39) u103 103)⟩,⟨(R Z508 u76 76),(R (R Z1817 u97 97) u103 103),(R (R Z3050 u124 124) u127 127),(R (R Z5728 u39 39) u103 103)⟩,⟨Z979,(R u12 Z2246 12),Z3665,(R (R Z6294 u16 16) u80 80)⟩,⟨(R u24 Z1216 24),(R (R Z2483 u80 80) u104 104),(R (R Z4886 u60 60) u124 124),(R (R Z6856 u4 4) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z7089,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1353,(R u113 Z2551 113),Z5127⟩,⟨⟨Z329,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z329,Z329⟩,(R u93 Z1527 93),(R (R Z2838 u103 103) u127 127),(R (R Z5481 u39 39) u103 103)⟩,⟨(R Z563 u76 76),(R u102 Z1969 102),(R (R Z3315 u124 124) u127 127),(R (R Z5854 u60 60) u124 124)⟩,⟨(R u93 Z1083 93),(R u109 Z2318 109),Z3810,Z6432⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z7298 u16 16) u80 80),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1408,(R u113 Z2605 113),(R (R Z5187 u60 60) u124 124)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z7739,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R u63 (R u29 Z1566 29) 63),(R u113 Z2921 113),(R (R Z5562 u39 39) u103 103)⟩,⟨(R Z695 u16 16),(R u109 Z2116 109),Z3452,(R Z5986 u4 4)⟩,⟨Z1146,(R u45 Z2339 45),Z3873,(R (R (R Z6779 u4 4) u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z7406 u16 16) u80 80),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,(R (R Z1462 u76 76) u124 124),(R u113 Z2713 113),Z5245⟩,⟨(R u12 Z471 12),(R (R Z1657 u80 80) u88 88),(R Z2994 u124 124),(R (R Z5660 u60 60) u124 124)⟩,⟨(R u20 Z894 20),Z2189,Z3591,Z6136⟩,⟨Z1200,(R u63 (R u45 Z2398 45) 63),(R (R Z4805 u39 39) u103 103),(R Z6829 u4 4)⟩⟩,⟨⟨⟨Z285,(R (R Z7444 u16 16) u80 80),Z285,Z285⟩,(R u93 Z1495 93),(R u102 Z2774 102),Z5301⟩,⟨(R u12 Z513 12),(R u36 Z1823 36),Z3158,(R (R Z5735 u60 60) u124 124)⟩,⟨(R (R Z985 u81 81) u84 84),(R u36 (R u12 Z2257 12) 36),Z3715,(R (R Z6312 u16 16) u80 80)⟩,⟨(R u29 Z1255 29),(R (R Z2487 u80 80) u104 104),Z5060,(R (R Z6861 u4 4) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z7173 u16 16) u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1357,(R u113 Z2556 113),(R (R Z5145 u60 60) u124 124)⟩,⟨⟨Z340,(R (R (R Z7473 u16 16) u64 64) u80 80),Z340,Z340⟩,(R u93 Z1531 93),(R u24 Z2847 24),(R (R Z5486 u39 39) u103 103)⟩,⟨(R u12 Z581 12),(R (R u102 Z1974 102) u104 104),Z3331,(R (R Z5866 u60 60) u124 124)⟩,⟨(R u24 Z1107 24),(R u109 Z2322 109),Z3817,(R Z6540 u104 104)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7307,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1412,(R u113 Z2615 113),Z5211⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z7774 u104 104),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,(R u93 Z1580 93),Z2952,(R (R Z5600 u39 39) u103 103)⟩,⟨(R Z721 u80 80),Z2159,Z3460,(R (R Z5998 u4 4) u104 104)⟩,⟨(R u24 Z1155 24),(R u109 Z2359 109),Z3878,(R (R (R Z6784 u4 4) u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z7416 u16 16) u80 80),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R u29 Z1483 29) u61 61),Z2734,(R (R Z5260 u39 39) u103 103)⟩,⟨Z491,(R u102 Z1755 102),(R u63 Z3011 63),(R (R (R (R Z5684 u39 39) u60 60) u103 103) u124 124)⟩,⟨Z929,Z2223,Z3615,Z6238⟩,⟨(R u24 (R u20 Z1206 20) 24),(R (R Z2433 u103 103) u127 127),(R (R Z4818 u39 39) u103 103),(R Z6845 u4 4)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z7451 u16 16) u80 80),(R u102 Z289 102),(R u102 Z289 102)⟩,(R u93 Z1499 93),(R u102 Z2779 102),(R (R Z5310 u60 60) u124 124)⟩,⟨Z531,(R u36 Z1830 36),Z3207,(R (R Z5750 u60 60) u124 124)⟩,⟨(R u20 Z991 20),(R (R (R Z2292 u76 76) u100 100) u124 124),Z3756,(R (R Z6330 u16 16) u80 80)⟩,⟨(R u93 Z1287 93),(R u113 Z2508 113),Z5068,(R Z6865 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z7188 u16 16) u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1380,(R u49 Z2579 49),(R (R (R (R Z5169 u39 39) u60 60) u103 103) u124 124)⟩,⟨⟨(R Z350 u103 103),(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z350 u103 103),(R Z350 u103 103)⟩,(R u93 Z1535 93),(R u24 Z2859 24),(R (R Z5500 u60 60) u124 124)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u36 Z2048 36),Z3372,(R Z5966 u4 4)⟩,⟨Z1128,(R u109 Z2326 109),Z3823,Z6588⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7318,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u20 Z1418 20),(R u36 (R u20 Z2647 20) 36),(R (R Z5227 u39 39) u103 103)⟩,⟨⟨(R u65 Z440 65),(R Z7806 u104 104),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u93 Z1591 93),Z2978,(R (R (R (R Z5629 u39 39) u60 60) u103 103) u124 124)⟩,⟨(R Z748 u16 16),Z2178,Z3496,(R Z6008 u4 4)⟩,⟨Z1186,(R u109 (R u102 Z2363 102) 109),Z3883,(R (R (R Z6788 u4 4) u16 16) u80 80)⟩⟩,⟨⟨⟨Z255,(R (R (R Z7422 u16 16) u64 64) u80 80),Z255,Z255⟩,(R u93 Z1487 93),(R Z2755 u38 38),Z5266⟩,⟨Z503,Z1811,Z3041,(R (R Z5699 u60 60) u124 124)⟩,⟨(R (R Z933 u81 81) u84 84),Z2240,Z3639,(R Z6264 u104 104)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R (R Z2459 u16 16) u64 64),(R (R Z4856 u60 60) u124 124),(R Z6850 u4 4)⟩⟩,⟨⟨⟨Z294,(R (R Z7455 u16 16) u80 80),Z294,Z294⟩,(R u29 Z1503 29),(R u63 Z2796 63),Z5432⟩,⟨Z555,(R (R (R Z1894 u33 33) u38 38) u39 39),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R (R Z5825 u39 39) u60 60) u103 103) u124 124)⟩,⟨(R u24 (R u20 Z1000 20) 24),(R u45 Z2298 45),Z3761,Z6352⟩,⟨Z1328,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z5094 u39 39) u103 103),Z7054⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14552 ok14552)
