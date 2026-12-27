import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s34209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 130853024677926) (lf 57349)) (node (lf 352291) (lf 1008918477656555596) (lf 352291) (lf 352291)) (node (lf 2056363) (lf 954857684640317484) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348688) (lf 11007123492) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7305658333200028598407) (lf 3375457) (lf 1153035864956862502) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 7084333429808762830864) (lf 92919941079177) (lf 92919941079177)) (node (lf 14295867589) (lf 117659824472116) (lf 14295867589) (lf 14295867589)) (node (lf 7986798631) (lf 138002668585008) (lf 7986798631) (lf 7986798631))) (node (node (lf 81605370723237347941498886) (lf 107212048023568) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131404458746023) (lf 112160387203096) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132620) (lf 138552693194836) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852679253) (lf 1062977065811017832) (lf 7852679253) (lf 7852679253))) (node (node (lf 954862087250813060) (lf 810742495423397932) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339772796967) (lf 8264916056523206393896) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761493) (lf 698140415144149006) (lf 1761493) (lf 1761493)) (node (lf 141304157438144) (lf 9002749775282748817420) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1335435) (lf 3424567) (lf 135252279214136) (lf 1335435)) (node (lf 125905692598437) (lf 963886874261880899) (lf 125905692598437) (lf 125905692598437)) (node (lf 16980123837) (lf 954858784151748654) (lf 16980123837) (lf 16980123837)) (node (lf 827427) (lf 16846323828) (lf 827427) (lf 827427))) (node (node (lf 92919001325701) (lf 3342697) (lf 9076870042139403075640) (lf 92919001325701)) (node (lf 3020251147) (lf 105562780467216) (lf 3020251147) (lf 3020251147)) (node (lf 13356277897) (lf 116553870327862) (lf 13356277897) (lf 13356277897)) (node (lf 128108541542568) (lf 936849887965347896) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 26939175854093) (lf 954852741401444376) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941055115281) (lf 92369580261406) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750412365) (lf 85221278351368) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135041812513980596) (lf 140753461534830) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 87421443301511) (lf 95668450803758) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407757334) (lf 918826688195428392) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1558297154291384394) (lf 1130533258372415502) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3514795) (lf 17181032462) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 17181573200) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 16912769148) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575583) (lf 11677581358) (lf 12953575583) (lf 12953575583)) (node (lf 1990819) (lf 1098968479434702884) (lf 1990819) (lf 1990819))) (node (node (lf 1155085) (lf 3187075) (lf 1153055660864077932) (lf 1155085)) (node (lf 59926403915789) (lf 7822176175558769311768) (lf 59926403915789) (lf 59926403915789)) (node (lf 1908873) (lf 112163071557696) (lf 1908873) (lf 1908873)) (node (lf 139104127590573) (lf 1130531062973005892) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 936828446616682632) (lf 107212987547678) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1089970077883973778) (lf 8264952079822667284510) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14430134419) (lf 1130537656016338952) (lf 14430134419) (lf 14430134419)) (node (lf 16577773782) (lf 114358336749576) (lf 16577773782) (lf 16577773782))) (node (node (lf 1261038683667218440) (lf 1008905283517022260) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 3825639465) (lf 6641611587432091074604) (lf 3825639465) (lf 3825639465)) (node (lf 6510321749) (lf 1130511268542185492) (lf 6510321749) (lf 6510321749)) (node (lf 3457297) (lf 10066722838) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543626759) (lf 3293523) (lf 828752495148138532) (lf 1543626759)) (node (lf 26940786663433) (lf 7526983229984559317008) (lf 26940786663433) (lf 26940786663433)) (node (lf 140750441906360) (lf 7527136372163099492404) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638241445) (lf 1130533259983028262) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835717) (lf 107212584542232) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941189349415) (lf 7084360455804573614104) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 13690847308) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040935654) (lf 1071965573368102982) (lf 16040935654) (lf 16040935654))) (node (node (lf 5704458261) (lf 918841537642201128) (lf 5704458261) (lf 5704458261)) (node (lf 99517816152213) (lf 8265060166213724373022) (lf 99517816152213) (lf 99517816152213)) (node (lf 47834326425623) (lf 882790748511567884) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304224719085) (lf 1153022668803866632) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 156136825651220) (lf 138549404860470) (lf 156136825651220) (lf 156136825651220)) (node (lf 516139) (lf 918828887084285996) (lf 516139) (lf 516139)) (node (lf 1826911) (lf 85222217875478) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 107763145932836) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 548871) (lf 3178801) (lf 13153894448) (lf 548871)) (node (lf 1400995) (lf 13691805772) (lf 1400995) (lf 1400995)) (node (lf 4362575925) (lf 7896161321232462676012) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818512) (lf 2056240) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 9739988966106397196292) (lf 3490145) (lf 1153056755678101542) (lf 9739988966106397196292)) (node (lf 128104447402121) (lf 7895990169053459496976) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670172895966150788) (lf 918839882200645686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 138004547862576) (lf 15638257863) (lf 15638257863))) (node (node (lf 96216999387271) (lf 13087408144) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176664260774) (lf 10201186328) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 52232238784583) (lf 138553498501216) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389566549) (lf 1099005862830047336) (lf 8389566549) (lf 8389566549))) (node (node (lf 30238650343447) (lf 918828892922937388) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508519) (lf 783718699374067752) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761433) (lf 1130494775464869902) (lf 1761433) (lf 1761433)) (node (lf 3162371) (lf 1153051256375050252) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 134153572876356) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 14227767363) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 7527136368864564609070) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 2097403) (lf 1925349) (lf 1925349))) (node (node (lf 11342585993) (lf 3309933) (lf 1153049061109858372) (lf 11342585993)) (node (lf 15772000427) (lf 9664315408) (lf 15772000427) (lf 15772000427)) (node (lf 1908935) (lf 963886874261880886) (lf 1908935) (lf 1908935)) (node (lf 15906726059) (lf 1130533261190987832) (lf 15906726059) (lf 15906726059))) (node (node (lf 44533509398543) (lf 10939990040) (lf 44533509398543) (lf 44533509398543)) (node (lf 11215908654132681343016) (lf 7822194193255813709854) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1513262256791076940) (lf 882790748243132424) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 2023543) (lf 140753998405750) (lf 2023543) (lf 2023543))) (node (node (lf 711652314142883974) (lf 918841538044854318) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 31339772813353) (lf 112161460944936) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810587) (lf 1107970730014720014) (lf 1810587) (lf 1810587)) (node (lf 3211529) (lf 140747018207246) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3227975) (lf 135255768875116) (lf 10000375941)) (node (lf 127005338427527) (lf 6346364587667236257808) (lf 127005338427527) (lf 127005338427527)) (node (lf 11806208975238779568176) (lf 9298113871936450363438) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852597349) (lf 137999849750566) (lf 7852597349) (lf 7852597349))) (node (node (lf 3020038157) (lf 3416479) (lf 3020038157) (lf 3020038157)) (node (lf 95119232770189) (lf 6420241640352802766872) (lf 95119232770189) (lf 95119232770189)) (node (lf 7181279307) (lf 12885540928) (lf 7181279307) (lf 7181279307)) (node (lf 1135037413930598572) (lf 1130534361507938372) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1543675923) (lf 10940039198) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 954849988058726430) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 698136016963354636) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986815033) (lf 17180983304) (lf 7986815033) (lf 7986815033))) (node (node (lf 10268893333) (lf 1135006073083625524) (lf 10268893333) (lf 10268893333)) (node (lf 4362543129) (lf 783720898397323308) (lf 4362543129) (lf 4362543129)) (node (lf 6241820749) (lf 1130517865612050452) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 17181098006) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764917767) (lf 3424597) (lf 140748494602276) (lf 4764917767)) (node (lf 57727112241161) (lf 7084306408210998558736) (lf 57727112241161) (lf 57727112241161)) (node (lf 614467) (lf 105565196386356) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1130537658029604902) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828891648401546) (lf 878294295977984016) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 25841409253391) (lf 864774695634255896) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947084) (lf 123158993305676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040902830) (lf 1107994370387132486) (lf 16040902830) (lf 16040902830))) (node (node (lf 5704687637) (lf 954870334661230632) (lf 5704687637) (lf 5704687637)) (node (lf 101716973625493) (lf 10603839518) (lf 101716973625493) (lf 101716973625493)) (node (lf 12617996332616565440534) (lf 936833944040112140) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9445872513900345131196) (lf 1153052355618258952) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1288081174635470870) (lf 107215269249088) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1548467) (lf 11543167020) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 882790749182656534) (lf 6510338079) (lf 6510338079)) (node (lf 3178789) (lf 129753378816036) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 15838576688) (lf 1204357)) (node (lf 29140078338053) (lf 117653516173379) (lf 29140078338053) (lf 29140078338053)) (node (lf 4094074925) (lf 123156845821996) (lf 4094074925) (lf 4094074925)) (node (lf 141302345490641) (lf 13288824902) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9740061028098951421956) (lf 3195235) (lf 140751447654448) (lf 9740061028098951421956)) (node (lf 128105521160329) (lf 810727102998806544) (lf 128105521160329) (lf 128105521160329)) (node (lf 12027736546106338197510) (lf 12885426230) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911015) (lf 138005084799024) (lf 16040911015) (lf 16040911015))) (node (node (lf 6420178585566483398790) (lf 878294296514854936) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 9298167903037351002136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197556295) (lf 698139315229851656) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727329169461) (lf 140754334580840) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30238650327059) (lf 954857689941966892) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633258007) (lf 7527082322370501181480) (lf 65424633258007) (lf 65424633258007)) (node (lf 1843353) (lf 882790748645785614) (lf 1843353) (lf 1843353)) (node (lf 3227907) (lf 9529851918) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 130855172161606) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 1008923977362178134) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 532543) (lf 105564793733166) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 828752501791981604) (lf 1925351) (lf 1925351))) (node (node (lf 5033271307) (lf 3285391) (lf 1153052359779008582) (lf 5033271307)) (node (lf 26941055131685) (lf 123154966773776) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638077637) (lf 14362001462) (lf 15638077637) (lf 15638077637)) (node (lf 68726792429613) (lf 1107986673805738040) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 44533509398537) (lf 774708756708950046) (lf 44533509398537) (lf 44533509398537)) (node (lf 1466419) (lf 7084333437505344225310) (lf 1466419) (lf 1466419)) (node (lf 14027432081) (lf 936833943771676680) (lf 14027432081) (lf 14027432081)) (node (lf 7986798679) (lf 82472499068936) (lf 7986798679) (lf 7986798679))) (node (node (lf 963857191877664902) (lf 11678277678) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 35737953558553) (lf 11274928168) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826971) (lf 738675560972320788) (lf 1826971) (lf 1826971)) (node (lf 3457291) (lf 9932505108) (lf 3457291) (lf 3457291)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 17181868148) (lf 13221666949)) (node (lf 1035920284480454790) (lf 7084234350616960499728) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1441187619047669808) (lf 138550143057966) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693637) (lf 1130511269750145062) (lf 7315693637) (lf 7315693637))) (node (node (lf 5167751181) (lf 3539325) (lf 5167751181) (lf 5167751181)) (node (lf 130303739076749) (lf 8264916047727113371672) (lf 130303739076749) (lf 130303739076749)) (node (lf 99740291179273090748661770) (lf 116561118134336) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135037413527748780) (lf 1130538759554515012) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14161436819) (lf 774711505823563816) (lf 14161436819) (lf 14161436819)) (node (lf 64325255864341) (lf 1134993975837900830) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544200348022960848916) (lf 10403020812) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 206716105719864) (lf 1153011673687425032) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 12416393365) (lf 116559171977270) (lf 12416393365) (lf 12416393365)) (node (lf 101716973658265) (lf 7084360466799689891884) (lf 101716973658265) (lf 101716973658265)) (node (lf 761933) (lf 1071941933398343700) (lf 761933) (lf 761933)) (node (lf 3375389) (lf 9076545764274534137878) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 1153055656032239652) (lf 11208302727)) (node (lf 31338833158153) (lf 92368640737296) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663171) (lf 112162266251316) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 140754334040102) (lf 7449944167) (lf 7449944167))) (node (node (lf 25840603766799) (lf 783715955024183312) (lf 25840603766799) (lf 25840603766799)) (node (lf 91276186993368266130636814) (lf 1008889885857595416) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912724033677) (lf 1008923970718318670) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986896979) (lf 1130533262801600592) (lf 7986896979) (lf 7986896979))) (node (node (lf 99516071190661) (lf 11275624488) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859460773) (lf 9298167906335885885470) (lf 134702859460773) (lf 134702859460773)) (node (lf 16577716439) (lf 1130533258238197772) (lf 16577716439) (lf 16577716439)) (node (lf 210014640652382) (lf 91268860657676) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 122606218043535) (lf 12885426211) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564851) (lf 7896071249239915102252) (lf 1564851) (lf 1564851)) (node (lf 778319) (lf 936833944711200790) (lf 778319) (lf 778319)) (node (lf 3326245) (lf 17181212708) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 2097200) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 639011) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389107757) (lf 98967723868206) (lf 8389107757) (lf 8389107757)) (node (lf 17248821457) (lf 15570526312) (lf 17248821457) (lf 17248821457))) (node (node (lf 11342520455) (lf 3178857) (lf 140753998102576) (lf 11342520455)) (node (lf 1044936279962468488) (lf 864770297587744784) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1035945575395639430) (lf 963882476215304246) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 882806692436803640) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 783713206245908614) (lf 810737553325326360) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 35737416622121) (lf 756691602441043998) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232104501263) (lf 16845438984) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104664461525) (lf 1099009161364930670) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47832447049751) (lf 11544059948) (lf 47832447049751) (lf 47832447049751)) (node (lf 93694038668630720082395158) (lf 918826688061030440) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761931) (lf 936833944174329870) (lf 761931) (lf 761931)) (node (lf 3350935) (lf 127552879132686) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 129756331606096) (lf 4630618117)) (node (lf 30239724199943) (lf 15033172035) (lf 30239724199943) (lf 30239724199943)) (node (lf 4228243487) (lf 112161863598126) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 1044925283906158628) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3375481) (lf 1153055658985029712) (lf 11476770955)) (node (lf 33538393350181) (lf 8264852997332330070040) (lf 33538393350181) (lf 33538393350181)) (node (lf 15637979273) (lf 918839882334961728) (lf 15637979273) (lf 15637979273)) (node (lf 139104127639757) (lf 1130512371275055172) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 79724190736521) (lf 89620801306654) (lf 79724190736521) (lf 79724190736521)) (node (lf 7717969971) (lf 95668115193886) (lf 7717969971) (lf 7717969971)) (node (lf 102158438002440724053245970) (lf 1062934733338279944) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 135805928259798) (lf 91268592222216) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 31337759301641) (lf 864790095440904244) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655833) (lf 117659019165736) (lf 3825655833) (lf 3825655833)) (node (lf 2056395) (lf 137998641790996) (lf 2056395) (lf 2056395)) (node (lf 3293453) (lf 135249863294996) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1006706695) (lf 3178833) (lf 8560036937906308562980) (lf 1006706695)) (node (lf 31338833174565) (lf 6198817656675055681552) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115624304824) (lf 954862082686631988) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 1130517866820010022) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835723) (lf 3441023) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062952877763674252) (lf 783709903281045528) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1679437) (lf 9298167925027583557696) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 1044943975603830854) (lf 7449927759) (lf 7449927759))) (node (node (lf 3556941843) (lf 92362600939555) (lf 3556941843) (lf 3556941843)) (node (lf 93091568025198314593337364) (lf 8265006123018195828766) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443416725) (lf 85221546786828) (lf 16443416725) (lf 16443416725)) (node (lf 2072701) (lf 828737101985349640) (lf 2072701) (lf 2072701))) (node (node (lf 1269907) (lf 123158389325878) (lf 1269907) (lf 1269907)) (node (lf 105565532782744) (lf 7896017206044386557996) (lf 105565532782744) (lf 105565532782744)) (node (lf 16980386013) (lf 10403102742) (lf 16980386013) (lf 16980386013)) (node (lf 3490077) (lf 1153056754604359702) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3440987) (lf 1107976775717486630) (lf 13355835527)) (node (lf 57728186064937) (lf 7527046280379342618640) (lf 57728186064937) (lf 57728186064937)) (node (lf 11953868503918561476612) (lf 12080234548) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7986864231) (lf 138001863180336) (lf 7986864231) (lf 7986864231))) (node (node (lf 25840603750407) (lf 864780748316999696) (lf 25840603750407) (lf 25840603750407)) (node (lf 91277957943850287122137102) (lf 8265006119719660945432) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886822541) (lf 16912449614) (lf 130305886822541) (lf 130305886822541)) (node (lf 16309182643) (lf 1130537660848177232) (lf 16309182643) (lf 16309182643))) (node (node (lf 954846693886673028) (lf 783720904101576748) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002857885867424759956) (lf 774711498508697640) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577650839) (lf 1130537656284774412) (lf 16577650839) (lf 16577650839)) (node (lf 1720439936224313406) (lf 114358605185036) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 999903581552459918) (lf 112161125417036) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1466539) (lf 7822338316140471222316) (lf 1466539) (lf 1466539)) (node (lf 15101321375) (lf 1130534358420930582) (lf 15101321375) (lf 15101321375)) (node (lf 3309863) (lf 108862791794726) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3359023) (lf 135251071254566) (lf 90117)) (node (lf 417827) (lf 1008918479804039244) (lf 417827) (lf 417827)) (node (lf 2056347) (lf 963864884029276204) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348688) (lf 11141341222) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1122313) (lf 3408225) (lf 9076870032243798425638) (lf 1122313)) (node (lf 128104447402149) (lf 7527055287578597376016) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758931077) (lf 123157382692916) (lf 13758931077) (lf 13758931077)) (node (lf 6912794663) (lf 127553751547952) (lf 6912794663) (lf 6912794663))) (node (node (lf 87420906365067) (lf 1008913528579162128) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384938639) (lf 9298077831044803428376) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 123159664394326) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852679221) (lf 1130533264412213352) (lf 7852679221) (lf 7852679221))) (node (node (lf 1237015) (lf 94568939175980) (lf 1237015) (lf 1237015)) (node (lf 65424767508531) (lf 94569274638376) (lf 65424767508531) (lf 65424767508531)) (node (lf 14430150809) (lf 10403037198) (lf 14430150809) (lf 14430150809)) (node (lf 141304157438144) (lf 1098955282677366796) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1597579) (lf 3359035) (lf 17181376568) (lf 1597579)) (node (lf 99517145063557) (lf 1008922877850550356) (lf 99517145063557) (lf 99517145063557)) (node (lf 12685058221) (lf 963865983540707374) (lf 12685058221) (lf 12685058221)) (node (lf 843843) (lf 16510050422) (lf 843843) (lf 843843))) (node (node (lf 11342520453) (lf 3178861) (lf 9076689904751377694788) (lf 11342520453)) (node (lf 7181017131) (lf 918813494055895056) (lf 7181017131) (lf 7181017131)) (node (lf 1712327) (lf 117653516173366) (lf 1712327) (lf 1712327)) (node (lf 7449976939) (lf 1130517868027969592) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898509) (lf 963853888912908312) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416605713) (lf 6641602572536254922782) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523155985) (lf 137997836484616) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135041812513849524) (lf 1108019659154571380) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118208171548823) (lf 107214061092910) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730988573316399126) (lf 7822338313941447966760) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827037) (lf 1071941932995690510) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 6125057700878335901710) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 135255500439656) (lf 10000343173)) (node (lf 96218610196615) (lf 16912449603) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819226783) (lf 7896161322331974303790) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 1130537657895387172) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1140957195) (lf 3219847) (lf 1153055660998295662) (lf 1140957195)) (node (lf 90671650296583557193433100) (lf 8264898033328603856920) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044949476048404616) (lf 954868679756595264) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 130307497500845) (lf 1062957274601717828) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114358941237388) (lf 954852741804097566) (lf 114358941237388) (lf 114358941237388)) (node (lf 1482805) (lf 98966650126366) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 1107970729612066824) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 135805928259798) (lf 127552476479496) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1261038683667202056) (lf 1008913530995081268) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 3825639449) (lf 783720896786710572) (lf 3825639449) (lf 3825639449)) (node (lf 6510321741) (lf 891797948303196180) (lf 6510321741) (lf 6510321741)) (node (lf 3522833) (lf 101165136543766) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617368583) (lf 3342675) (lf 1044925280483147812) (lf 2617368583)) (node (lf 57727649128487) (lf 86871082516496) (lf 57727649128487) (lf 57727649128487)) (node (lf 1597507) (lf 864790089736650804) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 1071947981182058534) (lf 16443613413) (lf 16443613413))) (node (node (lf 774698310208405636) (lf 112163272884259) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189316623) (lf 7527082313574408159256) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162573) (lf 8265096220299510841420) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407344877742) (lf 1130534361642156102) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801155093) (lf 92369916117032) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573477) (lf 112160789856286) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426781003799) (lf 1130511268005314572) (lf 65426781003799) (lf 65426781003799)) (node (lf 141304224719037) (lf 1153029265873731592) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 156136825651212) (lf 138551552344118) (lf 156136825651212) (lf 156136825651212)) (node (lf 417835) (lf 94563234922540) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 137998776008726) (lf 6510338135) (lf 6510338135)) (node (lf 3473695) (lf 108862657576996) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 13288128560) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 1135019269370642508) (lf 1466531) (lf 1466531)) (node (lf 4362575917) (lf 8265096202707324796972) (lf 4362575917) (lf 4362575917)) (node (lf 193520556802128) (lf 12349300792) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 9740061023700435124228) (lf 3514795) (lf 1044936275599491120) (lf 9740061023700435124228)) (node (lf 101716168319113) (lf 95667175669776) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630279) (lf 105558351282230) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 130852286480432) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938927759) (lf 1134996725959720976) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071952929991475342) (lf 116558433779736) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028331806791) (lf 698134917183275016) (lf 61028331806791) (lf 61028331806791)) (node (lf 8389566517) (lf 1130537662458789992) (lf 8389566517) (lf 8389566517))) (node (node (lf 47830836387863) (lf 918841537910636588) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508503) (lf 7895990182247599030312) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843413) (lf 85221681004558) (lf 1843413) (lf 1843413)) (node (lf 3187075) (lf 675618012652552206) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3522875) (lf 135253084520516) (lf 1089541)) (node (lf 8412526040113757855906) (lf 14228676692) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592311) (lf 864786791201767470) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 747687708499165220) (lf 1990885) (lf 1990885))) (node (node (lf 11342651529) (lf 3342701) (lf 1153051260133146692) (lf 11342651529)) (node (lf 11745452171) (lf 116557896908816) (lf 11745452171) (lf 11745452171)) (node (lf 1630345) (lf 1008922871206674486) (lf 1630345) (lf 1630345)) (node (lf 9224444023324234301610) (lf 1071957876786708536) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175837705) (lf 1134996726496591896) (lf 26939175837705) (lf 26939175837705)) (node (lf 11215841098488869093392) (lf 8264916051025648255006) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396644407632502292496) (lf 1130511267736879112) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974963) (lf 140754334695542) (lf 974963) (lf 974963))) (node (node (lf 7895918115861830975622) (lf 95668451000366) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772813337) (lf 9298077839840896450600) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827027) (lf 698140415546802196) (lf 1827027) (lf 1827027)) (node (lf 3227913) (lf 1153022669206519822) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 135255903092846) (lf 11074117765)) (node (lf 783718705347707014) (lf 6420151563962208682000) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 11806208975238779568176) (lf 117659421818926) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258181) (lf 828753601303609382) (lf 7047258181) (lf 7047258181))) (node (node (lf 5167521805) (lf 3441021) (lf 5167521805) (lf 5167521805)) (node (lf 130303739125925) (lf 774702702415675416) (lf 130303739125925) (lf 130303739125925)) (node (lf 5167996939) (lf 1135012667535769664) (lf 5167996939) (lf 5167996939)) (node (lf 1067481769849749676) (lf 1098986071620747332) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10134659219) (lf 10603749406) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412517) (lf 963857187447685150) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158293) (lf 698139315498287116) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852597305) (lf 738665108900970504) (lf 7852597305) (lf 7852597305))) (node (node (lf 101715094462601) (lf 105564055535670) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825541145) (lf 8264925065921484406828) (lf 3825541145) (lf 3825541145)) (node (lf 8389369941) (lf 1044920335634071572) (lf 8389369941) (lf 8389369941)) (node (lf 3408153) (lf 9076536757075279380502) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4765048839) (lf 3539285) (lf 8560118002699601379364) (lf 4765048839)) (node (lf 31339370061861) (lf 7527028265980833103888) (lf 31339370061861) (lf 31339370061861)) (node (lf 680003) (lf 918833285265195060) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 1107976778201088038) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828891447050372) (lf 774708755769425936) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61026049810471) (lf 918817891968008216) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323595) (lf 963886874261880910) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407344877742) (lf 1130538759688732742) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 83418980840614172431630340) (lf 963862690173468712) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 116558836432926) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856248672278) (lf 1044920335097200652) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445872513900345000124) (lf 1153056753664835592) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1288081174635470862) (lf 1008911880586788928) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1548459) (lf 7527136367765052981292) (lf 1548459) (lf 1548459)) (node (lf 6376054863) (lf 1130511268676403222) (lf 6376054863) (lf 6376054863)) (node (lf 3195173) (lf 130852890460196) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 15972810800) (lf 1335429)) (node (lf 55528894341157) (lf 117660831105102) (lf 55528894341157) (lf 55528894341157)) (node (lf 499765) (lf 9298167914032467279916) (lf 499765) (lf 499765)) (node (lf 15101305041) (lf 16845946950) (lf 15101305041) (lf 15101305041))) (node (node (lf 84122371432583) (lf 3228003) (lf 1108016358136594480) (lf 84122371432583)) (node (lf 828755251310133384) (lf 7822230214356251344912) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12027736550504384708614) (lf 1135012667535654966) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 135250333057072) (lf 16577781959) (lf 16577781959))) (node (node (lf 711647915559436422) (lf 774708756306296856) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 26941189365801) (lf 138548666662936) (lf 26941189365801) (lf 26941189365801)) (node (lf 43435743043599) (lf 1130484879457419272) (lf 43435743043599) (lf 43435743043599)) (node (lf 64328208916533) (lf 1071986464089030764) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 47830836371475) (lf 963877534184423468) (lf 47830836371475) (lf 47830836371475)) (node (lf 34638307581975) (lf 8264952085320225423400) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159665344664) (lf 1130511268139532302) (lf 123159665344664) (lf 123159665344664)) (node (lf 3260675) (lf 107761669537806) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 135253218738246) (lf 4630585349)) (node (lf 1368103) (lf 1135024766928781398) (lf 1368103) (lf 1368103)) (node (lf 4228309039) (lf 9298023799943902789678) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 882795697320525860) (lf 1990887) (lf 1990887))) (node (node (lf 5033287691) (lf 3309935) (lf 1153055658313941062) (lf 5033287691)) (node (lf 26941055131661) (lf 138548129792016) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027366537) (lf 15033172022) (lf 14027366537) (lf 14027366537)) (node (lf 68726792233005) (lf 1130538758749208632) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10035244958226898321416) (lf 878296495940796446) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3691421747) (lf 783713201815928862) (lf 3691421747) (lf 3691421747)) (node (lf 15101206673) (lf 1130517864806744072) (lf 15101206673) (lf 15101206673)) (node (lf 7986667575) (lf 6124994647185017716744) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 13087653934) (lf 1253401) (lf 1253401)) (node (lf 4362543159) (lf 8265096200508301541416) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 747682760227078164) (lf 1728715) (lf 1728715)) (node (lf 3490059) (lf 101165002326036) (lf 3490059) (lf 3490059)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 17181884534) (lf 13221798021)) (node (lf 1035923583015338118) (lf 7822104113566684741648) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1441187618913452080) (lf 864790088797044788) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315693605) (lf 891803996086911014) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846771849111306380) (lf 94568200896536) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772262603) (lf 8265105220901695832128) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 140754334285892) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 878296496611885096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 7527136360068471586846) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262509879316) (lf 738675560435449868) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2072827) (lf 747672308155727880) (lf 2072827) (lf 2072827))) (node (node (lf 12416393353) (lf 117658683621430) (lf 12416393353) (lf 12416393353)) (node (lf 106115288604825) (lf 7527082324569524437036) (lf 106115288604825) (lf 106115288604825)) (node (lf 1024093) (lf 1130534358286712852) (lf 1024093) (lf 1024093)) (node (lf 3391773) (lf 828744798566744086) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3490135) (lf 828753594659766310) (lf 13355786375)) (node (lf 57728185999397) (lf 9297915697060171284496) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728707) (lf 954862082686828596) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 101165472088112) (lf 7986815079) (lf 7986815079))) (node (node (lf 43432789811215) (lf 810737552788455440) (lf 43432789811215) (lf 43432789811215)) (node (lf 91277957943850287122169894) (lf 10200989720) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960662733) (lf 14362001486) (lf 130306960662733) (lf 130306960662733)) (node (lf 16577896691) (lf 1071971070926241872) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136316053) (lf 13087604776) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322458773) (lf 138549069316126) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967038103) (lf 1071941932861472780) (lf 14967038103) (lf 14967038103)) (node (lf 210014640652350) (lf 9395634188) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 855771350710796430) (lf 12886237248) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564843) (lf 8265006130714777223212) (lf 1564843) (lf 1564843)) (node (lf 6375989279) (lf 1044920335768289302) (lf 6375989279) (lf 6375989279)) (node (lf 3162407) (lf 11140464678) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 114361557975096) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 1335374) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1024061) (lf 864786790262161454) (lf 1024061) (lf 1024061)) (node (lf 1153045214564942032) (lf 16846225512) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 84122371432581) (lf 3211625) (lf 8781532985775163473976) (lf 84122371432581)) (node (lf 1044936279962452104) (lf 918813493921497104) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14027382981) (lf 1008918473160097846) (lf 14027382981) (lf 14027382981)) (node (lf 1908841) (lf 1130511270958104632) (lf 1908841) (lf 1908841))) (node (node (lf 783713206178758790) (lf 89620398653464) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 26941189333009) (lf 7084306415907579953182) (lf 26941189333009) (lf 26941189333009)) (node (lf 61028197523471) (lf 738675560167014408) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664461493) (lf 1130537662861443182) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 84023517546404981246148614) (lf 13087637548) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 954855485616865320) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778323) (lf 1044920335231418382) (lf 778323) (lf 778323)) (node (lf 3416479) (lf 129751902421006) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 130855843250256) (lf 2483200005)) (node (lf 56628540203047) (lf 15033983072) (lf 56628540203047) (lf 56628540203047)) (node (lf 516143) (lf 954858784151945262) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 1130531060825522212) (lf 1925315) (lf 1925315))) (node (node (lf 11476787339) (lf 3408249) (lf 1153056758496673872) (lf 11476787339)) (node (lf 26941055082509) (lf 86871619387416) (lf 26941055082509) (lf 26941055082509)) (node (lf 1908945) (lf 7822338327135587500096) (lf 1908945) (lf 1908945)) (node (lf 139104127639725) (lf 936856485035114564) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114908697059469) (lf 864780749256523806) (lf 114908697059469) (lf 114908697059469)) (node (lf 12148170899) (lf 810734797969588254) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 1130533257969762312) (lf 14430150867) (lf 14430150867)) (node (lf 16577872102) (lf 9127198728) (lf 16577872102) (lf 16577872102))) (node (node (lf 31337759285257) (lf 918841538447507508) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542185) (lf 123156577386536) (lf 35737953542185) (lf 35737953542185)) (node (lf 1663131) (lf 828747553519894548) (lf 1663131) (lf 1663131)) (node (lf 3162383) (lf 17181081620) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543577607) (lf 3211601) (lf 9002758795676143108132) (lf 1543577607)) (node (lf 22542605918217) (lf 6346391609265000529936) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231151800) (lf 963869282075590708) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 1044926383417786406) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743109) (lf 3473791) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709974640019669132) (lf 8264925054926368129048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921925) (lf 138551351017536) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927727) (lf 1130531063107223622) (lf 7449927727) (lf 7449927727))) (node (node (lf 5704425491) (lf 92369915920424) (lf 5704425491) (lf 5704425491)) (node (lf 101716973740197) (lf 105563719991326) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470204565) (lf 137998104920076) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711436585662906428) (lf 1044909887320358920) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1269899) (lf 442403) (lf 1269899) (lf 1269899)) (node (lf 516157) (lf 8264952087519248678956) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 738675561106538518) (lf 14832804045) (lf 14832804045)) (node (lf 3522845) (lf 91270471270436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3473755) (lf 140748628820006) (lf 11208417415)) (node (lf 57727649128457) (lf 774698305979777040) (lf 57727649128457) (lf 57727649128457)) (node (lf 11953940561512599404548) (lf 8265096207105371308084) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927751) (lf 108862053597232) (lf 7449927751) (lf 7449927751))) (node (node (lf 43432789794823) (lf 918813493921341456) (lf 43432789794823) (lf 43432789794823)) (node (lf 96218744414351) (lf 105563317338136) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132676) (lf 117661971955796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224480056519836713138) (lf 1107999867945271376) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087250813074) (lf 878297596391964716) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9002839869819446395028) (lf 7527046293573482151976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 1107970729880502284) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224555201) (lf 129751768203276) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8191210140077751713934) (lf 112163272900684) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1466523) (lf 7896125292435443646508) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 1098963531296833558) (lf 14967038111) (lf 14967038111)) (node (lf 3326247) (lf 114360350015526) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 286725) (lf 3408175) (lf 17181229094) (lf 286725)) (node (lf 1351843) (lf 13690830883) (lf 1351843) (lf 1351843)) (node (lf 9224227824150015983770) (lf 1008900880974069804) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556818524) (lf 16845684774) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 22541666230281) (lf 3440993) (lf 1153052357631524902) (lf 22541666230281)) (node (lf 101716168335497) (lf 783705505234534416) (lf 101716168335497) (lf 101716168335497)) (node (lf 14295801989) (lf 9298167918430513791028) (lf 14295801989) (lf 14295801989)) (node (lf 16040927463) (lf 138004279394352) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387275) (lf 9663963152) (lf 96216999387275) (lf 96216999387275)) (node (lf 131404458745999) (lf 963853888912998424) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898083468) (lf 9298167937122211463254) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727329415253) (lf 1071984265065775208) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 17044108140563) (lf 864785697394393132) (lf 17044108140563) (lf 17044108140563)) (node (lf 34638441930791) (lf 9297933724652820332584) (lf 34638441930791) (lf 34638441930791)) (node (lf 1843415) (lf 738675560569667598) (lf 1843415) (lf 1843415)) (node (lf 17248813248) (lf 8781478918390379118604) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1335443) (lf 3391803) (lf 114362363281476) (lf 1335443)) (node (lf 99517413499013) (lf 14227767331) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091061) (lf 1008901980485500974) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 16846340214) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92919001391241) (lf 3195245) (lf 1153030369411907652) (lf 92919001391241)) (node (lf 11745468587) (lf 7822338300747308433424) (lf 11745468587) (lf 11745468587)) (node (lf 15638077639) (lf 123151745400886) (lf 15638077639) (lf 15638077639)) (node (lf 7449960523) (lf 1044936279022436408) (lf 7449960523) (lf 7449960523))) (node (node (lf 26939175854089) (lf 1008895936929988632) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416572945) (lf 7527046288075924013086) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750412305) (lf 828747552714588168) (lf 53331750412305) (lf 53331750412305)) (node (lf 1103514964915290292) (lf 1130538762775740532) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171532435) (lf 864786790262095907) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515577) (lf 7896125290236420390952) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 1130534357884059662) (lf 1810635) (lf 1810635)) (node (lf 3383707) (lf 747675606690611214) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 3162439) (lf 17181769832) (lf 11074084997)) (node (lf 127005338443943) (lf 16913031292) (lf 127005338443943) (lf 127005338443943)) (node (lf 105565935485086) (lf 8265096203806836424750) (lf 105565935485086) (lf 105565935485086)) (node (lf 1876069) (lf 1107975678689460260) (lf 1876069) (lf 1876069))) (node (node (lf 3020005387) (lf 3375485) (lf 1153056760509939822) (lf 3020005387)) (node (lf 90673421238059478307651620) (lf 92369177608216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 963875879145553984) (lf 1663051) (lf 1663051)) (node (lf 139104127393965) (lf 1130533261996294212) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114358941237384) (lf 963859941058854942) (lf 114358941237384) (lf 114358941237384)) (node (lf 31339638579221) (lf 864777994169139230) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 1130538755527983112) (lf 1744981) (lf 1744981)) (node (lf 7986913385) (lf 130851011411976) (lf 7986913385) (lf 7986913385))) (node (node (lf 84122774184073) (lf 12080021539) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953443865) (lf 7084333445201925619756) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389402717) (lf 1130512368053829652) (lf 8389402717) (lf 8389402717)) (node (lf 3277077) (lf 114359276273686) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764852231) (lf 3375445) (lf 1098968476816900132) (lf 4764852231)) (node (lf 31338833174537) (lf 6346436645261274316816) (lf 31338833174537) (lf 31338833174537)) (node (lf 565315) (lf 7896071253637961613364) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1130534359494672422) (lf 15906676933) (lf 15906676933))) (node (node (lf 918813498284261508) (lf 734170311808974864) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 61026184060967) (lf 7896017195049270280216) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 9298113888429124780108) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877742) (lf 1098987171132375110) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3556941829) (lf 107213658636328) (lf 3556941829) (lf 3556941829)) (node (lf 103916265447589) (lf 954849988058923038) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 891797947766325260) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304224653533) (lf 1153035862943596552) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1279072875734794252) (lf 105558351282211) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1414164371881738282) (lf 954857684640120876) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6510338127) (lf 828747553654112278) (lf 6510338127) (lf 6510338127)) (node (lf 3490079) (lf 114360215797796) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 13959299120) (lf 1106053)) (node (lf 1351717) (lf 116561319460942) (lf 1351717) (lf 1351717)) (node (lf 532541) (lf 116559775957036) (lf 532541) (lf 532541)) (node (lf 15101321425) (lf 13154607172) (lf 15101321425) (lf 15101321425))) (node (node (lf 9740061028098481635332) (lf 3539297) (lf 1071957873766367280) (lf 9740061028098481635332)) (node (lf 128105521160357) (lf 810727101388193808) (lf 128105521160357) (lf 128105521160357)) (node (lf 47834057990151) (lf 954868679756480566) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577847527) (lf 138004682096688) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911371) (lf 734173610880778264) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664260750) (lf 117657945423896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523106831) (lf 1130480481410842632) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852564533) (lf 1108013062084804712) (lf 7852564533) (lf 7852564533))) (node (node (lf 47830433718279) (lf 94568939372588) (lf 47830433718279) (lf 47830433718279)) (node (lf 30239992635415) (lf 8264925063722461151272) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101239449) (lf 137998239137806) (lf 15101239449) (lf 15101239449)) (node (lf 3195139) (lf 90169483231246) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3350935) (lf 17181474884) (lf 872488965)) (node (lf 8412490009117514285188) (lf 1135023665269669972) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592303) (lf 7822284274044454305838) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 90170355744804) (lf 1876163) (lf 1876163))) (node (node (lf 6198790635083801870468) (lf 3162479) (lf 1153052359644790852) (lf 6198790635083801870468)) (node (lf 15772016811) (lf 9298113855443775946768) (lf 15772016811) (lf 15772016811)) (node (lf 15637995657) (lf 14227767350) (lf 15637995657) (lf 15637995657)) (node (lf 1941613) (lf 1130534360702631992) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 756694358199435294) (lf 44531361882121) (lf 44531361882121)) (node (lf 11215908654132681342992) (lf 94568603549726) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1513254010252525584) (lf 891797947497889800) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 974935) (lf 76974940848136) (lf 974935) (lf 974935))) (node (node (lf 963857191877664914) (lf 954858789453594670) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 3825655861) (lf 963862685006020648) (lf 3825655861) (lf 3825655861)) (node (lf 1827019) (lf 1130485979774369812) (lf 1827019) (lf 1827019)) (node (lf 3293449) (lf 1153056754067488782) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 17181818990) (lf 13221601413)) (node (lf 1035923583082487970) (lf 6641512492847125954576) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1441187619047702584) (lf 123156980039726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 1130504672680280102) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217707533) (lf 3473789) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125901) (lf 7084324427007554584600) (lf 130303739125901) (lf 130303739125901)) (node (lf 7181295691) (lf 7896161332227578953792) (lf 7181295691) (lf 7181295691)) (node (lf 1135037413930401964) (lf 1130537660042870852) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12013723795) (lf 1134996726899245086) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 1008893184392478750) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 1130484879725854732) (lf 64327135043605) (lf 64327135043605)) (node (lf 206716105818216) (lf 9002749773083725561864) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 12416393367) (lf 112161125400630) (lf 12416393367) (lf 12416393367)) (node (lf 106115288703145) (lf 95669054717996) (lf 106115288703145) (lf 106115288703145)) (node (lf 761941) (lf 1130531059751780372) (lf 761941) (lf 761941)) (node (lf 3424537) (lf 747680004737122326) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9076626836764408348708) (lf 9597689991)) (node (lf 26940786647049) (lf 756683907470262288) (lf 26940786647049) (lf 26940786647049)) (node (lf 1614019) (lf 7822338320538517733428) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1130538757541249062) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828891648401540) (lf 774698305241579536) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637770711055) (lf 83568118644760) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886871749) (lf 14227767374) (lf 130305886871749) (lf 130305886871749)) (node (lf 1990771) (lf 1044949473161969744) (lf 1990771) (lf 1990771))) (node (node (lf 99516071190675) (lf 963877533915988008) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025301) (lf 117658348077086) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856248573974) (lf 1130531059214909452) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445872513899808129212) (lf 78074720927756) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10551960982613777367054) (lf 1008911876090257472) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1548443) (lf 864785691690139692) (lf 1548443) (lf 1548443)) (node (lf 778327) (lf 891797948437413910) (lf 778327) (lf 778327)) (node (lf 3227941) (lf 134151425392676) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 16375513136) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 123156241842254) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8389107765) (lf 138550008840236) (lf 8389107765) (lf 8389107765)) (node (lf 17248821469) (lf 13959913552) (lf 17248821469) (lf 17248821469))) (node (node (lf 92918464454791) (lf 3309923) (lf 140753461166128) (lf 92918464454791)) (node (lf 1044936279962468516) (lf 98965710602256) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15503909063) (lf 112155421147190) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 138005219033136) (lf 16577781927) (lf 16577781927))) (node (node (lf 783705509597364358) (lf 878296495538143256) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737416622125) (lf 6346436652957855711262) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028197556239) (lf 698140414741495816) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104664576213) (lf 1130534364192292972) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47832446984211) (lf 1008900885470511148) (lf 47832446984211) (lf 47832446984211)) (node (lf 65425170161703) (lf 98967321215016) (lf 65425170161703) (lf 65425170161703)) (node (lf 778333) (lf 891797947900542990) (lf 778333) (lf 778333)) (node (lf 3293443) (lf 108861181181966) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 17181491270) (lf 1409392645)) (node (lf 30239724216359) (lf 15033172003) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309023) (lf 918829986730311726) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 891802896575283236) (lf 1892547) (lf 1892547))) (node (node (lf 9814001136676590682123) (lf 3482023) (lf 1153056757825585222) (lf 9814001136676590682123)) (node (lf 24741897609229) (lf 711652307632373784) (lf 24741897609229) (lf 24741897609229)) (node (lf 1908933) (lf 1135030259721961526) (lf 1908933) (lf 1908933)) (node (lf 13429788191944845590604) (lf 140754334187576) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10035389090457605750792) (lf 783715955963707422) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7717953587) (lf 7822203200455068467230) (lf 7717953587) (lf 7717953587)) (node (lf 123159329734800) (lf 1044920334828765192) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986798679) (lf 7305586267904576503816) (lf 7986798679) (lf 7986798679))) (node (node (lf 13745439023113) (lf 1135002774548742190) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772715033) (lf 116559507521576) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056403) (lf 1130494775867523092) (lf 2056403) (lf 2056403)) (node (lf 3195149) (lf 129752305074196) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7231862348606289805445) (lf 3359055) (lf 747687701318516772) (lf 7231862348606289805445)) (node (lf 1384489) (lf 83572547584016) (lf 1384489) (lf 1384489)) (node (lf 141300197744825) (lf 918833285130797108) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564549) (lf 1130512369261789222) (lf 7852564549) (lf 7852564549))) (node (node (lf 95117487743115) (lf 3383707) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062952877763674276) (lf 9297933715856727310360) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980235) (lf 117660629778496) (lf 13758980235) (lf 13758980235)) (node (lf 7449960527) (lf 936857584546742342) (lf 7449960527) (lf 7449960527))) (node (node (lf 1220629) (lf 783718705078321192) (lf 1220629) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 864777995108745246) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443416773) (lf 747682759690207244) (lf 16443416773) (lf 16443416773)) (node (lf 2056435) (lf 7305658325498614562824) (lf 2056435) (lf 2056435))) (node (node (lf 828746454143238280) (lf 117660831105078) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105565532881048) (lf 810742496161595436) (lf 105565532881048) (lf 105565532881048)) (node (lf 15101305045) (lf 1130537656821645332) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 1107967979624464406) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134610055) (lf 3359067) (lf 1044926379994775590) (lf 10134610055)) (node (lf 57727112224777) (lf 6641602564839673528336) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613893) (lf 963869282075787316) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 138001057775664) (lf 7047274567) (lf 7047274567))) (node (node (lf 43433863553039) (lf 89619861782544) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957880799342247591950) (lf 1134990677303017496) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306155323533) (lf 15033172046) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662515) (lf 1130534362313244752) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283269) (lf 1134999476013858856) (lf 117110136283269) (lf 117110136283269)) (node (lf 6936804533563976614036) (lf 6420241649148895789096) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16577650887) (lf 1130534357749841932) (lf 16577650887) (lf 16577650887)) (node (lf 210014640521278) (lf 101164465455116) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 999886538786652302) (lf 12885450816) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564827) (lf 105564659515436) (lf 1564827) (lf 1564827)) (node (lf 778271) (lf 1130531059885998102) (lf 778271) (lf 778271)) (node (lf 3211559) (lf 101166210285606) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 127555697705016) (lf 1597575)) (node (lf 99517413531813) (lf 1597518) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559221) (lf 918829986595913774) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 15838961772) (lf 843877) (lf 843877))) (node (node (lf 92918464454789) (lf 3228009) (lf 1153035866164822072) (lf 92918464454789)) (node (lf 1400875) (lf 9664118800) (lf 1400875) (lf 1400875)) (node (lf 1630405) (lf 13690830902) (lf 1630405) (lf 1630405)) (node (lf 1621353597059760168) (lf 891813891691561016) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1187857) (lf 918841536568459288) (lf 1187857) (lf 1187857)) (node (lf 35737416622097) (lf 7822176178857304195102) (lf 35737416622097) (lf 35737416622097)) (node (lf 100949364644900102929465358) (lf 747682759421771784) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664330421) (lf 1108016360619688046) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 87421443301523) (lf 1135001675037114412) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407855638) (lf 1008898681950617640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778315) (lf 1130531059349127182) (lf 778315) (lf 778315)) (node (lf 3449251) (lf 130851414065166) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 134154378182736) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 1135030262339436640) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 516127) (lf 963865983540903982) (lf 516127) (lf 516127)) (node (lf 1925283) (lf 1062939682415673380) (lf 1925283) (lf 1925283))) (node (node (lf 13624270987) (lf 3424633) (lf 1153052362060709992) (lf 13624270987)) (node (lf 59926672416805) (lf 7084306412609045069848) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712265) (lf 7896125303430559924288) (lf 1712265) (lf 1712265)) (node (lf 130307900154029) (lf 1130517868833275972) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697059465) (lf 918823944785068062) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308936883) (lf 7084360459103108497438) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 1071941932593037320) (lf 14295916691) (lf 14295916691)) (node (lf 16577872086) (lf 101164197019656) (lf 16577872086) (lf 16577872086))) (node (node (lf 1261021641035644936) (lf 954862087988478004) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35737953542169) (lf 9298167911833444024360) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956932425629850) (lf 1130504671472320532) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244303) (lf 1153035863748902932) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617319431) (lf 3244369) (lf 9076545771971115532324) (lf 2617319431)) (node (lf 57727112241189) (lf 6420178585559972954128) (lf 57727112241189) (lf 57727112241189)) (node (lf 140750441922748) (lf 1008905279020384308) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443580645) (lf 1130531060959739942) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787525) (lf 3506559) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062952877763625100) (lf 95667712540696) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 42336231399437) (lf 954875276826361932) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 1062958374113345606) (lf 7449731119) (lf 7449731119))) (node (node (lf 1677893637) (lf 864783498371137576) (lf 1677893637) (lf 1677893637)) (node (lf 101716973740181) (lf 9298023791147809767454) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002017000365523092) (lf 828747552983023628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711436585126035516) (lf 1098953083654111240) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 156134677839884) (lf 1335350) (lf 156134677839884) (lf 156134677839884)) (node (lf 499763) (lf 98967589650476) (lf 499763) (lf 499763)) (node (lf 16980353237) (lf 747682760361295894) (lf 16980353237) (lf 16980353237)) (node (lf 3359007) (lf 11006246948) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3539291) (lf 8560118003799113007142) (lf 13355901063)) (node (lf 57728185999369) (lf 94567664025616) (lf 57728185999369) (lf 57728185999369)) (node (lf 11953940565910645915652) (lf 116560312827956) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927719) (lf 138001997414448) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863667727) (lf 918841536031588368) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384971431) (lf 918817892102406168) (lf 131403384971431) (lf 131403384971431)) (node (lf 8117504253868195217548) (lf 9298122900026426048596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007157) (lf 1130538760359821392) (lf 2007157) (lf 2007157))) (node (node (lf 7822230218758660702340) (lf 810742494416699427) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857884217955877012) (lf 774711500119310376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 1130538755796418572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249042656) (lf 135249326424076) (lf 17249042656) (lf 17249042656))) (node (node (lf 303139) (lf 954875284275494988) (lf 303139) (lf 303139)) (node (lf 2056371) (lf 8265060173910305767468) (lf 2056371) (lf 2056371)) (node (lf 123160269340830) (lf 1107970730551590934) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375405) (lf 127554489745446) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 90119) (lf 3457327) (lf 12348489776) (lf 90119)) (node (lf 1368227) (lf 13691543628) (lf 1368227) (lf 1368227)) (node (lf 1548349) (lf 11543363628) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348688) (lf 1269808) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 79790579942186610048679940) (lf 3473761) (lf 1153055656166457382) (lf 79790579942186610048679940)) (node (lf 128105521160359) (lf 7822203192758487072784) (lf 128105521160359) (lf 128105521160359)) (node (lf 117111747289221) (lf 138550545711156) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 129752774836272) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365063) (lf 10939924496) (lf 87420906365063) (lf 87420906365063)) (node (lf 855780147877691534) (lf 1008889885857792024) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523139655) (lf 138552827412566) (lf 44535523139655) (lf 44535523139655)) (node (lf 64329148440629) (lf 1130534363923857512) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 30238247673875) (lf 918828887084204067) (lf 30238247673875) (lf 30238247673875)) (node (lf 31339772698647) (lf 783718697763455016) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101255833) (lf 747682759824424974) (lf 15101255833) (lf 15101255833)) (node (lf 141304157438144) (lf 1153035863212032012) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1597587) (lf 3473723) (lf 129755526299716) (lf 1597587)) (node (lf 125906229502117) (lf 14228414548) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091053) (lf 11677384750) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 2097307) (lf 1892581) (lf 1892581))) (node (node (lf 10268844169) (lf 3244397) (lf 1153035866970128452) (lf 10268844169)) (node (lf 11611234443) (lf 112159850332176) (lf 11611234443) (lf 11611234443)) (node (lf 14027382921) (lf 639030) (lf 14027382921) (lf 14027382921)) (node (lf 16040960235) (lf 1130531062167699512) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 1008913529116033048) (lf 44531361898505) (lf 44531361898505)) (node (lf 91880723694654925561987088) (lf 774706002561171486) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750395921) (lf 1130504670667014152) (lf 53331750395921) (lf 53331750395921)) (node (lf 1135041811574325428) (lf 140754334679156) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118208171532423) (lf 918829992434565166) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558581) (lf 8265060171711282511912) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056413) (lf 1098963530759962638) (lf 2056413) (lf 2056413)) (node (lf 3178761) (lf 1107963581577953294) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3211591) (lf 134156257230956) (lf 13221568645)) (node (lf 127004935774343) (lf 6198790635077291409424) (lf 127004935774343) (lf 127004935774343)) (node (lf 1581121) (lf 116559910174766) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 91269867372582) (lf 7315726437) (lf 7315726437))) (node (node (lf 5167489035) (lf 3391869) (lf 5167489035) (lf 5167489035)) (node (lf 90673421238059478307651596) (lf 9297915701458217795608) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302231115) (lf 1008911876090347584) (lf 5302231115) (lf 5302231115)) (node (lf 1135037413930598604) (lf 1071964473856475204) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 114358941221000) (lf 1008895937332641822) (lf 114358941221000) (lf 114358941221000)) (node (lf 64325255864371) (lf 918821190502891550) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158341) (lf 140754333794312) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986913337) (lf 135249057988616) (lf 7986913337) (lf 7986913337))) (node (node (lf 101715094462613) (lf 12080930868) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543145) (lf 7527055302971760164908) (lf 4362543145) (lf 4362543145)) (node (lf 794717) (lf 936833944576983060) (lf 794717) (lf 794717)) (node (lf 3211543) (lf 135249997512726) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2617434119) (lf 3391829) (lf 1107975676205858852) (lf 2617434119)) (node (lf 57728185999399) (lf 6420223621556246741008) (lf 57728185999399) (lf 57728185999399)) (node (lf 581699) (lf 8265006135112823734324) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 1098969578946330662) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046280383705464964) (lf 756694357259911184) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026184060943) (lf 98966247473176) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947140) (lf 117661435084876) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040935598) (lf 1130537660177088582) (lf 16040935598) (lf 16040935598))) (node (node (lf 5704425477) (lf 954855490918711336) (lf 5704425477) (lf 5704425477)) (node (lf 103916265447573) (lf 1008893184392675358) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248672326) (lf 1130512367516958732) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141304224653501) (lf 9076870015751124008968) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1288063580368977934) (lf 105564055650368) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1564861) (lf 1008900880973873196) (lf 1564861) (lf 1564861)) (node (lf 794719) (lf 1130504671606538262) (lf 794719) (lf 794719)) (node (lf 3522847) (lf 127554355527716) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 15570108464) (lf 1138821)) (node (lf 29140078370853) (lf 117658683621454) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389140541) (lf 8265105209906579554348) (lf 8389140541) (lf 8389140541)) (node (lf 17248821471) (lf 16845930564) (lf 17248821471) (lf 17248821471))) (node (node (lf 9740061028098951421958) (lf 3162467) (lf 1107986671322202160) (lf 9740061028098951421958)) (node (lf 128104447385737) (lf 7084360451406527102992) (lf 128104447385737) (lf 128104447385737)) (node (lf 12027664488512300269574) (lf 1008911876090232886) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911047) (lf 134150821412912) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911367) (lf 756694357796782104) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176664227982) (lf 123155503644696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028331806735) (lf 698136016694919176) (lf 61028331806735) (lf 61028331806735)) (node (lf 7852433461) (lf 1130538761970434152) (lf 7852433461) (lf 7852433461))) (node (node (lf 47832447000599) (lf 107213927071788) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633258023) (lf 95668786282536) (lf 65424633258023) (lf 65424633258023)) (node (lf 1745049) (lf 828747553117241358) (lf 1745049) (lf 1745049)) (node (lf 3219847) (lf 91268994875406) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 114362497499206) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 1135023667417153620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592287) (lf 8265006131814288850990) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 137999715532836) (lf 1876131) (lf 1876131))) (node (node (lf 1006739467) (lf 3244399) (lf 1153051260267364422) (lf 1006739467)) (node (lf 1417261) (lf 117657408552976) (lf 1417261) (lf 1417261)) (node (lf 1712325) (lf 1008923970718318646) (lf 1712325) (lf 1712325)) (node (lf 68726792478765) (lf 1130537659237564472) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 44533509398541) (lf 878294296917508126) (lf 44533509398541) (lf 44533509398541)) (node (lf 11215908654132681310224) (lf 783713200205316126) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1513262256791076880) (lf 1130512367248523272) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 974903) (lf 78074452492296) (lf 974903) (lf 974903))) (node (node (lf 963853893275631750) (lf 1008901984982138926) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 35737953558569) (lf 1008898681950814248) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056415) (lf 16845537300) (lf 2056415) (lf 2056415)) (node (lf 3326217) (lf 90169885884436) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3293515) (lf 135256305746036) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 684626311821590544) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441187619047702576) (lf 9298167915131978907694) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852630117) (lf 882796796832153638) (lf 7852630117) (lf 7852630117))) (node (node (lf 3020005381) (lf 3506557) (lf 3020005381) (lf 3020005381)) (node (lf 130304812884133) (lf 7527046284777389129752) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302214667) (lf 8265096213702441074752) (lf 5302214667) (lf 5302214667)) (node (lf 9298226494919463764140) (lf 1107993270875504708) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161207443) (lf 1135014319085289502) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 10603642910) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262509879364) (lf 698140415009931276) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 206716105818168) (lf 9076536749378697986056) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 101715094446217) (lf 10939383862) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288703129) (lf 810742494550982700) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369933) (lf 1130533258775068692) (lf 8389369933) (lf 8389369933)) (node (lf 3490073) (lf 7305658333195195957270) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134560903) (lf 3408215) (lf 9076870031144286797860) (lf 10134560903)) (node (lf 57727649128485) (lf 7822176171160722800656) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630403) (lf 7896125296833490157620) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 140748629696550) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 878296495001272336) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 963853888912801816) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 1135023662652096590) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986913395) (lf 1130531063778312272) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136283283) (lf 1008898686447255592) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996881045) (lf 123155906297886) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134423) (lf 1062934733606715404) (lf 14430134423) (lf 14430134423)) (node (lf 9335178535360133824700) (lf 90169349013516) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 105014031999119) (lf 1008913531800387648) (lf 105014031999119) (lf 105014031999119)) (node (lf 2056381) (lf 7822284272944942678060) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 1130512368188047382) (lf 6376054815) (lf 6376054815)) (node (lf 3309861) (lf 135250937036836) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 16509747248) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 123158389325902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 499757) (lf 8264952088618760306734) (lf 499757) (lf 499757)) (node (lf 141302345474257) (lf 16846028880) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9731907719) (lf 3342691) (lf 140753863868464) (lf 9731907719)) (node (lf 1044928033423917192) (lf 9297969740255699828752) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430036103) (lf 954875276826345526) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 17181925424) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206245908618) (lf 783715955561054232) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 26941189365777) (lf 6420223629252828135454) (lf 26941189365777) (lf 26941189365777)) (node (lf 61029271330887) (lf 10402988040) (lf 61029271330887) (lf 61029271330887)) (node (lf 139104664576181) (lf 1130537662727225452) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30238650327047) (lf 1008913530458210348) (lf 30238650327047) (lf 30238650327047)) (node (lf 65424633159703) (lf 864783491727278120) (lf 65424633159703) (lf 65424633159703)) (node (lf 761939) (lf 1130512367651176462) (lf 761939) (lf 761939)) (node (lf 3326211) (lf 114358739402766) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 127557308317776) (lf 2483134469)) (node (lf 56628540153895) (lf 15033720928) (lf 56628540153895) (lf 56628540153895)) (node (lf 516151) (lf 7822338317239982850094) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 1130512369127571492) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 3252619) (lf 1153051260938453072) (lf 9597722763)) (node (lf 59926403964941) (lf 7526983234382605828120) (lf 59926403964941) (lf 59926403964941)) (node (lf 1613961) (lf 16912449590) (lf 1613961) (lf 1613961)) (node (lf 13429720636300764741676) (lf 891820488761327684) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10035389090457605734408) (lf 810737553727979550) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3691405331) (lf 8264925058224903012382) (lf 3691405331) (lf 3691405331)) (node (lf 5839167571) (lf 1130531058946473992) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 90169080578056) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759301653) (lf 98966985687092) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655849) (lf 8265105207707556298792) (lf 3825655849) (lf 3825655849)) (node (lf 1728667) (lf 85222083657748) (lf 1728667) (lf 1728667)) (node (lf 3244301) (lf 134150351650836) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3457359) (lf 6789149506826970382372) (lf 1105927)) (node (lf 26940786663461) (lf 9297843639466133225488) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197728441) (lf 98961281433652) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564517) (lf 936839992360697894) (lf 7852564517) (lf 7852564517))) (node (node (lf 112709673787531) (lf 3408255) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062944631225090188) (lf 7084333434206809341976) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1053954476615417994) (lf 123158187999296) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449960495) (lf 1130517868967493702) (lf 7449960495) (lf 7449960495))) (node (node (lf 1677893651) (lf 810740302842593320) (lf 1677893651) (lf 1677893651)) (node (lf 93091568025198314593337380) (lf 7822284265248361283614) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295802005) (lf 1130494775330652172) (lf 14295802005) (lf 14295802005)) (node (lf 2056427) (lf 9002758780282980319240) (lf 2056427) (lf 2056427))) (node (node (lf 1302683) (lf 123156241842230) (lf 1302683) (lf 1302683)) (node (lf 101716906541208) (lf 7822230229749414133804) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101305037) (lf 1130538756333289492) (lf 15101305037) (lf 15101305037)) (node (lf 3473693) (lf 1153035863883120662) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 1098969576328527910) (lf 11208351879)) (node (lf 31339370061833) (lf 774698304369164304) (lf 31339370061833) (lf 31339370061833)) (node (lf 11953940565911115702338) (lf 1008905279020580916) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047274535) (lf 107762541953072) (lf 7047274535) (lf 7047274535))) (node (node (lf 43432789794827) (lf 107212047826960) (lf 43432789794827) (lf 43432789794827)) (node (lf 91277957943850287122169870) (lf 7527136356769936703512) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960629957) (lf 1135030259721961550) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880275) (lf 1098992668690514000) (lf 16577880275) (lf 16577880275))) (node (node (lf 810731505810817156) (lf 1135014319756378152) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759972) (lf 6641602578033813061672) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430036119) (lf 1098963530625744908) (lf 14430036119) (lf 14430036119)) (node (lf 210014103650366) (lf 107761535320076) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 999903581552459926) (lf 1135012670153392192) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056383) (lf 918828887218683948) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 1071941933532561430) (lf 15101321431) (lf 15101321431)) (node (lf 3227943) (lf 107763280150566) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 129754720993336) (lf 1204363)) (node (lf 95119098552453) (lf 138551552344142) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559213) (lf 95662746550318) (lf 12953559213) (lf 12953559213)) (node (lf 876645) (lf 15973179502) (lf 876645) (lf 876645))) (node (node (lf 9731907717) (lf 3309929) (lf 8781713129760258621496) (lf 9731907717)) (node (lf 3154485291) (lf 1134986279256506384) (lf 3154485291) (lf 3154485291)) (node (lf 15637995717) (lf 1135019264605519926) (lf 15637995717) (lf 15637995717)) (node (lf 15638257833) (lf 1130512370469748792) (lf 15638257833) (lf 15638257833))) (node (node (lf 9346855575561) (lf 107212584894488) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416605737) (lf 8264898036627138740254) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 1130494775062216712) (lf 1712209) (lf 1712209)) (node (lf 1135041812513980628) (lf 1130538762373087342) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118207768879251) (lf 810743601377476654) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104703966975552176150) (lf 8265006128515753967656) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 680011) (lf 1062934733740933134) (lf 680011) (lf 680011)) (node (lf 3482023) (lf 135249460641806) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 135253889826896) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 1135030264486920288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575599) (lf 1008901980485697582) (lf 12953575599) (lf 12953575599)) (node (lf 1990851) (lf 1071946881670430756) (lf 1990851) (lf 1990851))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 1153052362329145452) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 7527028270378879615000) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638077577) (lf 8265060184905422045248) (lf 15638077577) (lf 15638077577)) (node (lf 139104127590605) (lf 1044942876092203076) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 79724123619464) (lf 89620801503262) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308920467) (lf 7822230222052832739358) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 1130534357481406472) (lf 16309215443) (lf 16309215443)) (node (lf 135805928259798) (lf 108860778528776) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1261038683667218452) (lf 963869287243235380) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362543157) (lf 138549740404776) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 882790749048438804) (lf 1810525) (lf 1810525)) (node (lf 3375377) (lf 1153055654958497812) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764803079) (lf 3277139) (lf 1153012775078117412) (lf 4764803079)) (node (lf 31339370061863) (lf 711647909585862672) (lf 31339370061863) (lf 31339370061863)) (node (lf 140750441922744) (lf 12080037940) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241477) (lf 1062940781927301158) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552868493) (lf 3539327) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 810731499434704920) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 1008918473160114252) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503516619794991923246) (lf 1130533262130511942) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3556974613) (lf 918826693899681832) (lf 3556974613) (lf 3556974613)) (node (lf 134702591025331) (lf 918821190637289502) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 1130504670935449612) (lf 1761367) (lf 1761367)) (node (lf 14020088509751603462204) (lf 140746615554056) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 156136825323532) (lf 1597494) (lf 156136825323532) (lf 156136825323532)) (node (lf 516147) (lf 864785690750533676) (lf 516147) (lf 516147)) (node (lf 16980353229) (lf 1130494776001740822) (lf 16980353229) (lf 16980353229)) (node (lf 3408159) (lf 101166076067876) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 9076626837863919976486) (lf 13356032135)) (node (lf 101716168335525) (lf 783705503623921680) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681115943859833552900) (lf 8265105214304626065460) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 114359611818032) (lf 7986798663) (lf 7986798663))) (node (node (lf 81604190059559036492267526) (lf 89619861979152) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105872015) (lf 8265060162915189489688) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707800064226900869260) (lf 123159530176596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389566579) (lf 140754334384208) (lf 8389566579) (lf 8389566579))) (node (node (lf 954862087049461892) (lf 810742501865848876) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424645268) (lf 7895981175048344272936) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101255893) (lf 698139315632504846) (lf 15101255893) (lf 15101255893)) (node (lf 17249042624) (lf 17181016076) (lf 17249042624) (lf 17249042624))) (node (node (lf 319523) (lf 963882483530252364) (lf 319523) (lf 319523)) (node (lf 1400987) (lf 112161729380396) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 1130538756467507222) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 129753513033766) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p34209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48d68ab8846a46721fc3fc52318b5a13ea916c68d245a44b2917c68d0e8648b631c86ea8ae715cc2b785bca457470444c522985ca08fa913c6c90c721c7a912c6f30cd2190a3e4c3970f91480e33f8565092502e6024801f0172480c2025223811a488643f87aca43f010409c80e6a35b07f48d647c983fe1f223dec8b70f794556008800d03511f2633b806704810dfe45887c886f70dfc1f4837a919b43740f441b180fe45520d6c1b1003206b2393d0511fe20d4c7dd4723885e17a48cc46d18e4e18ac39146cd8da218a436640cd8b9e03348ce86b3058e2334400c8b5100148763368230a4371a9c3715219816e038a450c82d1141085e0fe80370582085a90bc14b02f9485605b811081cf02dc07347418ea61e0239ec73d0c661d02909c6c50ef9441e0eb91070b79094e103869504a5484636e8adca41f10fc8b5482b91be0f9441b882aa41b0e7446c8821917e2082153c2d505ba0a9c072520b887e1b8a904c0b701c9481e0ed80e4a40b02dc089520386ba05da900c209054e00a277bc7451ded475602f91d4a3ff435c1e98176a3fb1a1437051fb871209028fcc43f08b147de16f86e4a3eb006c32151f38d0612462338490a3e31a3c37051ef8b0a1e128f6c46700d6124a8f5c1cd035547a61f683ff05a5479e10386910c85479612091e3a1e21e9a8f0c28b05a5477e16f86e6952f477c54b87091525477e385870f1559477604587eb8fd6476e46187a8901b22dc40651d98d3a08fc8e2d0f111312026460880891a74714469808aa3af470442c51d588ce12448e9c08b23a32114469c8c10f4d219646988d510c9473e00c801f0225473674887451d29472e77c87451df947261528306a38f1c246ea454f8a9e232c434c8bf10d11bde32187550dee16f28e2c46703fe1fcc42282410e66124a8e1c6850d41231e0fe914b04351e6e463879b1106181245ec8cb0e9e1e763ce88bc88f7119423d51c1918221128dfd1bf23823ff412b8fe6a38309bc1318fdaa37f3f74807825d1fe546f62d485bb09f946ee0fe821694d3291c1e48a68a3730c1c37251b784861b928d9c6630ec21df489b91b2a36b081c3488643003a09428d9c58b0e3d46c61af8404a35f1194325847aa35b0d34326803b043146ae15280bb022146a68d4812f02423e5a8d4cf6d02523de28d3c71d0ed503b60a5817881d303a400780eca333466430251a58bb6120427e51a3886a06240f451a1887203f40f5519f8e5a1dc28cec4190d661d728cdc6072333113c3c7c889111620ca0fbc1d703ed1db62b5914d0fc106062ef876c82f705ec008818088c30814022866b06d60a2c117445f88c20f9c22f478d80161e3c3c6449980fa12628cbc607232b1ddc8c9d0db11011f3645f87cc893311bc2bd869309314646103828704a1463602f812b231a402a8c7c64d042d4636095812d094640328c5c68b04a1462605d82fb0221461e0a581aea30b11b41028053005122b646088aca30736946d185bca30345fc44d484190fe21028bfc8c30fd545f6379873ea2f70d0c1ea517982961fc6027837302f91e663cc87f0817f076c05f516da286362a3f3c21f00511e8e3f386070f4622323eed16d0fb945de369830ca2eb1e7c3f150ef9102181a42bd0ef10ad45ce35386e0a2e31a54128516f840e094a8b6c8d5110145ae152830ca2d311bc24c516788de1a5c24c5165840e1a5c12951638d5a0b128b0c53b0ab9457e41e87b7916e1eda42ac8d510a91f1645887c4914f22dc453515d8de61c7a8adcd090d8a304240dc7a3103545663a9876ca2af230c41d51558d2e0942004c0090002194435b847b114e22dc41e486d91aa21b28a9c7d311051e7e3cf88568fff23243ff5151a1ce220a8a7c86d11aa2312439c88b10e545363ce8870a297210443f87eea293107c88c5147902e22fc3ea51459076230c44d514383ae076c08951418e1610543ad513f874a116289ec68d0dc144ee46988d5102544e615283088d870a94361822105a944de31986390dc144d631386290dc144ce3d088cea2631f44462912f83c61d7406086ad223144b6346873aa257021479d51298eea449e86d88c4a24b235c891d0e72225448620f8458a227104c889511f883e44761e98458a1ab0f3c86a511b8412082c2025117a22e113288cc2a505b1445e8678776a22b1d4c21386c50edd1e963d2881d0739444e2e9870b0eb5444687b844ca21f20c43e9c8c90fa5443687b844aa217108c152821d221213d416a5109843a108c1695107829e07da40ac8c91029441623884730b79440e1998358a20314dc2a950ff8a6e15aa87ec35b21f70a942118404a1f3174c0f050f7a1ce20c287ac5d30eb543ce3f490f191821fca374c775219e1142373c6e70c621ba208cc0f11f21045e08b80170231223e46f844b106b1e8c41a478b8f16223c31250ef916a236a876c77705ee236c403c8b5100d43ae2fa87769007235440150e9829600a20fcc1d703f1439e46488c6a1cb07ac871c82f21c323543ee50df83d6437646e87e591161f9286dc8d511a5436606082d8a1af0f3486ac41d08b1434e21182d4a1a3113c867c8d311aa20ba866c42d081a0c5422780c91066432e0f187a18f421f62229c5e50c0d114622983db08a143262e3840d03c1182e2f4842f03d1182630585950c11431e35583ff0b79) (ReplayFast.packedGroup 6 0x7c0d747fb8d0601ac172850b0ff54b2e341806b21e2494411f52c186064ab6348916e91870c0c4615203a406463a7c6c675113622648ab91c1235e148c248452f8a5e3e32912c03909c2489292cc6051052220a912c52d10b621648ab91c12449459e032926305ce49627f3d15708f53f8615686428a5f4b047f29167259613042868065253a3fbc33f8491108e455c7f387451fda12dc0e98fe10c964ab429785ff0b2615142ac847d007a3eba965d2c109823f7c7f387490e963fbc93b8feca5930b9c54251679fc64b040389166a58f110422e52c58a8a164a960cf8d1fb613049608fe51fba431c1318fe6a4fb49f48c7515f8ca202bc01c82bf01a6457c23d52c3a26a470a960c4ab1fc54afe34292baa57b137c8d752bb8cb61a8292bc06724ad116e21f845aa18f018c86351c5a38a475a444c6a711114ae60b78152a31f00e48c752b78caa11f295ad14508ed4ace0c78492a563192c45a52af85c608fa3c8c79102014ab60948fdca0d711040f95057987a066460f48c9919241ac82b826320c14a6e30e847a8f231ef43c8528da46a124a93ec85d107949869468490a49f17e40fa523f815e1e3291dc4d5017d38de71a8e370b7948ce270847aa44b11ec30e8490a40745148d351c5a38a469a8f2d1a70c9600f444d915708f9476633a8490a3af018c1718677047d469e325869c8a5f19d424891d70a5d467e9199240868b0acc1a287b0a31f13848d747fb8ff647ca863d2ab0d060b8c3fd5059a26e4a6246ac5f903f1234e34291728ff721343fd823e91932324831825f20b12326133827920a9230e348824e8d031a0446948c18b8e181205cc1db017122fe34a873a916f09948f248b58cee4762458c6472535225e33d923a819b106406648958eae431a449c05924f9222e02e923e911311b4912487f80d6493a43ec467240521ee035926090f307f48c748778ea6469a41bc5ed233d086e0fe821a842b07f410a421983fa086223bc46508ed11e6232847888ff119423f423d83fe08f2249c467092508fe0ff823e891f119c24747db906e1f6a3e1c8370f8502d644580b4905b222c44447cf91161f3a3cbc82d0f2d204641688108f5f20b43d7482790fe209a268c87f09a11e5643f8794909721fc42547b990fe1ee23c9c8b50f25214e45a88528f8322d43e04817917e205a414c8c910511ec646487b090a32324428484f91aa213a40ec8d510392096458882490bb22dc42e47b591861ed23c4c8c10f11189644b862490eb22543124863912618922d0c87d0b41218643c85a090bf21ec2d0484f90ea1682414c8770b4114e64318538904f218429c482590be14e2268c84f09a10f9641483e48f67209c1f247b1904a0f9205ac7b301691e4e3d880b480171e4c00547918f22002a3c4c78900151e563ca800a8f2f1e5c00552278ec2198c91352ab8d0601ac2868490a4c70194931524180d6490290ec2052439085e3298216a3e701ac8f941818ea606028d0c5f3234146b613991aca55310fc890518980ee46220a9c1d902a51bee3aa86fa849f081c127424d840e093226bc47109ad08c61028230845f0814117422b840a08aa116c2050459092e103824a891311b424446ab8eae1aaa3b5c7530ed51da63a987688683082c1a0454388e6150a114c205045107d60eb81f483f7075c0fd41f383ae07ca3b7c7530edd43d620d90f4a32301ec8c8516580fe459288ac5df22293e8e032806b1f454a9e18186e6a54b067401442dd8c3e1b7a16bc2d707d60b728ecc26323b11f663ec83e5111620a2951c285254301c4128c2070d22094294fc34302f94a76038828522e11fee41687faa53709e434e525784ce495a94cc68d0e7147660ff82e523b14a5e8e2869ca52b007c08a52938bce465a438c5a110e215aa948c0ad001e0452947d22b0d394a363c68846a517081c34a824ca2e3081c8b848679192219a944d10f08914a1e03e9166a50b01fc8b3447d88ca11f2120c1ff0481495e0ff867724ad48ee0ff926305de48ea941c11f0115490e3319242a5030144014522983fe48a293fc5a110e321c445f8878a4fb19dc91f527b8c9649e6338869c8cd304ac045455b8de619a42ad52778de649d634a8738a4e71a9c3b086c691431ebc450869ca4e322843d7526f90760232936d1e3010d1eb63d6832b10fe203a452c8c311491eee46087ba915f22dc457526b857e19442729254a4d31fcc19552678236499616f832a86cf07341b3480983fe2022411c8d510460f9291fc1ff04c248fa048c65b0121498e33d851b092149861c392408363081c0d8518b840e462a92fc41f05a5497632e91c2a2fb1a1c8be525b8922496608087bd1091202611f832f0fe720243f95257870e09021b3c57903590d761b3835d080947ee0ff91faa4ab1a8c35b52538c6a18dc014525185be0452927c467072e480c9209233a466212a448c8c311221892926c20704a1492e42586df10fe22ca2adc55b06da1c92924c1ff00ba47ee34091fa81231a9c365408f811e0004048524785ca1b7a8c3c465006611f20e3c1c7230d491634286e4a4871bcc3b0871ea3b70ab4202483ba3b620ea920c1ff0d0609028c8c68b232147960ff81b9070e4794047523f85c608fa91ec2df023548ee4259233047d48e62af873c908b21140dc88c10f4e023291bc55702f1)) (q (ReplayFast.packedGroup 6 0x76c4bd8979005150f615e8d52a877081c0ec81db2876095413d8d0b008a00a4316822ca877076c0ec91851ac219c41039437005211bc3168d65045a498c140869d1a92342c44f803300be48840459439823a450aa1bc1db03b246146b0802b008a013c6858d4b23ca1a742a6889f1aee488433594350376357413f822aa86b076c0eb808f099e04740898d4890ef1774212887684570dac115543381a2078aa18c209040e0c1aa17c5c72705069e0d281a7005150b62f385c71051136e1b984daa8570aac186542988da11c427d54278e2e1c6c32154258bce4f4c8c98604826f0c840428136a1db0a7c07a90eca84718cc3138724a843171ca0941f58bf6068c0fa541f8bf6068c0fb50ed862e10ec36e90eca83b171ca0991530c09506e29285e50b8e504ca0cd1530c0d1f0e3e1888ca82f07aca0ac7dd0c09504e20b80c903c5504622087848b3f02940a344db8cd608c2187c59f09b61542185c30f07e60c2a9e6c5ef2799503e29b884ea7431dd49bc83bf2741503643790e726f9502e36e82f6a813433c3ba53f98bb24fe2850c6dd2141054e2a08152a80f10fc88e5405887e44faa01c4210ef611729f6c5f5087a1cdc9f6540180ee092a875c43d21d54ffe3be845ea7fb199c116539f82aa4e7a9fdc43f21a94fe63bd9158a7ef1cbc199882b0ee94fd61588354a7e710749ba53f1917a43d29f7c74f26f21dd29f6c19927d71de486e81eca2ef03bc8bb53e98cce08aa1ccc7b1103e0e629f3c68d0dc54f962e08600a7c70f3c22f519d8b9e46729f0c4c709d11e563ca8874a76317b49d853df8dfa43d29eec72d27b710c43ba53d991a24df29ebc8730ad54f5686d93d38bce4daa9e8c72f0e9d219629b872d0aa621943ba53cf8bde436c9e6c43d276144a62f7843d0e5a44a49be53cb81b6035401453c9843a0a4a886d10d0eb521ae40d886aa78f436c9e2c5f526d5232e2e5874f11961d6a9e1d0f70eb94f0606f8146a77f08cc1cd53bd80ee0c329ddc891108d4ee629e8152a76f096c83a53b58fb621aa9d9d0e70eb54ec63968774a75f23148a053ad85a6199c11753ab8836174c356875ca75308749d293a78ec20b529d2c21d06ed4e8e20f9374a7431c3c3a7539f8dfa0de29cec23507354e6e199872f046a0e6c41088d926d54e66263851c9f9f106c3ae462b859a10141a0862b1f9d4e5e170839aa72b233c9c9c82d0c014e4606f82d8a71f172c8a0538d8e5e0e728bad1750a394dde39b833326ed4e2e2109374a6c7110c9b15389887a437c3ba538781821ab416c53858dba1dda9c1c15f03c14e0646b90e72281215e3bb88570a394dfe2e587090eb54df638490f4a6f71d3c9bcc79d11b14dde4158778a6eb10fc22e5373887e0c329b8c7370ee94dbe86d936aa6db17c49b5c43726d31cbc3ba536788221724068936582d207929b1c10b11a94d861e9845ea6bf042c186535d84660c22465c79d11954d6e052813e90e721cc46e5359882a45040af88cf0f42078226bc4d70b791f2e3e987ca9f9f18e43634229809e08a27aac0d116593cd660380d119c13cce7e78f3500d601a47994f359f9e3d540338f349f9f016c02e805f1f9d4d5e02e8683011a474424953558cb24bba3d9c6610f27011411644cf80b20494043439383764bb43f5808e857307f423387a90f4e45fc87891c123764904248849305720ac41c9838d032a1ecc3c684cf0f2543a603a90e8a6a704c404753518d0608fa9a7d2ef025647723f8c5590fe14d36018812b23ba4caa9a5c08d231a023a9a4c677268f193434e4fe79fce1ea29a2c14714d54ade2a692b6a687455c02e81ff0066192c3c6847d08f6133c2e4885f8a3a1e7c42f48c380ee230a176c1910f190ba632680310cee01643d487a722fe43c443c821911261414120833308220ba417688230ffa0b1a9a0c1d102f54cfe1a68214a67b1fe4910808aa61b013c98651c58cb2471299dc5fb03f14ce633091c2a66f0abc0a280e8a66b1bd41a0533380f64932998c04f0cd60dcc117532f96121484587532d8c3204fc29a532b8c9a4bba994c66d00a61222993c83108994c9633a80312647193498d53218066023298fc64d0ce24b6c9775283805a0164941531d84fe06c298dc8a101154c6626c847aa62f192c989528f8ce2142c94753158cb211ec8dd84d9055e039a989c47d08f6172429b931189d2214c42f530f85760caa8c5c283231548a633e9228a61b0a34330930b86d208ba984c67d11154c0e1a79302a60f1364982c65908f54bf633e802d023e4bf2981c657043148ce32c9232a60319ec016812d0a164752355c4d30d554bfe33e805d024e4bf617792fb81164be68f1823ea5ef1a5c12752f58cf6017c016850b025a4bc424852f380b2498c978d1d101114a3e9478490a5bb4b7423d52cb80da04e405b92caa5df00dc15d91baa5db00f41a68218a5d7019c1c3824090c321a443052e98cd608ba973c4232231067e0cf8152a5cb01c48c552e3887e435a96dd17f25b54b86421879904314b7e035868324514b768ab92db91361a7296cc66d045d4b5e20f845907e60b6296ac66d04594b4e03781cb01594b468bf83ad04314a7e01f864d0d3a226c8ab917f08f646ec26c82af243d471601f847d0432151494f45a58cee4712282c67704d208fa27fc4ff0b4a1412967d2cb259b) (ReplayFast.packedGroup 6 0x173407782df023a034c1968bf7016210bc20685f303d61f7c3e988290a92078209ec3ed07fe0b6447783f50cbe0c342dd85a9008e0114281943d178e04f4a298bfe978f076c0eb83ff07ea197c089830c80130ffc1fa865f061a0b7c47783ed05b2076c0eb800917c200ac5e38edd1a16011c0228d61287a354c328832b23763c068bf880a9dbb0afc195880b114a45fc93582171cbf397c02980471a35397e69480451c652f1e2dd85a91ae634f415f80470a063b1c2728b7b013a29e2004c65f05be23bc0158009287a2f1c32991bb0fda203419583ff07ea50e4186400987fe0fd432f8309061a23bc1f682d90b7607642d481db03ae4614281800917c304740894009809e076c0ec918505be00ac0048be103b607648c2808b0f521e9c3d591572382203419582bf1ac2194423d9453287612ec6b54be19ae63b1c15f84e516f6088c13f8bd317c20eb4755400983b607648c28009011e1ea43d59157101a017c19582bf1ac23594328847b0946514a004c05b03b607648c281d70366397c0d486a31a9e37a415f84e50011397e02f8dd11dc206ec98e8eaa978f00aca1e8d531c7e04ac195880b101e2294910926b1c6601446d8934b126707640eb81b3036a06a46ed465f9266197c7004bc18bd2505a5bac12b005616ec2d885a90b6e022c02f84a91c6d26060288db08d6f346c12a8d1d04f6093c3458e388cbf2f1c499865f04aa3474136826f049e1a2c69a465f8cbe24cc70f943d042e1fb44068e8703b6075c08d8d828cbf2f1c1f683ff05b223bc4998e1f287a16a42d885bb0b6e22540158d531a16194c13691bb0fd243c45ba865f1aaa0174914465f8d46354c329802b04da46ec3f688a70d6e45fc44d87e903fa004c00a83ed07f649e46b5868b050e357432f8d6128a611944c0878b0dda190c32e8d7706ee0d3c5ee49818cf612946b2465f9aba354c0fe8013002a0fb41fd80510cbe352c1ba8643069a1bb44c08bc10db61e2a5bac3ed07fe0b640ed81d728d22dd25e3cd510b5216ec47780470a060fb41ff82d91266387c351943d03b6075c72f8bc70ca6085c3f688a7101a49ac35b94531d0e51346c84e8785ce04841954bc7808e076c0eb8e3309ca2f1c5bd82e7013a04446c24e5f808e397c7438e329cbf0954023826f04ae397c2728ebf1352393a761c11b230538f60b08ace926724cc70f49a98d16093a499c5a90b76076c0ec91850a0623bc02283ed07fe0b6435189a91c7a3584685865112663554127866f0d1635ac13d9436926709844994e3d857e38f4743c4e51cbf2f1c36e8bf69c7b0afc6948e3d1c9e093c3458ebf04f62e0a71ec2e504c22dd24d4c04f008a076c0ec9185005609544d482bf1ade34a46df812b1c7a393c172867d00ba0cac3f9823e9c7b09540ed81d9230a09fc1418e991d7e06ec33888b124e24d2a6b7c4e50ca249ac4548d39908211ea4d4c2550d4601140ed81d9230a35846858651126635541418d6b0ce250da499c1db03ae0b9433e805d047e1fdc45786df0236352428d850f1aca128c6b448ef87da0ffc16c81d907ea076ca2c88ef040a08348c2945b288e00a449989a9057e50fc6b98d55061226ce17289b2935311bc2d485bb0a060ffc1fa8d6f1e263b0c76e8d390612397c17280d1135134e633d803904aa0a041418d391e0204ac02f8d9f811649c48d349339c3a0fb41ff82d90b5216ec0ed81d911de461428182050052511c106945907ea50fc184893291df51641f683ff05b207641fa81db1d0e5184a1e88ef0612081c4cd802891df50f40ec81db03ae25eca3589331e2638f417282e7006e397c6cf8207022200a408e863511de093c7808255289124ce4bd81db03ae046c0ec81db28ce081c014846d126551ae4bd81db03ae35cca34c2e702363522a1ed469287a35baa30ce8728b20fb41ff82d90b7607641fa85a903b6140c2368029040e0c24a32946712f651a4a308d6ea8d30aec15f8e3ca8cf519c17382e31cc5519e2dd85b10b5216dc6c382e5230551960ed81d702353a1ea2c83ed07fe0b642dd81d907ea16a40ed81d71d0e35647458e2d28ca0b04281846d0052081c1848e4712f60bbc08d8d8aa8cb38b416081d903b6262427184e51cfe39dc2368029040e391c25984b11a420a5c12d8950a88f356474383ed07fe0b642dd81d90b52076c102918528b600a42818e7704aa11bc2728651007239ec4c580c911fa11ec05488431a421ebca2354639c9e0b8c6c854619aaa35246a982e3057a25eaa2dc1d903b6516aa2fc3ff07ea46e2a2ec1db03ae046c8a182df023a4beaa2dc22d040a18b4014545983b2076ca2b8029289718d4a2554578c6e18f43705455885e11324c4c1d903b626244c58028a8a7514c27184df1ac1514e6b484e51d7524ce0eb898f131624cc07e8d9109ca3522a28d44f09723476a28825704da3472a28ce2b04c2346aa27d44f04de098c715544f9c72095c72d544d827a0442a25c63b0dc151262368ec30cb20aec01c846f1dba254c14494411a7123be477846f1dba09bc43c89530fde02a49108d39288f017c045544584de510e96d8878a883017c9a7543f8c5a11bc236943f057e266aa1fc1d91ac235946a98651045a095413f8281050635746858d6b0066017c33a869d1136227c8ab922108fa02342a281b3037605e46a5497b83b2))) (q (q (ReplayFast.packedGroup 6 0x3b2ca2687a922ae50dca298639028e29c231cc6670446087c36586390b1e1c92a29cac51602087c0688ad2a86f06cc0da9436a89b00b49a5854903662dd46f447ed9c0e345c978944d28921fb4700544d805a09ec0ed81d70cea017c8ea934d1fca4c042868e3f1b0a517408d83031c55512613d85bb0b6216a42db8e37269a4c7c02e80591dc2394c9608d94a88f3adc9568e32a8831a6c0ec81db287f4614261543d818a1e22a1dc02d1136227c8ab9221269615240d9943796ea50daa1cc46f005a09eca1d889b113e455c9109439231e4d2c2a481b316ea37c2a1dd27b234e19bc33991f71e3950e60ec81db040a4614014804f1b8e463c6df543783b2076c6ed8df1230a463c6f4532b805a4d2c941808b0366017402d8b751bba197c6c047ed805a09ec15d932b269a1fb43f7805900b62034910832b26960b7c0d98b7528ca3602a1ad435011606cc02d9436a67309ec992846f03b2076c1028667230a00a46b0802b009e352c99c94350a9206cca1bcb751a9d4ce63d4922122ae227c95b927b234e35dc6b986730cee1a9c6bd8d550de6479a992c1d903b63594977867500be46146b080331b3d4bc6098812b1ad14bbe6a98d65255b017c99252798116017c7085273824a04ac6a4526b828e450a92ec06b1169494e057812122cf146c8b3524380ca496a8fbc57522d1457e137932a9fcf15d493b4f29890600a2790c27b1af639149a6931f00ba016478e8e6b0cbe36a2789c08f269604c46b44edd9dba1a443468e6a9dbb3c7434a8e629cbf47dc11f4e3d80be124a6b7c1d9009e05e25f0cbe122e63c625f0c66317c23c749398f2897c3198c37992431e4239bc5e3c6a723cd2e0e12e8e2c96ef21f40da92f096eb07640eb857703552c96325864d1cee014c7164acf844a0b4a4c3c05f00ba39ec0d88e4691df095413e82751ce64c2c71648ed83b2076c92948c785de391a455c3ff07ea076c0eb86850d1622a6184811a801300247034895912a231c23d48a3825e138453c4009801238722a4c05b036a021a196c3ed07f62fe45bd81691c7a2f4c1e88374827b02bc09080d280130fb41ff82d911de002468b813d008e38342d485bb008e140c15f832c842f027453c812f1c2904f60158d0b008e01146b0943d1aa604f42608d6a827b09bc43c87ef10824af425e8d68801300246a840c780be076c0eb811b060622846aa4009801223bc015812b027a031c2a4805f042e11fc6cd94650606396c450c2610ddb1a0ca2e447f80be191c13d86752635085e02f8467025600ac05786ed08fe3afc02980511c72372c0fe826d042e1fa43f787892442055c043447f825611fa376c64704f619d445092828a9300ac251812b057e3b6413d85490fea202c19582df28ca36548eb92ad1ca5152632385bb03b216c42d485b703b6455c8bf82171c6e461475b850189ca11ea196c4e517fd031e09e812b057e020c477802b07da0ffc16c85bb0b52140419684e328a63bb4029827b1fca07f499587e90fda1fbc406922106560b7ca3281411b32016406384ce865b16ec2d4850102560afc04183ed07fe0b640a38a78827b23bc015813d0ca609b4196944100561522063c02b14f223b42719453018e01443c481571b8d1526136865325de1fb43db812b057e4d3c00380d309c6514c24f8ed4865b04f4136865325de1fbc910800911de00ac0ed81d7094a4d3c941805f00ba36542a48e52827b04ac15f88ef00560fb41ff82d90b7607642d481db027a0cb43769185009e088c1468503114612eca2948a384aa2f4c44a8db31b7e36ec02e865107863f9c043489582d2057c5fc858f159d1bb60158e2b00ba095409582bf07da0ffc16c85bb0b521bb444a850117fd22562588e330ca2204623d87b99076022a376c4e509c638cc2588fe4865b04f415f808307da0ffc16c832d1a3a2e0a196d339001104f600488ef07da0ffc16c832d027a4ce4342824f05be09dc1d2812b057e0fb41fd8b750f5649744068377064e0efc5bb413d80120a0c09e865f83b6075c2a4c303023504f6196812b057e020c477802b1b0a04f405785490f521ed406984e5096238ca2a4c05904ee00ac045432d865a0a0c1438e30865b0024342812b057e0cb433086a088ff13948af432d9186020c25d813d87da0ffc16c85bb0b5214040a08fe509c629e2004c8ef002600541f683ff05b216ec2d883f50b520fec2db88950cbe0c240048255027a09b413d82770a920cb471f8f0508fe3aaa2a4c3fb0b6e354c6b58d5d08ff1984345917117c10cb62d485bb11de16c42db889507fe0fd432f83090012095409e826d04f609dc2a48503061a00ac009801507da0b6409586ed1c320cb42729453094a3ada196c2bf14f20cb47198e99263a3ada196c2bf03ae2c94328926b115222ac3dc884110220cb423f46ed8dda35bc75f46ed8cf6119c15f86a30d162f1c7188e990cc2194493584e50c86228c4c386ed0f152f1e34583fb0b6e46448b88bc70cc22f86321822b0df52f1e2d8848b0b6e15f47198ddb1c8a13942b28bfa8a93014c0288d531c7236c4499849f096238d497a8fe4827b0024477813d0a9211d472f826f096a34d22a4c13d1a160afc1f683ff05b223bc1fa865f061a387c01585bb0b52076c0eb85031a52194493584e5115222ac59287b91082204423f8113065b) (ReplayFast.packedGroup 6 0x5a455f858f174514ae1308a051ca50d9e2dd94690b52076c0ec918509fa08ac0168e0725e21374a3c8d3500be0d9c4238849109a455c3da885d0f5e04f4045808904aa098413b81b30a56142c31084790a8a05846b786b68c433b1c3108d908d6f50fc6d988c31afd14ae0ed81d9040a075c29585c717ee2d7c4fd85e9005218141129417110631ac1ed87d327050d9e02f85bb28d216a40ed81d9230a13f4115802d1c0e4bc426e94791a6a00241b3827701164c043d487ab0f6a203409e86b7064f0a0c10281d903b63b0c353868501221b9410f821d05be00a44dd83bf064d1ade2dd94690b5213f40048e0709ba51e469a865b14d6050445586a08c43230c727436780be076c0ec9185005a188435b83671b764bd48f984912536393a97ac50b0a1a4afc761c5bb07fe16c41fa85a90b6e076c0eb83091d85392e7638dbf1bd206d497a4367a61a017c42187af011602241308e4b036607640eb8db3036a37741b381ab1cd6157c33f8e3c9c9718846ddc65b140b1a2c35046b780be076c0ec9185005a3a6435b82611c9628143d4885b011236ec41e87b7027a363c4618eab1bcb142c2964dbb8366076c0ec91851d32075c23d84790c3a151471e8d6f0abe36ec0d581b51bc928168ab87b508f604f430e8d8f0922230c2858eaa8d6f076c0ec91851d3208140458b7b12c21ea40149157009e089423c8dbb02d22e42310c05f04aa0a0c1468e4b25561a0ca2e8d8e845700b4703946925e2002426e94791a6a196c2dd81d90b52076c15782bb0d6e1ea43d387ab22ae470442e8a051c62461427e8091045609541468e9d00be1882115c1db03b24614a2d804f268a14b42858e9d1d6e370c11592b71dc94d16763943f1d564adc1158f189c6316ec2d885a90b6e38dc718805f24ce0a1c8c891711bb621f4722526780be34749334a058d6e1e9c8e087a91c0e0aec157802d28d2002426e94791a6a09dc50293452602188471f8091237a3ca4933ce2b25561a0ca2e8d849e5311b40ec81db040e3ca2310d30108ce455c157802d0b7607642d481db230a13f40488ec708f6188432a8f1925de499c6e85345a2ae0aec15781d903b638d48c28eb708ca11ec31086551dca4bbc6e19267818a499a502ce0704ee51a497884dd28f234d42dd81d90b52076c02f805d1ca638d48c2828309fa4d1235bce0705760abca3492f109ba51e469a86b700be017402d8e531c6a37b4141945b2322013c74e8dc304ee06ec04746b79c0e0aec016946925e21374a3c8d350116022413082770d6e394c71a8e9d23224c346f681b51b851ade703827704c20aeca3492f109ba51e469a800903b2076c23386b70a5a21648e084910cf628148c28e2b1c7e51dc71846b788ce381c13b8261057607640ed850b0a1a28148c28e2b1c7e1adc1818d84940b381c15d82af09ba51a4a3c8d35001216ec2d484fd01223b1c502943f9c7e3aac9868dd0940b00b4062816102ae11e441c8a050f1134d60ec81db1ad634d415d943ea4cf455c3c6815b08f134d66b58d351dda3b6497881d903b6499ca1fd43f1c71499e933805f005a076c0eb826d2602022c9a78f050f5218743da813d1b36517408d83031cb5499e02f802d03b2076c0eb84e11d7e461471c826d0576022c9a787ab0c3a20348ea850d24ce366aa3cc4dd09523862a37d46f264951de14392bea8eb34441f683fb050e34941ba834d17b951ce27e86caa8e301446e3530fa61e38ca936c05d24da48a2a36c02d28da395c7278e2b26aa51be8a59232a8db00b402e808b0f521e9c8bf90f1245238fc9aa8ec6a8d700b499e9228a8d3137425d8e18a8c30764027836903a205da752c2771d4951666aa8e631ca6494c6c3545386125192a26c02d00663582a1ac68b286951265458aa128830c5453e543b8cf64752a1cc659269d50de13682771c6150d614386a0a6731a2c31c4d399a721fba996c031005a354a992c26d26a94bbe02784da9e43095435047ed843e1a8231cc2830d41137670381d903b6345c13d8f21230a1fb4016812b09ba18e4977805f0116488444f9324a65749ec9318d90a64b387c93d8e0c8c73128c31c52ef825600b40ed81d9230a09ec0eb8ee11d6e49ec44f92212696022c939c1b300b606a46f644dd8c723c8426e8d171c0e1fb4095802d001209ec25191730cde1a44729805d28ba022c6ca87a723d743c4449485f89463ada26ecd171c0e3c843f6812b005a076c0ec918504f619d402f808b0f4e470471e855f09ba07640eb90591d9e1d2443e8e9923d637a226ecd171c0e18e479087ed025609ec016867523aa017c04587a7238238f42f587a922ae147c325847d08f6172429b84d909ba217c9968e2690bf1b4c077885ea3a7474c71e47ed9c0e00243f693389e4318e47038d1704f63c84016812b24e6128ca2452738cea017c956808b2442227c8d391f7895e38ca790ce0704f6128c97787ed823a450c93946399c0e345c13d800925e218e499293391aa6193401894352442227c34e866f0ce647dc79046398fda51042dd85a903b607643f6918509fa002433382051a2e381c978827b08de00a431c86a70d960abc10f932b0f5620347038a710656050416f94648c73381c68b92f10fda076c0ec820508de00a402785bb0b52461427e820d04f60024a1c8dbf1d8e50ec338869d0c92)) (q (ReplayFast.packedGroup 6 0x31c70383ff03b20fd40ed832d09ba0c1c35b8d551a92354c12b81290a1a0b8c5c489ab150a027401446b787ea0ffc26e83070b760cb41f6822b05a638540638e070b521bb427e86b709c21ed43f682bb1017027c45147ed825e38ac7d18d850d06143405782e324b51ed60ec81db005226243da89f88ddb0fd41ff8307025e07640ed804711da00a431e86ed0dd6519a3dac2bb0a1a3612376c8f1015251444aa46b79c66364472782bb0a1a0b8c5e444dd865a0fb41ff822b05a638540638e070b7616a46a8836709ba1bb427e944f025e1adc3d6c0a3013e29ac0688a648d6f513c09781d903b61ada376d44f025e07640ed80470d6f00a470082bb0a5704f405488ea89bb00241f683ff04560b4c0638091097246f21b3c3ff07ea514a196c3ed07fe08ac16980090b7616a4236862d0c7651ca16ec2bb1c6508ae70a81db03b246142dd85a909fa031c7038d5103b60764102804500524614706812f09c223f405489611c06098c2608e18842b11bc708413d83b2076c4a889530051031e70383ff07ea076c0eb946928f2031c6988ed525e204f477982150612395c08d82e50282366428d8a84842b51a40638d3128f23b5402f83671c0e4bc46b484dd1a6a0ffc0ec83ed03b6081c10a822b05a63f9419682871d420b74014846d28723aea16ec05f05b90cb67f282bb1daa085410381d90b6216dc0ed895300520cb48c891710afa37c477d856516fd0cb67f28ed500be3a8416ec2bb01164d3c3d4865922fe3aec99f94708457381ca3484dd28f234d4345813d07fe0fd4141824f24d60c3210ac05f04aa09b413b8fe51d424c348c891711b8e37c45bb8efa827b51a40638d310012381c26e94791a6a196c09e825504c2281472b413d80121a9c70384dd28d251e469a86850dca031c6988ed500be0d9c1ff83f5027a0c1c3768e56827b002470384dd28d251e469a83ff07da085409e82d2842b024479491bc827b0a0c95f40c785ba0d9c09e8e0709ba51a4a3c8d3500120cb410a822b09c23594063832684573adc02f850b0a1a3b1c6c886a70d0a1b9418188a11c9d085609e82dd06ce0cb4703946925e2136426e94791a6a00242dd83ff03b20fb42d883f50b5216dc0ed81d708da46141698091064e14ac71b8ee104da0aec115850f1016203c6ca917f2442046c10a8f130612081c014815f00a2370a295c5bb0b6216a42db81db03ae017c285850d1c7e460c13682bb0236022c16f87ac864f0c9c6b2436783b2076c996918528990cb616e9479065a3594703946925e2002426e8d3506ce19bc33d91731ae50d9e02f91d5092209841368277109a35546a98d5d0f5e4c348c880891a9606d46a7432d85ba04f426c8e0709ba51a4a3c8d35001213841968eb706ce0244763930104c209b413b8e4f0a5638ca1b3ce0728d20b7497883668a573a6498691911c950d9e1f683ff05a608140048e0709ba51a4a3c8d350cb607640ed8aa9143a050401488ab0fd90cb609e84d907fe07641f681db230a0b4c79a42dd827a136470384dd28d251e469a800907fe07641f681db1a1634b42708d29230a0b4c68d8091057634f42858c06827b002470384dd28d251e469a81d903b604f4685832d1a36461469488d305b9001e01c852d244a216c00387b501a50b766968039025e076c0eb8d3d0a1619ec9298de51a1e216c42c811b22ae22b416f82dd08f50cb6703813d1a1651e469684dd28d234d400483ff07da16c42db820d05760b4c196825504d63474692919122e234542be8d430aca4afc601850b1a790cb61f683ff041a0b4c09e8d0b1c0e0aec00484dd28d251e469a85bb03b2076c1968d1106ce02448de8f2908da014401491a512a205e40bf83d105250d9e69681d903b634f42858bf7131a263c94091bc865b0fb41ff820d05a6342c70382bb025e51e469684dd28d234d41fa81db03ae05541968d3d0a162df453d947511520502196c3ed07fe08341698e0700121374a3494791a6a024425a91bc8457076c0eb8e87065648f46ca413d9c0e51a4978800909ba51e469a865b027a3594115825504c228146aa43278a1635ca115c05f1c0e07640ed822b1aa64614a268d6101161ea43d5915710ba11ec6f2861d1ae64754063c50d018e3522115c05f00120ffc1f6820d00620b4c04587a90f4e1eac8ab91c110ba4c146b08de51ae602447948d5525561a0ca2e8d48827b381c26e946928f234d400485bb07fe0fb42d4802d027a0834136946f05a608ac27e8eb701224c04763422ba8d208ac703813d04da0fb41ff820d05a64bc4a3c836714f226240a08051090a2fe419683271b850d9e23683ed07fe08341698e0728d24bc40ec81db090600a40a388ea864f09b4016805f26024d3c045861d0f5245fc10a945d02d236cc9608dd0827b08ac0168e0728d24bc426e94791a6a00242dd83ff03b20fb42d885a90b6e076c09e82d31c6e017c193825504ee3474a1b8e31040e46448b8884d1bb615f472287af0aca02244c98bfb126600a44c091bc864f017c01692f12602022c71f87a7012247048de8f2924cd04f6115802d1c0e51a4978800909ba51e469a865b0b7607642d481db230a13f41b3852b04aa0a0c1468e531d3a017404587a90f4e1eac3da90f1101a04f491483268a57076c0ec82050a562dec4b08029009e08946e18b9102be) (q (ReplayFast.packedGroup 6 0x198c3b542dd83b2076c31d863d0051001e16e800700e21eb2003c2dd097a095405680070272292c3d6c4c10f59292e476818304aa0ffc0ec85b107ea16dc0ed820722e2093c014830d08de15f42978e0704de4afc70c485b8aca30f23d6d44f1d062e0c72342dd897a0954333822f045a0b44004807105ba12e43d642dd85a20024036807307ea0ffc038830701460da423082550b5216dc2ae8a7510b64afca338097150e292c542891105b9216e42d800894eb16ec2d484fd001201b403980a31cfe362c6ac8e771cf6143453a4c03a2aa4b4a5fdc02d250602bc311c6230f4d08f613082e303720e1c26791e304792fde064897896ff0134278920696fb0ffc1f681db01ca03a402582d496f701240714b7783b2076c103807f00512afe32c803f154747748dd4a7984b6022a53ac4e1012e2a8a311c1ff0f7643c411f823d01fe188c0c8878894d7096c33b932294cf0b8c5414a598bea07aa4fcc07928c9269e32382690d39264e03b811a931f367c75d49899cfe3bcc9148e569303174c7e7496d9cfe142c73d49699d1609847314953a1c61132497c147022d244644a88fd8a1e143477048f180fe4bda474c831089122ae2e9875c9147143c6b948958b7616c42d485b71b32460c2858d9490b701c43d6ce071c32098c70146ed83b248da35bc6b71c8e09ec72d46b784c209a4741452b83ae29642dd83ff0b620fd42d485b7061a29b453380fd1b1636648c194670a1601fc6ca434d8bea4f1486e91a2842f3c041954215a4e222c209ec2e524d248a2063c68f2435028e0048e071aa204840958d8300da345a004c0c7097a001e0638009042a001c051813d1dda0a2495f413d818e085410380a31ad2001c70381d903b6085c4618d99024204f40228029069a09e4750917108c23bdc77d434d83b2075c49788e9014e244416e89690b0206ac4b6818b1be10b762a281611ade371a09ec0a31ad2381c10a8007042e230c6cc8121018e081c37685bb0b5213f41ff83ed05a61adc7f2826f0f5a04f210bc0c7042a081c37680a31ad2002400386a70b7616a427e8e0707fe07641f681db050a0a0416986b7042e00a431686ca842f3f9475083ed07f6010c04e8dc706ea085c1a680cb14e9028e0638215040e1bb470381d903b6354416e825505120a04051852b1d7e38e442cc4e1101f00e415d880b8cb2188669c91ba8a5716ec2d885a90b6e14ac8c79203108619d43cc915f1c6d14ae75b8e330cea0c9e8af864d25b50b7629582dd042a001c348824f05be381c6a8812f0da6031c10386ed04660c9c75b86210cea0194057850d24b50c9e0ed81d9042a081c19380291c0e001c4618d51025e16ec2d480c70dda13f4270814311f90c9e2958e0705ba002410a85bb0b52031c10386ed09fa001c95f88c31aa204bc1ff83ed008a0b4c19384e1231e20f4421885d0f3214b48af8d850a1a38d2295ce0705ba002410a85bb0b52031c10386ed09fa001c95f8d51025e0ffc0ec83ed03b611bc014804505a60c9c8c788430f32457c7004327808a22ac3d642dd801208542dd85a9018e081c37684fd000e4afc4618e071aa204bc1ff81d907da076c75f84e100720b742378029008a010c1698e391b960aec32c889485bb366c0ec81db1db214344fd8aa3013e00a2003c0c7042a081c37681d90a56001c12a828505020b746a98d6b1ae635846ae803f0c9a49ec44d915722fe11f410c91ad0a8a0d0c6a5804302fd0b7670380c7042a081c376852b000e0954140880b10b20c9c16e880f04550c9e2dd8e07018e08542d482070dda13f4295800707da0ffc14082d304aa202c42c812f0012228c04e832714f5216610381d903b6028e23780a30051202e6b48ef31dda4c7c7f240079c2a381c06382150a56216410386ed07fe07641fa81db03ae202c02288ed0052093c1868113023a11bc003480b9c0e031c10a852b10b216ec2d482070dda13f400483ff07da0b4c451802b008623c497b82df10b604bc4058ebf1c6622ac9878f0122bd216e42d8d6091e316ec2d484fd064e2fdc5be88ab09c2354c1378d6a91573afc1378e32864f0c9c40588a99d6e142c76348a383b2076c014862d0c761b2a42cc2af1142216435b48a1808a516a42cc20710b206c4115485b9aa635ac6b98d4b0cb209bc33891e524f6226c8bf81690431216637682dd03b2076c245880f1aa635ac6b983270cb209bc4b2928f0052019404f91431a91203e09782bb09c238e471f927d1bc91ade6b482bb1fc90b7616e8d608a57085434580c705124aec00440079c2a35447088e1f1c1a142c270800689bb38041358e0a842b137410a422b8b7616c42d485b71aca0aec71b421587da0ffc11582d31c2a031c703800907ea0c1c35b821528ce0cb4a2787b505761fb48af87ef108214ac8c794628a5704bc023852b0dd91fb66cd82e31cb51ed671582e31b090cb63539244842b381c35b83f507fe0c1c19683ed04560b4c063821512f20aec0688e35134e12848de4215818e0854376c1d903b611b40238028842b385470386b7025e0ffc19683ed04560b4c06385bb03b216c42d485b703b613f410a80290f5a513c2568e5304ae38da35bc3f507fe0c1c196822b1c2a031c7038d651aaa35246a9825702520b8c23781d903b61adc0148955015223c235bc09f0146299a196c22b1c2a) (ReplayFast.packedGroup 6 0x144c2828e471aaa37749a6802d1c5629c4482808b05321e9c3d59461101a36cc19581492879144e004805701461fe4910808b005a3542080c00701fe00b40808e5b1be621fc78641018cde4ab404587a72442470444f869d234e19240808ddd0d0237f2080c66f10fa39147358ecf1e4622dc2aa8eb106d6508a07fcd4f1aaa21fc6bd4081892e002402b80a3000e38740408ed91cf636546b280af25061e9c87887bb23ae394c07f810105be0b9c77081fd8d22486a07fcd951cf6001c6b28e1d25061e9c87891d71ca625a46b28d951dc223f476a80072506488444f927b095e3ada040c0ff092e002402b80a3000e07f433a80810a2600b404591d50f521e9c91091572382227c28c885b112a368c257932a90b7015c03d8d8110fa36a433a8e1d0cce007400386a723ce23bc34e4519801201ec70e850d0a3614644b48df68a3319d402b84930abe21f428c885b0e7a3bea42dc2331dba387425791731d8d14661198edd1c3a199c006801d07f616dc325847b08fa13642a2885b0a3209fc117836b11161bec5e38f1c91174164599485b9dba38743a58be08a3345cc75545138cea001c6a4885b0f521e9c8ab91c10922124c28985190a1a35a4257944d262e3582040c007010251340168d591a92355486384af1ad102061fa83ff060e020c00480810cea015c05180071c3a16ec2d885a90b6e075c04587a721e24704249855f1116362c6c39229230606b44638da90d1a486a463c08b0f4e43c48fd81cd1b1d222e33a800900ae028c003808b0f4e4704249855f21e20fd41ff83070106020470e81d724c6222c7458e470d4e4f9c0d68e9323f60734739488b800e475c373945883fb002402b80a3000e3a0c6b58d9b005a022c3d390f103fa37cc03d8e5b11131a0c44541fd9d06366c6b58009092e020c0c181fd010108ae16f921a83fb494c7828691032745cc70e40ff892e002402b80a3000e0ffc1fa81d723d24cb404587a90f4e45fc8e0822b08ce222416f830700f6090c07f8e831c7235ac6cd8df303fa4d3c15d80af0f1a187458a8193092503fe23380a30012015c003932d01161e9c3dd91c10cea124c4638d851aa6376c05780ff032606644ac8788918f028c00392ac84573b6473d822b10f238d2444c009118e020c14b82470146015c003932d01161e9c8e0888915124ab452e4a89a4363872444c00901060a5c123807b0146015c003932d1c3a022c3d391c10f5245fc00d8e831c7235ac6cd8df326aa4d3c929887d1d7e195c7828f0d11123c2252ecd8524c638fa4c3ce7b1b163a0c7458671125f146c8ea48c7800e028c041813f14e1125e004807f092e0fd403c83ff060e015c0038e1d018e231c72d8e2b1c8e4d346aa48c78012015c4638e8b1e0a38fc9a68d72918f4cb4004805701464cf43f6c67d245208fc1778d8a892f0fd4004807907fe01fc1838057000e387424b80c709361fb47458e471b164bf46ac47ed800e1fb46d18d9b1b0e4ac46c847ed90b61e9c91090f1113e1ef444993091e091ef672d8e6324f6393a24bc083001201fc1fa807907fe0c1c05181410f7a01e403e807f00ae001c24b8d6b1be6366c72d87ed17f5125e003805700fe01f403c862303ae231ca338a5d150a125c544892f1b0e36046d18d49031600b4936492f90b6143c3d391eb1cc5188e6cc8df11ad2395c42d802d015e0b8c31148c7803638743538667003a1a3c321807900fa01fc02b8007118e361c6c08d490cee00b404587a7244243c444f87c90d3a36a4477c6490de6369a463c07f000e216c3d390f123ae380a42dd2831aa11ef61fa800900f20ffc03f8307000e38747238d8b1ab239fc01692ff018e3a2a35bc68f0dc9001e70e8255118e001c35b892f09ba002403f8255118e001c49784dd00121adc03b807b07fe16c41fa85b711de09ec76c8df31b36261c3de8b33061a3c142be8f0d05ce216a4c3ced90a3625a478248ef918e001c35b8255125e1374004807700f639ec6c588ef0a363a2c4b4c69122e524be4978e8304ea38b2497c27b04da38e2003c0071a2d1ef635388c704aa0fec2db86b70d2224bc99988ef04f609b476c8d9b1be638e402f81250cce13740048d6b003a003401680af23ce08bc1b4836b1b961bec0da928b05be04043de87ab011123be46382551bc239ec741898704ea19d471684910cce13744268009014635643d7800d005a022447781b51b6d24be497827d04f639ca497cea51d05231e497800704aa30f426e8d17001201ec03e8075257e25a463588c71cf609847294c6b9b1609846c348c7801201d41fa807b07fe0c1c051851b18d6519c4634c6b827e2a125c1d4591c8d24be12a8c3d09ba002400383ff07ea075c5c186890d161a140408309097624ba26ec04b09b930f600388a10d162e0e32d8f2096670ffc1fa928b277a45c2450cd1d1c8e38b412d8d2089bb199c168822c800f2ccc7018071000e0954703800911421372599c0071c16097c703400783a6001a543c4f5240d29d68a18a4b82720022039c2ef0a36415c599400784aa0ffc1fa85a90b6e001c525806d00e201cc03783071bba37846c08ded04c6095c1718df31bb64afc98684611bee12e46d58dfb0aba146c6f4854d1875292e00381d903ae06a46ec48a185a22282003c0070f5b003402080088d9b0fb42d486cd0d96))))) (q (q (q (ReplayFast.packedGroup 6 0x22a60ec81db00ae017401482051c551fae04084db092e146407f846f16ee001c45487ea8a3338740ed811d0262038c28c914b0ac122a670e84f909b2001c3d4922122ae227c8d793491c9d125e07f846f16ee136c040800703b603ac90382af023a125c43c87ef24421fae04587bb80ba380a24bd207023a38740ed80eb05a211bc5bb80071c5a38ac02e867701161e9c91090f1113e224c28291a7092d136e07f846f0102020c70e802b006600c40178b77093a040224bc55b05be27e2080ce331b7e199c26e82d104620da414c40ff8102387407f86a70202125c0158033006200bc26d86cd89f2383226dc1db01d60b447198db10cca155c2444497800e38740ed86cd0f76125c08e80e5150e038c42d82af05a2210c26d8fe4892f1eec36680071c3a1fac02f808b0f52455c24b885b89b246bc30f4497800e017c04587a922fe38740ed80eb055e0b4443c849723ee3f923f5c0071c3a076c76a84f5150e04ec0758d95055e0b4402c8e3501161fac43c47bb8d9a001c09887bb0f5249e23ddc131000e38742dd85b10b5216dc0ed915722fe1eec70691af09b203ac15782d110f2125c71b47bb8262001c70e85bb0b6216a42db81db0cca13e424480eb0aaa0abc16888791c6e390402f86750c924c6a366ce1d0d4e001c006804d0092012c42d86cd09b203743dd9157235e3adc30f8e3302624ab242dc04b0092003400382af01b61eec8bf88791c011eee3dd81d903ae1ea4423808b011a04940d98e110cea124c2af9143035635fc0da8d808f77076c0eb805f00ba01647298d9506060442366c04b0092013400381d701d2047436687a90116023c02f805b036645546f646cd800e38748bf86cd1b7e38cc32682190d960d4c3318eca8d9b455c70e84971b864adc77286630d95125e003805f0116488444f887e8203001c70e81db1cf6017c080849701161ea48ab917f0a321584075804d00922c9473b8db708fa4adc2a28e8f244e1b322b0c4d909f246bc73b4519800e387415782d110f238b224bc1db092d040602f8e1d03b60474080802b0066039427c8e76820304740038e1d03b6040407280e309b213e415782d11cee46bc716884309b71e6443c4101823a19d40608007009a012c5928e771c5a040407482af10f21fa43f791c110821244249847b098e17ac29193168203013473b8675000e387427a8e7f1f1a469a07fc0810106387407f811d020239ec745805f0a3200ac26d451983b6039454384f90985136e33a80c1000e3874026804b164a39dc716928f1cfe13d407482af10f21fa43f791c11082136a080c11d1c3a16ec2d885a90b6e049409881010a32460c7798a87001a450a28cc675000e387428c861f240e03a4015804d00960abc719864d2885146633a805f0182001c019927b113622648ab91c109b7124424985170a224c5a080c0071c3a3b8476a84f5150e2dfc074802b00963adc1578e3524f6460443c40ff8102001c0ec81d701fe081c08084db0ac23b84338851924f6227c910808b011e015c9394519800e38740ec81db1d6e11b402680290a32015c9914561800e38740ed805f0cea475404587a9244245fc44f87bb10b621fc763856109f221e4445c2af01d521fe33a91a690b719d4003804d234e3b1a3ddc0071c3a146c285927b255a1eec026804b288d1eee30f81db0ab60394075813b0ddb0b447f2461f89ea13e475d44db840e001c70e81d903b600040158003006600c401785610a32459c2ad8077005211b4a238dbf05a2136c0758ecb09ea19249478eba8a3316ec2d885a90b6e076c71b85191d6d15860ed8ec70a3238fa2adc1db1b2214646c2410181fe02040038e1d03b639ec74586750202261c24bc02b0ab5040673d820700ee04048ea896d032b04ec8a1410183b2076c0158033005211b473b40ff8102001c70e83ff07ea076c18480ff00ba19dc0808e7b1d16225c6c58195092e47542adc033006239dc716851989f2144e16880ea892f075c4b6813b022d065602e800d00565172080c0ff0102387c33b805d000e38740ed82e5245222d409e87f70ff2187c32582af115e488436f808b005603ac27a84f911523aea07fc0810106001c70e81db1ca6398c02f92ad1c56199c26e82d100960a6411880eb06d613d47338e570c924a3a040c0070012028c02b8497010201dc08080ff1aaa394c731802d2602022c72b9221113e12bc3de40ff800e002404080770202125c289807500ae028c33b8195289a00b40178d591aca353c07f8d731a96497445b86491aba156c6bb41958cee002402b80a3000e022c3d3922121e2227c282819505ca39ec8ea896d095e469c73b41958012015c00386770146022c3d390f1048247043d483ff07ea01dc184807501de020c0eb8ee11bee119c8ea84930bd615840ca8117028e147c25793431d8d144e004805701463a0c6b58e5b28d63c12080ce1d0d4e0024040807500ee125c003851302023b6472d8df310fe4f9c78641018012015c00680a3000e04043fc92210116023ca26802d005e06cc3768d4a8203001c24b80810a263874353800900ea01dc90d93e70202394c6f687c91dd10406004808100ea01dc02b80a30201144e004807500ee015c16f81090a323b6472985130a09146600480570146119c28c8d6b1cb600b434192fa8a33002402b80a30106) (ReplayFast.packedGroup 6 0x64c7038081000e387424f8d65005a022c3d387ab21e2217446980571dc248a42968e5300ee24420c9c0810326144c25a944c8a27064c0188e011c3a0ba40c9803303b60b4436680ea892f00c401981db0962513471984f50a25064e02f82e90102001c70e81db0c3e064c24b84b109ea2a1c09d80eb023a0abc168808b0f4e470452e8abf1b22498c76344978326187c02f848b1c0e0ba404080071c3a125c26d85610f32022c3d391c114ba19cc44a891124c63bca339c05f000e022c3d491571c3a076c8ea86ed0cf60abc07584d909f24c1476345619c3a136c10380c1000e07640ed81d700ee4814014811d08da158402f800701161e9c8e087a922ae3bcc75d8fe50cf64c1432c91d50926131c28b931289b70a0c26e449780be0ffc1fa81d70612125c08b811d01161e9c87884da892f19cc245879923aa225448884971cad1e6609887988327020434281928f7b00748fa461f9c3a0204469861e8c731a1435383ff07ea46e495f86850d4e46dc004461f80be001c051808b0f4e47048788e071c3a020432d87bd0c3e1a2c3f5861d0cf635cc9a7863914b91fae2dd85b10b5216dc8ea87eb2306143425d8ef28fd7142c28d84bb1b311ef6004807703ae0ffc1fa8309022e020c25d81468ce719ec3418e628c3f122c5c1946726a1136e70f92291c050e4e0038e1d03b6039407184d9055e0b444058e2c86cf136444542e99c0e0034004804b009201340158081000e0ffc1fa82e906ce1a2c26d861f061a093c143839300be1ef433981bb0fd602343da87a7238229723f5cec71b2204949794673801a0024024802b1ba219cc6bf867b125d1ef67558d8f0a9319ec2a447b5832a06ec91187ee87273adc6e18e351b2a3a7432c812507251bb63d487a722fe4704248861d0cf646ec71f461f81020ba426d800d0056001c25d9143023a384470a85619c3e156e285943a89b702041b3868b03250d9e26d82e91c3a020400388d3001a394c0158e6306ce19ec6c38549824a24ba26dc2e91c3a020400384bb11a608cc015800d06ce125c6ca8d990ff6368a24bc05d0466049404587a721e24704914898925563b82174c4a90101094e32c8392832b1964976416382d20584526408181023862080c50d23a903fe8ab931901d5020604080831c3a076c07f846f04a6058c0158033006200bc5bb861f020203ac24d86ec82c7094c07f80811c3a058c1748497032a11bc2458b77009a217c75d4497810203fc129816305d211bc003849716ee0134024804b1cee152408e81252286364224bc08101fe094c0b182e9000e07640ed8497230a126c7f28ef31cfe395c326855a892f393c26d805d1cee3644092808b1cee519c2b042e99c3a187c060800703b6003402b807f00f203ac90387bd05a2047424d8e330116393c1748d9082c7094c07f8081000e38741ff83f503b611d40b18497001a015c03c83070f7a13d40638a8701d6047415782d101162afc71687b50ac11ef673f87eb1cad125e0b1825301fe020470e8497032b065472b805d0f7906561ff83f5018e065418347bd8cee1ef23f5cd99024a4cf444947bd800e38741ff83f5018e5174183449782c6192c23a825301fe02040038497094639fa24bc4db28ce125c02c85610cbf049404545618f4e4884878889f0a0a1ef224bcd87092e156e02e88b489b703bc8a18497023a04ec3388e5700ba263a0b1c25301fe11bc040807f16ee01242b0811d1c0e04940b191431afd058e32f811d08de2ddc025807f0c96001c09284970ab619c444d889f23ca45fc9108163011a450c26d465f80fe197c2518e7f0f3304946cc46739b6e04946bf4561800e03fc2378b7701020124025864b115201fc12980831c3a15843d4915722fe216c339865f09463f9499b88788ce749ec2518ef28ac311bc5bb80490096192c454807f0116016426d865f0ab749ec24b44db80b2128c6cc44978b7616c42d485b723060654779425381fe020400384db092e003402680490096156c2b08e070fd6197c2a4864b115249ec8d38e3f1ba219cc1c98f1d1d56094c16f88c7107a210c40687af0f320cbc0478219088e06cc8bd48c7a4f64adc7f38f18915300340eb889b113e455c8bf922108fa022c047805b0366058c8aa8daa82c7058c499454983ae38cc6df864d1d8e19c434e889f2442023c2a481b322aa37a23f5c00d009a1584025804908de001c70e88a91c6636fc6c8864d00b2022c3d4922122fe227c10c869d06a619cc3388ecb1d9e1fac76348a9801a158402580490a3e11bc04180071c3a231c8d784d9028a03a415788ef0f5248848bf889f10f249ec8d38db10ce64adc45448ef811601646c148c783ae210c3d7808b011e016402d81b322aa36020b1c163043122a671f8e451c821fae35386f30cc6479a2b0c1d7023a04c409392051b15156e24b800d0ab60474098812722d9156e24b800d09b603fc003855b0116023c02e805b03662dd46ee455b8102125c0258049009a004c26d80ff000e488444f855b0ac201745354561a442227c3d4915708de001c70e8e4f0f7a36cc353868f256e469c73386730cc639ac37986428ab738cc715864b0a3319dc34e449789b603fc2378081000e38740ec81db16ee125c26c84f90a321fac454808b0f521e9c8ab90f10ac246bc7198e4f040a224c01480790ab5)) (q (ReplayFast.packedGroup 6 0x2e325bfc53520812dde11a8b759e763fcc599c07104952c96152842300ae43f41694b1587c60bca54dc0f30be607aa544c32318212a1e16a8a8586b6101253ac423063a29ac626821d131129ae1928bba94cf0f248114a618a464f8252ec835089929363e983e4949703cc0f549f987661132066c40f233a033446883e1106a113a1f4c423043a0fa41be49a78ba6504a4c7c3f905b51c16382889093130a9416a498784da4d3a4b9c26124d925b633b89a6861f1664187496584de4d324acc6750d39195e2f190fe85db195c1764933863a5102488c51f122124be02f8490921317c487649058bea4e2247fc413270523f6016934a91f7108c9d248ef84ea4ab246ac0372465234e03192ae904f11ac413482588d6209229cc46b0a71134623484d09017105c40547eb8bea1faa3b6c4370ed913b620d84ec918f00fc98248b780d64d42454c03d256d228e2bc927690fb098c8eb406980d221f244bc44111a9225628d867b05ce1a8c36f42318cce08c2449c05325a9222e21093f88f670a3c3d9485f80a6487242dc441283d202e2e894328fef174494494328fdb171c209860522a650ba3f5c43d0ee91eee20d85d30fa6439c0f0939f21e91eb62e58161083607823ccc42502e61c741bc476d8bda4dc230fc5ed08621cb4a04861e8ddb102c19184488d9b1734a0946738bea438486d81e907161dd21f2c5d107c918e62f386048c47220430246218bc6230230fc3c908a118763b681e88b7717bc0c581e88b4318142b0d1930ee914be26385c90b410fa61fc83e9043a0b5227bc40f26fd13b62e981e283031b140c043e58196078a1c0c42b062a0a7c22483e507020bc2118c04b05a208c21efc4ed09ee16f21d0c663178d0e7e1d083df073d141602e85048a5b455c8bf91c48a5700fc32c847c8a2701bc0a581c5035d125e2ba873c87eb1d841c9c6190ef90bb61a9821885d34a5c11f42dd80ea046a0edc3d30525064e0368a4a8133196401f849680af0b7425580568103037c363407d8312376202bc07d000e07640ed82dd096e12f43d680571d063b6477680810132396c103802914ea366c094850d12ca02a448040998102431c53a8d9a810301c40368e5b218e366a02bc00700ae144c0038e1d03b6020416880e281030024051808080af001c02b80090146025c040c09914e1015e0038e1d07fe16c41fa85b703b6144c07180e5055e136435e83930102015c038806d00de064c18393e70afa14bc326852b1d6e3aec72790c71b2102060ed80e509b2038c15781d911da020401482ed0c9614ac484914305d10bb6484914305d902068a180808a5700fc31043939c5a39dc01f83928103081c1fa81d72862517c04089ab11fe24fca3380f11b150206488889501023b54779806b112d144e054809703b2076c4b989710051125e95b835325c10d9e341806b21e2397a03ec07d0982345a0c9c00706ce38740ed80e305a2064a1b3c5bb0b6216a42db8e631de63b8486391828327519c1ff83f50612064c17482ed047a1fa48789229131204a46c342ed9d7604a46c842e99fca04a46c242dd80fa345a11ec03f0cb246ea0c9c1d7022e2a1448888950a363b52040ce571b0e143c731407d810201f42528e1d01020ba403e84970962064c70380071d6e08f400480a300ae022c3d390f10a5616c40c985a90b7616dc70e808105d201f42588eb7047a359470384970146001c004805701161ea48bf93251c6e1e9c878865b0c723b843f693391ca508f60038e1d03b613d4543813b01d604746ca82d100b208f471a407d832601f4708423d8062022c3d4915703b62afc1b3930480fb08f41748081000e11bc5bb849f00fa0b748a1811d0f7638342378b7703b60764014820505da00cc04587a922ae517430e847b09b203ac1578abf1c010bb62898e4e85bb11bc1748b7705ba017402c8d8685bb0fd423782e916ee0ffc1838e0703b6076403e8029040a0b7411e8081093e1a2400386e505d9144e0ed8e2b0a260d9c55f407d847a020470e849f08de0ba45bb8e07000e0ffc1fa81db00ae01f403c8799060e14b4a3382ed09ba0b4414680eb09b2187c019808b0f521e9c8ab90f108f211ec2b085450c3a489c11f8e6e8c3f37a47278ec71d3219f445b4561806611ec30e8655047e399a296c68924350bb63cc852d05da3aec4c48033267914b60ed8e3f1d8e00c455f808b055e1ea40759157260d0bb60ed82ed055e03ac26c851324521fdc3fc885d244214b4045850f00663642289ce2b1c9e00c43dc930485db04f47158abf1c9d08f60c98e0705d238740408083000e0ffc1fa8009014600742b0851305da2ddc03c849f047a0c1c0a091e90122519ca368a8511463522176c00705d2381c0c980090146158402b8e1d0102020c6b2802d01161e9c87882ed0a5701dc729922911a63b82176c0a307fe0fd46ca81410c723b84488830d259108f600382e91c0e064c00480a30ac2144c02b801d0102020c1ff83f516ee01f403c849f060e0504a26808b0f5214ac1768d551a9e352411e8d5c85db075c30f8e4f1bba361c23284e1015e23ec53082ed1535187e339861f1bd2188c6c0452b8012028c0038e1d051a4afc29546739d32363c311c4e114cd187e1c3823d1b22138454d456180ae007476a8b7700fa01e43114513a37a136400480570146) (q (ReplayFast.packedGroup 6 0x4062244c489265201341694f23a5523c8a798c9050e5e32ca113c2a50d16089c6a44e8b8846089474542278846470c95f822705a93ca6211871b0d821da2791ccb3177637941db90069de7032c0ef4de586363132635cde51de631ac21f84431b1f2d64647872f1b1e2412727c08503120ed47e18e4f1e793c263e890e11e113c8620d83e498d737946358cd69e3b03d46634f0d883643e2635cef308824ffc1e783cd15863c6418d8f0d280231aa786cef308824ffc1e78f19079a2b0c7868f049e333c4c6124f0da7fe0f3c1e68ef308822b0c22a83f3023a2b3c0368f0d1a423c4e59b834d15b53c366128b4d063603c47d44ef39bca3bcc66b4f099536331a68ccf3b1a323d0c87d826f06b63cda567c4231dd22b3a657c72d195d2b3e56780ac963f3eb484c81251ed52b0e58f8ac3069a2e726f0c41b1bc1394e468875e9aef0b2c202406f9e120f341e7806f189a3b64729806d1f2235dc0788d21169901be03780751e193c2621183cd079e04747898f191e120b4c16b91ab189a3b6477b8f91257e46fc6bb4f09823a48547748f09171a309456d8b37010a06247984f19879e0f34789811d044a02b46268e539e0a3b645618b9d1ca62c7a789c11d22aa06a4056801f02223c366268f099e0a3b646bb8f909e0b348418d912b15e13c060fb807503f13bee46290db0ed93bde7f98f9105de404a779c4231ddb1df422e4ee9808202b2772cee11a4e09e469b4ee19a4639d413e8e849dbb46ac90a82d89db30c6c5dd4ed58e5e2412767c6dd20950936119824d16ea1a2c13e900e9d573a94969806f001e004475581ae9d9702141da8f3c9d8701b476180ac9d8f106c87c87db27b13b0e00781109d7f455403780ac8a87150c2de48cd8bde10f43b6819911993aee75d827104ca3f6a75dcf3904b23cda75bc43b27613ac636e8cf49d5717ec5fd4ea583e63a8603692909c9f108c03780ad044a393a74ec72f20a53a6603781ae9bb7106c6ed4e9387722be2745c04105a53a0e211845c9cff110422c4e7b861a4a841834e7780e24932739cb71196a1cbc48280f319ed39be1e490069bcb111c6f24e6b888643ea731c1890739397e2fa91a29cb7173c271875c9bcb37446b08a6b14ea342415291090d5a103c6f24e5788560ec42264e5383123f02727c04306e9392e206844e9c8f0fe41be4e45881e1d6a720c78120451d063a08e289c7f2cac6858bca9c731cbc61240a181422a247164e378e5224125fec3e528262ff271ac5f11809028671680a11ac229ac53a82a50d5a1b14206910919d203041f285d10fae214c719ca6119e938c60f185950b9a1dd43978caa9c5b1e1480c43e387c61dca525ca4b03c530fe2f88c3e9c572ebc39785f10ee9387e10e82d6814302842068cb508620ecc397844d105e436c3ba85f119ed38462918cf483cf03c40f34d739ae61b32705c4252751380e6b983e49bfb03247b94dfb8f0a408a6f4cc110d9a33fa6ecccf7105e438454d4dc7881a0f92050c75901420f443c08a6b203136a62f893849b472e749b68bae9aef2e340788b1e9a5b07340fb4a4b8b2a1dd24fccdc717cd265e54d8c04814337a46d18a4b1bd2368c1918be70862103c4fc8dd91bd235dc6d1832309da04840958be7132a265c3ac878107663eac6968f611b5202846ac4da38862103c22788310fa620bc86d8dab26da368a6fbc7d3064636da4fcc7d3106227e2525c323149536a60b9833b1b5137ce106837a9be3082c6a84de99bb20a942078de90eb237426e1c4311b8537b6875917714b137862e98de09bd329ac53a91090d5a37962e980c11bc31d7489984ec9bbb1ab49734ddba1ce1f4c21185d30f7613b43ae83f9270d37663ac8d611ba31e0c80c42a98eae0aa420241e7a1c2200c0f388229b9724245b34dc7a78a2caa685c5f51a15370e46288d11b7f19cc52e4dbb83424a926bbc7590f0235dc8114db79062113a6d9c9a7165536c64d38bca9b57269c5f34da9833a4ee26d1c9a71809367e198882287c70f8c175839a9b37439c3ae4d9983b20cec87d4d958ba6106c6c581e087470bc41f183a29ab3043c6ac4d91a1023f5c1c3909c91971c244654d8f81e6331a6c5d13321e9361e40087d69b0b0f9464d4d83844a48226c0c1f9016e2fea69ecb4d194a17cc69e4d7f8e3e0dea69ecb4d1a7a07aa525cd39081e2f9c6028b2b076617cc22690e3149535ee1e483b315e135de1e383b3173935ce887844e94972cac5258c049adf0f1c1e48ac29ad710b42178b369ad3069c0fb4d6587922b6a6b0c31d1899350e1fc83eb07fe350a6aec3f907d60dda6acc10d00511bee19e86fa9aab2f9c1d88ad09aa728dc51d86429aa30cec0144d4b9a961f7a0f3c2f1071a079a6a7c8311a971f4c4d34d49861234a41864d43a2363f842024d3d994a03cc5a64d39885e10ac5a64d35863a0c8c5e54d318096486268ac42d1a2934b62078be7181610ac88884f6949710bc5254d2980ee4932066c323019934966178b9f06363e445cf8c2f191e5004690c23506363fca68ec31b1f21346e8d48f73201a048c7c84d1588563092688c12d1ee5343e19e84049a1703c40f54ce387ca338a4c7c98f06f92a1e2118a8698d73e4461ecc3d187e03cc59b4ba787ca2e9a61ec0f101ea2d9a5fdc1f703f201d408a4be1809a12225c1c325063a) (ReplayFast.packedGroup 6 0x2e021c7caf1010a2e721c0c0c1070211047764381800e079c56d813307020e3c6b589f910010e3e6178bf319b2323c5ac843b053e10641c7438183ce02841e88d188267001c0f38adb079e0f3478c8bbb070202140998b7716992b6e15383cd04751f2e356876883872f2c56d8b8d188a02140b086cd0f96070a4f6c9ed1795361e43985669ae715042de4d559aaa2fca6b7c40b089d34d63f08d258f9a06fa500ca01140600a253ad02110b61cf21c7c0f11a1624143ef87e30f62201c1c782f093f335ac205844f105e43844fc8a751b9527e659b8adb1cbe30924f6c43b13f1200e1ba866b06f108ee69a823b185d20065f98c13081e1b5c8718e3e8ffb23743bc47bf810a2ef2099c0f1087629d45dd87bf010a04ca1c0caf115721cbc078890485ef10f454d423b863a0c5c5f941e7847610940f38007189a30f46c5841701920a7c17b880107011e5646e87e50b750d8e86d87ea8477079c00383631ac208ec69a8795000e304c14f82f710063a0c67b43638ba608ec3ca90cd04761e540038d35085a103436b8363105d1e560038d35081a313c6d887d310621b5e218844e8477001c1a1823b19b230bc5f9841b019227b44d3423b83ce001c20e8c4d187a08ec6098d61082e0a7c1c082f706621ff465a423b989a10740f386d71b1508e611d82390f29299e03a81a88ffb10cc41142f7882e1f443fe81dd05ee0b0a1c0c41706ee0de4106815507012006198843b10450f8e21990db103a0f8c41146d7853e032420b8007187a269c3e887d710020b0c1068cb306ee10cc6cf43819b0e077217bc1551be50b1e03680ac83cf0bdc38e81e7000e0d0c1c086d714ce35bc69280c9082e2be466782c70b5135be1c080f5198e349621680c91af63492533c0c9082e1c741a180a1199e1b344f6cf1d058d1b5e003838117e6302c050840d1a6a10b4568844f221e16a21c0cc2f179631142068d35086235ca17bc1e71d8e1bf40038ecb1ade38c4064841706860b1c4d38b1119b21e0453342c788760a7c18b87d10fae1f4c3d0880310461f04400883105ee0bc41018133058e0b0c36d86d700ba096c329803104321fa4878824106720e044f6878a9c63001c37e81e71ade3b2c07a8e309d972fcc6098bcb081a34d4216844f21ee43d2763c007014233645f989a70fa2200c5f98c2f062e0a7c745ccc71d0710ec07a940a9ca7137c4634e399c721dd2723c44103f138ce0b08ec683830f2c0e04e31959e33da1b1d0db1b5230120f3c41d1cfe079c1b1871d000e37a621d8b6f14ea1f446f443639b161c7462286cd0fa2438459b843d06c5362e0038c108ad71ccc29b81990ad5079e20e8e7f03cd35963d088dc987b0c5c6084acf9b16269a0f3ce310dfa001c21d8acf187a27e47198d6508320a7c18b81e7118a4f7a719ced516e1361e6c382c293f338fc3f288dd13f138c637e80071add387e22090d484e709cc83a4db38fb6394a6b7cc4f1b1636c26b2cd8b1b6535860648c1298d703245954acf996a36ac5a687d1087629d68708d0a86c730f452c42a7854e0c5c18d8b80854f2e341908bca8387070c56d406f9b5233d2003cc6b000e0fa46358d61054e1ab40378423054a087416980c11ade29d488a8363159e1f5c4298ce90ba238ca6b0cc6b000e0fa46b78c6b1ac2103453a911506c635921f4c78510ed0a9e08e806f14ea31ac88a821d08460fa41538e1e94eb31ac3a98e3114ea1ab402b87610d8a1c74003836319ae35ec811835f21f610a47414e3198d629d4362800719ae35847234d25881a1134417883121b61f4c7184a7598d6108c037821d1312349453a4e83881a2b3c727d10f089929d66b78a751c8f31ac38e8363081a359656787d310621144227842d1ac935be0038cd6854f01241534d258302001c3c2461d8e6614dc2f7861c9a4310d47844ce38f0a45622d4c5cd0b512b3e2068acf0b9a338a535ca6b19ad01be1b1806f000e0f6268ccc2f1e3a34925c1cb8320c64edc7ad4b839e6e09a413a905490af17c442b4acf881a338c0f083e502c22bfa543c5cd081a16a60b081e0849b36a4663406f823a01bc12683630b52001c5438d6f14d6401a543cb9f15f23b2c64745a9854a2b3c0368071060d0d8e00380a119ad093603783f1088609341b18d6f200e0c945614363800e04745cf8af9191e393c5ac424d80de110c1f8800718d6108c0508799173e323c6678b590b9a093488a8379197e055406581df278e1f42126cc8f0e2e0edc397900720421cec3438695203a098c7fa422787f20d8c16a406f800e01bc8038227014235ba113c06f173e30bc647824d1a4101be5c18b9f063630ba003c42318d6001c1e68459079a108c1f883f32752117a003cbbb18d63c8c037843f054a089435d86c10d5a1d4c00390fb06b60cf411391c3236a46fa113cc6b1e4601bc21f82a5044a1ab40038753164a0f3c08e8309241e089c03b8ee91e0a3462112c75308462a1c16a85a906d61dba037cbbb1e460f3c7a58de51e463a0c7038f35079e31ac3a984231d4a0894037876106b6010c7238e8a9e9737941198b751e0b021458742259e46379479a83cf1d4a01bc112804105ad3a9679d8f05010a2b6a037cf23079e04749698ea500dd3a0e79a8e829aef3d7c83d825b20d10d6e211835b1aed3cde7a5825d1ea53cd679184551bca)))) (q (q (ReplayFast.packedGroup 6 0x20040648007132e0f4c641829f082e0be24cbc4211cfd200621d843718490be65878cb302be0ccc60742c3882e1f4c3ff82c30f61079e0f382f91ce50b0e0ee834905850be617c81e716562f9c0038bdb086a448c3ef899685f3079c4d38e4105f1079e4008c6b03ce304a692cd250fa931ae4008007083635846338bdb064631aa716c3bf17e5358620d8e2d16f710c4588d12310622b461df844c817302e45bd4a75883638fa400c801000e11045688d61190a104c65a8333075a1cbc21b8a7507a62c440af81dd0fa2436c40e83e310461dcc1cd8c4f053a1b4c9ae4a75996a10dc3978c85075a29d464283330826304c5888ec702be07743e887d51046205c9fa4ec7990a2c441d590069d0710dc1aa82b11045303e3ec81dc96ef242463b4ad196ee001c5ed8be70e160eb4568885b181e1ccc9f84de5886e1cdc906876c9bb305640b2879696ef001c6ec8b7697030f0c1d68af096ef31745bb8c7695a3001c5f38bdb15a2104c6f2815f06661c2c69c480190022e025d7ce83175d3a963338045045d3a4e8898b4087c30a946fe88d70fbe37b217cc00717b62d044d3843d0fa2438454d8c7685eb0be41f082f49cdf1f6c46891409c97449c9d84e418fb623448894e3f8fa6439c87c835121e937962e98de49a531a2c6944801977a001c5c9870b100138d620985cd02d20782716cdd917e538ae4188e11885611326fec41b0ba61f4c873912e9bdb10f46f64de591fe269c5684dd98e162b3a6e5c41b0ba644c26d9c5d327024f126d8d20905a536ae0a683409af71f4c0f04d6b80a64b626aac8170fc1353e32e87209a73451c1ac4caf802200640564bb38ba6106c6d984ec96eb0b6416a86cd80964ba2050ced91bca2e32003c6cd0142001c78e83cd07023dcc0648c1081430284366c007151238b2050c0a1023a001c78e83cd070234e2099c44308b1028609980a116ea110c2128007283e0f3ca03873d17661b348108c038e5e32ba366c6cd18212ece38e817318062ae2366ccb3086e353c46b87d30d9a0edc5d94d4f876e38aa6a5c1271e750d8e1b1882e9a7327e47828f3a96cf4f145b34d198e5e4dea374c42b0e5e17c43744b7596ea2dba687c307061a331ea2591e6980713741bd4bfd861a0c2403b9204973b38446744b7599ea03cc7984673886e19cc3e84ac38bea10f40f44ab9884a1c742ee876e94b310f433947bf887a2962050c0071572304c05081e795863362050cab90142001c1e783cd1c7e1efc0f38f3a95732dd455c878120320c8c6638b77191d2ae65fe8b7501420f341e78007023a343c5ce808515712e765ce8ed497fb2dd405083cd1c692dd60038c0517ce4db446b90e70fa62dd42e9841b26fa43e42768bfd0dfa1d74605815501821ab4240838f8bb6140c2d9855c81430e3c78e8cd901422c440038c13064639ba1c7cf1d1806001c69c8f1d071e27b66bd8e4a871f3c74099838f0886001c08e90070646323c66384370be203244d38acf1eea1f4437e89ed21b6038c90c8d190eed34e66aa8eca808f27e4056804709fd300e78e80a1191e3c7400380a117e6331c5bbc9a716ee1f421c7c38f180633640508b1116e2001c6098323081610bc1e48dd9089134866e5804506e9300e1c78b71000e32d478e83cf079a2c445de8e3f18052b0e1918dd095732b0c79d438f871e352c1d2800715722f9c6478d391b552ae61c78ab9000e348269ccd39221e1bb2690cdb11ba23b1c191834d16b131ae6a786d6957302846908b58871f352c1e683cf000e36c47528ab9071e3cec08e8ac393f237f255cc3cf079a04cc56180071d4a36c421f811d1ad62ae463580851ee627e479d4d6b883235ac79a4c03823a06240428fc118063cea6bdcd7b1d25348664780071a422fca6a5cf131e3a352c5a68b5915720ec47204e4b9af6323a6a5cf131e3a001c6a58be71b56323c21887d3064620c47254d4b9e463cdc8038ec71a96397a79bc4350ce63cd63e889a69e4710d45f98d5515a2103c22690e31cbd3c760998f19883a47e2789c0071e2643540998007087e3c4e0508bf3191e2d64690cd21134d3c263598ce89e0b2c3c0428bba9dab2bc49b68b0695132a2466b4ecb97e62f9c602840f086217c422690cf26d53b1e57c832315a13aae36980ef06153a9656183211b6138fe6098321177938d61908d0e9c63198c3644df38412081c1844de9a1d610f42fa90de9b970dd4401822c9b632b44595834d17cd367e33386c89b171d5c8ed4d6ba1b635ac36990ea9ad710d487090db14b20e440778823053a0c326b2c25100f60c1a68cc6d328550e4621b85f50fd60e440f44d0f9b462e766b289a696ef17c49b74b75800e304c5f390f5118a436c71a936a95b71d5468749ed8092012c1bd4801959e2ef21c0cbbb06423042128c30d04a20c1a0f3c11d13f235847b941c3801a0452099c1330f0a001c0f38adb203104ce00381e715b604741e783cd026611540e1808316ea3aac6598bbb046a3c4a0e1cbbb1e963a92099c1e7079a0f3c0998425000e21dc1d281c308ba11046f44133800e079c56d8133083a3742099c00703ce2b6c6e88381000e079c56d83cf079a04cc7b989ed019220024f6c441023a3aac79d4133800e04cc06489ec8703001c0f38adb070237423dfc7bf162127e67748041002e038a400cad1010a) (ReplayFast.packedGroup 6 0x433c9e242f9800e1b0c35e843d0dda1024226882f1062438486d87d30fd61cbc17c46ed99b236cc64746c38d862cac63346c3877e0eb464746bd96822d644cb8b71082610c422690f71d250be65a682f902421efa315c431222d0be62768cb4844313a412680b90442109c3c18cb30886001c17c862b07a90be612684e90172088421387831966110c00382f90c573a74a0f873c85f320148114245888618dc31e86e11be5088605c824d054a0be488c844303ae13a43c2862b0ea61b1435d8405048a001c37682a505a6087c102844303ae04746ac8cb30a6a2e74381814d21223e1c110812b1b220a2c7b2462b8172093415282f92232110c4ec8007017209342748785054a0be4169821f040a214c22181d71ab21c0c1108a4b227108861108205023a0a0440b8535173a42447c3812b1ec90be60eb824d088602e4152862b0ea6101427480070f0a060417c86bb0d8208c412281d708861d4c202811d241214d45ce8769009a01247f28fbd214e1dac85c854d0bba27ba315c4e9049a110c05c82a5103a26244ec8989000e214c0eb84430f0228dc152862b19661b0c07086bd1ab21c0c40b864322721a3474e481d81720934274878108860a9440e916b060e0a0489b912d19661cbc58f481d8172087c003824d09d204740eb8443146e214c152881d1ab244e43818a4ba25a13a43c08e9d196509168b58245060d27be1a98c7a93b345ac18386a7048b09143704853938627bc51f89d9082610c46fe83a7264d2076087810d0886075c1528221043e03940148703102d206680c8fa1024a3d22315c44303ae04749048535173a004410f8eff0c56262240bc2a5048a0c0c32186bd0d551c0e3aa833f08091bb631f8027068113a612680b909d2107c9ba843f000e1df464182a508261bb438187d70fa208ec6c247d7a1c2436c6f6470388262d345b0843706660eb439783e50fa2436c40e877307361b4c11991388ddb104c36291152232262437e80c1041a167411d8cb28b3b104c5a6843706660eb439783571026206486d87a1149513a60038c83000e02e41268af9083e075c21f82a50ea610146028331280e104c5c084e907ca1bb46c28aff0e5e030421b815f11fe0b4c2ca820d0eea44ec1aa44e9800e02e41268af9083e075c21f82a50ea6101460283310faa205c3eb88530fa2436c20f94071702104c3818b9d26da337c58380cb02be13a41aa86ad041a2622274c43719be174439784e90b3a1dd2381c7d5102e1f5c4298b810826326c57880cb02be0d5410689890d5a1c0a3b4c6f5266a343c008920885f326243b4915904421bd417c4c05883e075c21f82a50ea6101419886c5222a44644c486fd01820834641841f280e104c60288131032436c3d081dd02be3b52602c413087e44fc1ab4be78bda17c46784af9800e2be4642841f1b96436c63b936d18b92be620f940715f2104c6848c0f161d2be620f94070fa2436c57c85f126d62f9a57ccc1319ed20ae3be93a28dd310245d7424d989a09340788f30849b2dbc60280b915f2001c126882b182e317418e86e890572004204882b184a0e9c3978e11105e436c61f93da9057102418e844f105e436c6d48409077e32941f1c33307c509362138801000e30bc6338c8f08260ccc1d683e30fa2204c1f28cbf0d8a445437e8357041a0b5414e882b04992be6602800715f2334c6278c1699a7301457c831d000e334c62e86e987661ba2669cc051002334c57ccaf9185d380e18e840d1c05313e6278e83881a2dea669c31d081a113c418882f21b636a4873911319ed2be60038c6719b2444c2e98e7f118a233c66790db0f423adc47f8cd30b062be273fce3522664e3a720c41b1c8139ce1de8e4f11fd390646b88df14eb29d452e4295840a081c14a4e3f8dce4252402c805190530165dd8007180a320a71cc4c70a461472602c0b9083e31ac6028b811c7204743738b9d0a6a38b481d4e39900202e488a86fd189a32cc67a872f26f636a269cc1691a7138b67588c4c9ac305ec0b08fb2980b1df46024c6b8882447261ec18f1bc9304e2e99359160d303e0af90f8980b02e45f9c441083e11721f1c72f07c52f9e65a8af11797174c9ac4baf88622b425c6c82f14c3436c9d8423b8e5e08ea05ccc1101721e1453046e98dd231da5bbc3d51bf52a2629a8f7894c302e45449018932f0efc5ac480599ae0ef4587423b886e0eb419985f50fd624149fb88d901de0a7441093bf060d079e077890481732eec0f3823b000e320c21094070192105c05c8b0f02be0f0c0ee87d10faa205c65983331d0502e621f80c9084211642108753023a0f4c7b980b91f62057c5874703993632942e88a608ddb0f940ee815f15fd08ee608823b187a313211dc007190608ec62646898e061c3431242c382d21c3c1ac42a78d12190a11dc29f047610ec16187df1a162dba11dc007054e08ec3768bdb17962fcc209842d180a20147168448900b20bc86d842d1b511bb61538805185e001c60b83bf08621bb4417883121b61f4ca0985951c712016402800716ed2016153823b0876201414f82c31062105c4cb4805854e08ec14f843b058620147454b2b876631724cbc3bf08910b0e06482c2854f0a9c60846f38de6508c39d42f98bba1c92153c00701920be45c98b8d054e0a7c21d82c3100a2eba17cc1e7189a)) (q (ReplayFast.packedGroup 6 0x3eac74d927b23e23ab27d5c46f0eae16e43aa84030b5e169c1028fab0dee190c3478fb31f7b1d247684fb3a4f61d2478f4fab8cce19ac7d586770e9639a27d5c8b11da71d2c78b4ba78eae3b4c25b8fa90dce0b7c7d58ba7227a3e8a5d3cba7234e3ae25d3c755174e1fe44258f5f0abe21fc3a492991da13eae7d491a71d353ea633a86771ca93e8e3a48e6c9da73b4c771927b096e3ae2769ced310fe12dc7644ed38cea49ec34e8647096e3e347288ec50ff63b4c1fa8ebc9f1b192c3248ecc9f0f1a0c12b88d321e608f279ac4211e693de615e91ba80c7018c13182e305d13dd626f86510922000423d42e98cee0ba23fec5f50876468436e87e50ff934960b08d250b513cb621885c51e593db621785e9233538461d98e109ed717e422081f69dd300cc328847c8fe70a0477446cd86d61b32194c7f306513d964ad895d074e255a334c02d04c219a253cc03114f13d8602e826101153d7e34191ec9e7b3f7c7fa825b1e79086e01f821a8daf10c42f694090dad3d6e1d783b115892be657c8c829ea7179c2b04f4b81be0b5a1c0c44107013cde0c4843515093cd63bd876a931f108c10e898e987b0ccc61e4f31879e4ffa796c40f0c721684441888d21ce20d4722874708993c8e45e8e448d7317fc3c246ab8d721aaa38cc6bf0e321dba568c40915a13c762ff8f138f0a0602784c5e30c093c1620981e0935301dc4d441ed887a07b277fc43b0b4115ae2f7856a9de7174477945a584c616925f3c5e717cd36a621d8da885db00ec1764ee58cba50d21ffc413285d0fb61ff80570d5a0fb416c42b980d60ae2770c075259d3b6601f931490cb17b44324ed5886e4dda765c43727ed1a0603586809d8f10c49d04485890a14f40144e9d886e306a0cfc40d033d3a662f391950c093a4e20b81e29d1710a42024e638fa6352a6cdc40f1b35397e4058bde833f393c0f1416d82da067a5cfc0f1173d337e899919c8f771eec27683f921b1323e34b8642825317a43e887d321c2220c0f581290c0d047e08f8c8f1e5e04ac7b64b1b89f22c6a642cc8519be3cbc0988f969c7312742ae4df3884a1dba6f6d39311b915862b086069ba3179c9ed4dcb8bce10c48cd4da389ca3de269ec2051a79360e21182d51b060b626c8c319111d363e99484c297072e0c1b28e851a4609a47244d8588624a4a6aacd551dc102ee05d840499ef0fe46a44a5fa84a297a29ec53d19ed35a679d900f04d23fca6aacee504ee09ec753467d85ca19f26a8c0c11a9710340f14d3d84120b52688c5c30b8230da36bc40f0dad15063568056833f15040cf4aa58b8617045524809887a2f0233ec67d1011343e8718d6e844f108c11347f7882e0c7c3fb4d0b92a20c8c4ae4c77884a509c3b745a18bce1682627cc77189d150e19d83fd067a150a652c2051949037606e802899ef0cec95c4cf18cce1e4a0cfc33b033d337e642812502523d0266ccc2907ca2a02669c7d303c532d60548144994b081c1494be18fa6202a58dc66517c1010e021837c96332c6c1e383b31631323e09281211e5932167c88d4b20192a162f4941503d10d961b28a8498f715e40fb4c7798ee3de40958f4098ef04bc0988f2c98cf0f4447d4c4fa01a344479d4c3fa23635442024c1385ce0b8c8004c0f8c66189c38f4c058bd210bc5dec6070fba07aa5d3c263116d2e7e21c8bc096372c6c1db8b44973b10cc9ce4b938bd210bca0b4b81905a18225bdc01725992dc600c800d02fd223e218888f27612d9e1d4939a91570ccc209815f1cbe35541aa42f988361f4c87384ed1156030417c46c38e1e1b0a5acc9ef0666292c40f45bb831634d42dd4b2b8ba223fa588c7d111fd299e1998a4a8f7b19ac39047b580661ed22cec59d0f7a190a0e1cb1114cd047e7b98f3b023e3e42007c00f0385072e0e581f6963f003c0068112962b32bc74c40ad808a02b2588c01f003204423dec7bd00460442583c0ab05251e562f880f50f2929ae20985cd26c9112e11a83b7162a4e7220ac415275d01be225806f105d214e447876c8ea34de43a84805833237921f0c3a908764e6a1c0c5fb1ad1028600380a1190502e620f843f07c102861c080a10302047442940a1817202845358cd7100a3422050c381017240649d180a08477104c11d406fa1b601ba57fc43b1a152be65dd820f18210e0605c8381203102e612a80b895e3103c3ae4415882a0f8a37bc6930ded28de72f87e1104228da525c29f08221ec251bc72f13df0ccc1d58e628f2b1b7471c475f882a1d7a1a5c43d0f2a4ec2162c7ff0f620d2c16249d99a123c246084181884e06024cbc27f05a5093610f824c90a714d45ce9040903b109c202481788262c42402d12310620efc22847698bb6120428147038cce1b1a361c4131a7238d22cec02100360442274c01f0032045217cc6ad05ad093607082d284431be42a083408173093411082f9000e2e4c20980b9054a13a45d387d121b6368a274c4270d8a2dd488a42f984422ef40038b9308260be45bd8b9e85f302e4415824c8443093405c800709d2088417c86c31b1e16745a08c5d081a1af63768e108b3b10c4204844d105e20c43e990db21c20f942ce8a9b16ce34f22cec427054a2d84362911513120b6437e820d0182167217cc4e90442001c6e886bd087a1b0c17c8c8518ce317420d844d0ddb) (q (ReplayFast.packedGroup 6 0xfdc1848d2304c608c2153c2050cc20a9a118c2e5170d01a6118806904fe0a0c10287010cd613223b9c05b03724c82264ce1b099238823a3c6951d3e3f8476d42318462384a382c03325791c063ab875508de323a2aaced31d510a3e45287050d6908c6118828f00d209fc3a18d46846301a414182310eaa1554337867f0e763c3a2acd1d1091d1556034828304fe08c4753805f04aa1554335866d1e163b043a380331e1e1c042af85791c7a21146fa455580d20a0c13f82311d4e017c3aa85551d8215647858747117e3c3a2acc03300d20a0c13f8ea704aa1d5c3aa87530f7a1c7c10e83730a8a37340dd808d0f52455c77484791e061364367455580d20a0c13f8ea70eaa1d4c7d986951bc63c3a118c06904623ecc34a85550e961d246078f248aab01a41188fb30d2a09fc2aa8eb2846301a413f8eb50ee601a413f82310ab21d0c793455980be01a412a87550ea619ac2ac83730f9e4c843d491570e3e151428c47cf837606e46d688a30e92375a2acc7550ea61ef2118c7731d9a08c40d981bb037237046f5855922f108c63b98ecd1cf219d402f825504621f3c71e4231909a212c3d7889f011a23f4458802f1ac63b146e0837304611f3e2af80690e023ef23b9c06904fe1322380c75524e913263a58eb4892f407473480b50e8a39b205ac755099101a605a8e0480a7014c2578e5880a74074734864900be3ecc029928f12b204c47328899113e1a348e092211cda01a4045808f1bbe00bc0d98db506d2155c90b40b58e022264878828f134602d46918def04aa40746a087451a8a1d5424b912d1a5e4b7c69f4701851e268c05a8def0cee095480e8d410c921a72264c6930aea1ce205ac9a3203a37bc05a90f11132132412a89a30e0225b43fc922100ba19a43ab87530f9e1d146bc87731e2d1f3e6f780b521e2226412a84c900ba268c380896d0ff24884334884b1ebe157c39e87570ea641246be877385a2367a380c05d203a3a443a28e97174e3a5228cc64b230d132605a90f1113237bc33b89a304aa407426485190d391ade3a290488a33192424e8ee68993268c80e80b521e2226428c8dee816b268c3aa87531fbe02d471041878eae1ada05ac9a31bde39c4704805d0a32227c91086691136455c44c8f8d0a0a0b8412a922910fa19dc120843303fe0e943a2905708ca00cc8d7918711524c84380878b099202d446e8772816b1f3c05a81bf030e1e3228ccf8d04aa146282bc7551da244b4764501d8eaa1d4c7ef4e719ce2382274bc7530c921d1474a868d1d2e3a343be928f0c323a027ebce950dde3a42738c05d1bde19dc4d18255245212bc7eb8ef5026239c41b583691e36374c324802f1feb1a749388f609ce30174914887d1b4a19b4236867704821d5c2dc84030b5e169c1028e711e3e1bdc771900f0cd2023c6ba82311e2a25b444c91c11ebe063c6fc80751fe9403e3d391c124723d7a738c05d24521d543a987451ce13fd602e8231016e3c548c2896d0296227c6e99221005e022a7ebcfd71bdd3f9e6c08c4e9fbf0dac3de4fd7a3be1412738c7bd1e3537be4d1828d1c3526ce1578fb300ba3a143478f0709363bbc098813c9347268c147829893471a7c1028661054e268c75a87570eaa3ecc32189b31d7200cc73e82550eaa1cec72a805d1dd649243fc9221011604c425d8ed693672e9c4d982551bde1d0c7384def87121cb46f749b388020fdc74a8e6d28960c244d98f1e9bdf467c7af49a39bde3ad414782051a6e19844d18d1f1a4610041fb86870d0a35141848d3f07120b9461349a38eae1d5432189a31a8a2e9e3aa873a9347348c68f875713462e9a153c7570eaa11bc1534fcfa4de461a7e1c7550ea61c7a7d4c02d005e3532611c74b1df1303e33687550ea6308a2aac7530e8a3abc2aa8c0e9d6b1d0c75a4dff805a04b404543938ea60e4a4d1c40107ee1b4c17283090e5e268a6f7c28f0d360a626f3c67700ba226444f90f1238248849208493031e4c826f1c7471e16308e2aa871e974f1b8469f49d58e5a308a3e4c72d13a91d0e1f783f70ea611643bf457b9dfa1d2475144998cd61c7a147c28f093215ec2558eda8af7126414782551f8643c41408e5d1d0a470403588b724823d7c91482df1f9e157c9178f0689333f0c8e090f105160a0412a8de309323f7c2bd8de70e8637fc1c49241095637ba3a1c4ab1bde01ac45b8f5f24520b7c2af922f1bf115ee33b875700ce4bac3e4823f24523ab475982df27cd126612a828105163f0c6f18ba71136455c24c866f0cee3f5c7d4449984aa0a041458fc31bc643c43aa84991fbe09047e78fe70d2615ec3a14fe7a38209548789229047e0b7c39e87570abe124c7f34fcf84aa3f0c878922923820a2c7fa8eb31d5a3f3c74f90078e6e3d7a7fac2551f8643c48fd8e249fbf0a047024fd7850211bc3ab8755040a3ecc3218e510cd639a44548db50aee144a24ccfd709323f7a7f3d3e71dc53f7e1408fde9faf0a0414584ab1fae3e8c0358fe18e923baa7efce1300d638127ebce9f00d639327e7c75723e1378e8788e491cea495c6f187491d2a15e439e4fc385160a3c3a988391f863a1473a874b1d2219ac3a48e95096e39e48ae864b0a8a11f42ac803d1b713f0e147828104aa0a2c44c8ba71c353ece3ab8755040a11b43368642974f2e9c25b8fab8eae) (ReplayFast.packedGroup 6 0xfbc291826701820b642618045226a08b2291c75708020fdc37086e70d220c1a133c22900d2230c29182671c9209ec13c8d1f0b6a3932133c22900d209a413182671a4639d42dac06d0272074c05645239ab6098c6ab45098eaa3c0c6ce86510a02230c41c8e5d23823d7c2af872d25323c3a247cd9d1b1a098c6c4424f808a04e490441cb849e2e1c23e822909f61d5c3aa820512ee3c5426f81cb1e0e19847468a090c861a2c7328261098234fa0e5c47d049e2e1c27d89771e2a137c245822900d21a6c670850d09863694022848f0c4e08b4036806908020fbc2d783f71d1a0b6413c8139240a3ab40e580ac891f1a6c5c3848b09f6130c11480690b5e16d4746827904c63ab47329333253a15f46fc8f1f0aca339a127cb8709f6142c6708b8709f611f424585090a16148c4bb8f03098608a42708d710e06189c034840107ee3a24247827900e23aa412781d3061a04e43f9470388fa13845c384fb12ee35c411480690b4e16d474482791d52268c366855d11623c5c2a68cec8a13142c3ab8755040a198428486610a161d5c3a9868b0d8e148c247c40107ee0c24247452389be3382247ce611d120b94620447d970e13ec3ab875308fa3b04330848f0d8e3b12247cb871d7a1c0c764850b091e11f476080690a4622cc42591f31a523942381c48f0d5a11f4760866100d21d5c200875507de08143428643002a08b416c806908fa3b0433082050eaa1d5c3428643002a08bc11688c31ca208a45c384fb080239e41308d2b0272360a291c47d1d8219841028e790a4619bc342868b1d92394435192468a471d5c3aa8509943a190a247c47d1d822e1c75e8d930a1a123c42485091cf1123e03287550922123c337867f0abe1ce476845098eae22bc44a91fd1d9111f61148e7900d209ec1318d2b1ca201c48b8847c8933019428691d8845308a4707447d8f9e3b421fed1c121e2401c9204229970e13ec03483fd0a46126433083fd0ca208a401e8b8700d214247e1854508fa40744218ea30f5e1c0c2608d328e07017c5d3450982aa169c2da855d1df215345da449987fa08a401e8155170e13ec03485a70b6a1264335855d0e0619d43dc85091df11ee695e914510fd1c0e7778f0b09be15345d1449987fa2e1c27d80690932148c777449987fa2e1c27d80690932148e26f8ba8893319d41148b870eaa1d4c24c43fd970e13ec3ab875307fa1c0c7784499a3ca15142a6871f1df10ff61148b8709f60ff424c85231006344c32a854d12ee3c0c26087b892ef1d5c3a98702900701a42708ba30a9a3c5c40192bf1e15148e33a920304520ff424c86751a2614262a691e489331d543a9849887fb08a40aa8b8709f6169c2da855d07fa160403485090a461cb42c58bb70a422eb2291c72d1749142633587570ea61b1c781917d20910ff62a2867523c908a65c384fb00d214242a28711045200e4270896108f216048ab8ba511361cb4291897707fa19d490149778eae1d543a982050cc2190c34386c72091148e43f897707fb1cf478742298e2201a41fe93310a1215145c384fb0ea62e645d5822909be11dc2c59157113621fc3be8f10845301a49988b99175615143ab8b9113460da4313866704523c0c1578e8912b2226c44c889d22ae4704406847d08ee000494791d91e2a148c93286ea972301a49988d131732353426e8b909a9b3aa43a58f029a2701a478b84dd1af12eae32586551e152e662a28069266225dc2608b990f72137432a8f168f7301a45cc84dd1a763a2402f8033230e04c43dc49778cc201a43ab87550ea6081426f89610b02162c3218ba50d0e1cb43be8f2a8a131424388cb871c2d140601c85008a130ff45c384fb0a12137c2708711098225da5d0c7fb1e2925de034866126621d5c3aa8753040a2e6426e8f171a763a2432a805f006604c404587a922ae11f42ad8f150d0a190c3848976973319843ab87530d8e35c2388c4e109be01a49988711172201a499884dd1d523b4c7814b919abe35e43a58d6c8a130ff45c384fb00d22e8c284871186d24d02284cb8709f601a43a98bab0e120ff40348b8709f61d4c5d585cb26621d5c3888f0b0a121c0c78b45098c9619d434e889b1132455c8e092bd1eea00042848507092614dc430910090073c6c2858ba08e233abc03489610eae1d5410286610c861a2c3438e691e4a0e245cc43fd970e13ec0348dc911621c441fe8ba300d21d4c5d5901d238d1c465c38dc9116213ec03485a70b6a15142ae8803203a37343888dbc916301a426f84e11b9e13746a648038b022e948be872d1bad1c4633a871124063532388c64b00d213746e78db909be4ad445843fd970e13ec6e487110eaa1d4c38f8b871b92122c03487570eaa0fbc1fe820506f208bc00a80450096190c68984c31a9a4c043428dd28e2301a41f785a70ea60ff42da86670cd6200c6e78dd50aba137c5d18bab0e222e426a3c511109d1dce44d8899113e455c8e092210cea00cc8c387731c7a24bc23d85370bd621c626385c910e1323e02f802f174f06ec0464b87872638a24d9c55f2589268e027930a91fb1d4c3be44fb80d216e42d384fd09ba13ea452c2e50a163102451c2e5171d211615382050cda1c0472e806911263a1413089b28f9f1d243a28e9b203a3b323decf1f0e8a3c6a264c7451a8108c669f8d1f0802)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x371426e8649005e359c0968e7d04f60cbc34e8e55113a479c4068ee306563a1c16f94011b2d08a624e8186816b01a40c38d6b027a0dac0298d2f1a820a9c05a8d36827b014c0c38fb30cda11b403487570b72100c2d785a7040a04f46978d27054e1c0437b868f1a6e347c6a28389046104f602981871f6604f434586970e8d04f6096805300d2061c44982af1f6608a44228edb1cfa3a7c72a868504ee017409e8ee2845304b402981cb030e3ecc33780690d36355412784dd0452359c73e8e9f1caa00b423e874905ca3bac3468ee284531a6c09681871f6619bc0348893055e19b423687570b72100c2d785a7040a1bdc347822909220ff473a8ead091e39321fecfa300ba1d2474a813d1e3d093e034818711260abc7d98edf1d123984347805d027a3c52029c24f030e3ecc02986950eae11b43aa866d23ce1a2c1fe8d550916125c78f87491d59125e034850b1761122e0e580691e063c1c26e93011ad90ff603481871ad60dac0298fb30d2a1a2c70d91cd049e061c7d980530d2a1d5c23687550cda479c13d87bd00be072c980928f0c92344a127c51f0eae061c23687550cda014c8f381cb00d234ec6918d3f09ba142c686812f028e2aa2029c18700a6093c25a8e84849f061c7d98053049e04b40e5806907fa1a143468f031cba3c3c26e826109221a021fec18707fa12d472e43fd825a072c0c38fb300d209843fd8f151e0e137434384971e3e00b4340424f88020fdc6918d1f1a6e1a1418488a51a7d014e029824f1a46347c69f82630ff5093e34d848b030e3ecc34c81cb00d235ac02f824f07fa403c096808b005a125c26e8ba11d1104b60e58069026204b474484dd1ab5125e6ad87fb1ae90ff60e580691cc2399426e93011aad014e34d81871f6601a46b5868d07fa093c24b8e491cda014c3a48e4c892f01a40c38d6b0d36093c7d9868d039613247048131092e3d82264c69b030e19b4034802f092213748248dcf0e92268c75444978f4e43c48ef88b68923061c3368069005a3ea44d1822887fb061c7d9868d00d235ac6a287491a4e0dac26441cb830e3ecc3368069040a072c24b84fb09220ff469744919a4634dc20083f70e021a3c68f8d3f0612098c45143fd830e3ecc0e5849709f634dc3238d230cde122c2918d1f0922098c346869d1a8a0ff444c4523892e072c27d8d3700d2061c44986ad08020fbc16c8fb30cda11b43ab875523ce1a5469f8d450a162ec46aa86cd099113ee25b8186892f061c0e58fb30cde0a9c342868b097212466978d231a7e347c351850b05ca492c8f942299ada35f43a48d5e8397061c7d982290d22127425a866f00d235ac0e584970c8e093c34e8bbb1132470424881310a4a39f48f98e488923125c0c38fb300d235ac25a82290d22093c44986ad08020fbc24882d8892f01a40c388930d5a10041f782d91f6608a434884b51d0a397409882610921093e041840108060fdc6aa827b1705072e03481871f6608a434884b50a3e19b42d785a70c361d0c4d181ca8453061c24e84b501061ab47d9866f00d2224c20083ef05b208a4098849104f6098472e86951aaa1b34127449180d2061c4498a711762037c9948ba90b1614845dd424f9db63c2c7838f0f08ce017c327850b0d461bbc2488a19277508a60c384b50d5a01a4449840107de0b6424e80831f6619bc6b5840307ee39f47468e8508ce017c28586a30c8e4a3c2488a191aaa2e0c42386cd0d2a3f5c44841cb9c3638146d78e090c8e00bc19741878a4616d41278523054e072c11484fb0c8e125c73c8e5100ba1c4445a82df030e3b2224bc229049e072c29182a709f61c148ab889b12da392413d84971f5513ee7608e851cba00cc32884df0262142423d424f8a460a9c0e582290f723b1478180330c96093c7308e89065f09a433b81311fe9093e3dc82050eaa1d5c291846f09f63c5434786430cd63c5c0e58ec500660a9c781822900d223c446182df049e3a246d0813100b2022c3d487ab22ae2034454832f1b9e111c2aa81d107b113ee3dc8523054e3c0c10284fb1cc21c043358f1700fe1a5c8b485750d6d13ee3dc8ec50a460a9c781864b0396017445a8e88891f0b9423e424f849e148c15381cb040a3a1474482690cce1c04724424f8a460a9c0e582290a3e13ec13d89771e05072e114851f09f6072c20083ef040a123c33082a71d7234bc3d987b91dbe0b6426f87cf1dc63384127857a8f9f1d5c3aa86851412190a3dcc2290a3e13ec4bb448f891e148a2bdc50f1b2d123e114851f09f6123c25589771a75123e255848f08de1d5c3aa82051a6e34fc34786430cd6350405ac745016a3512247c4ab1a4608a42558d2b09be34dc369851f09f601a420083f70af630e45d4848f0612355403c9171203a13246a2448f97521b4c20083f7061a23c461c82e7091d1c46134805d05d11c0e17285048b6b01a40d842298452128c291457b85be0b944788d1e8a47072c709450990763d8223ec2610256017497c8f6084cf098c702422983963b5c1538eef0452072c76b82a71dde11bc3ab85b9080616bc2d382050cd61bdc80e857a84533be43a280b51df9072e3888757039647f40e5847d04522e1c27d848b00d225dc13385231d0a03bc4618e5d04be130c753806d03a602b409c85091ad9099e5c384fb12ee072c24580690802) (ReplayFast.packedGroup 6 0x346c39d890111ee1cbc45840b18c7618b4367861101624302247c48f0bee18d431f87390f56414a247c61b091e222c35687530c1a015c88248b1a89611bc85d90c50a1642d2452d44b08de40bc7ca850f2061228e286850b1f39123e247944b0c6a18fc30d85f70bf2125e39c849680e718d431f8739274601ca44ec6350c7e161c39c863b0c5a1b241c786110f564122039c7ab003a18d48b780230236512c23790c5216a3f647d680732111224693f90fe87df0074004910507de100402982d290ff41cc12e908a90a310c4422c3c9033d20de2e38e98901b107c63548058c9600fc13792dc900709bc7f247f381de37a2201c10b08051f3e06081428f971f4c74947c989c2137c7bd47559426283448f894113d20f240c587548f7b18ec31686c90bae184c85b86118c2229123dcc42d089d1ede8128da320711ece66988828f571cbc3e4478f80a60b523c5c0c103bd1e262aa92a325511dcea0c880a8eaf105c15f81e28eab1034692474d8b8e10347b647498f1e11323a3cbe111051cc629086068e2341c484b8257210d1c162e6870f22011c060f087d30dff20c42bd46f79c6a4ed42a946e1a1ee515235bc4310d6d1a1e38486868d6f10245c68bae8d671e14050469586660eb440246938e5e0edc11a907e8d1f1cb489287ea8d1b419482d82611e991a1e207910c81631a1c058846289cf103c72b40b18baa17742ed80b1141628fc27386091102436c9e989e289cf28fc2908a1e8997454c30444638d1a009c00a81791f761a1c2ef85d90b7e139c34784cb0a3e182444187d3101628ac0ad816702c21534470891508c6109c3e544cb8d0e176434785df09ce11b426590a70a9a28aa347ca2302c2249a265c5210995139e4fe81611239132e48f81611419118e236846f214a118c28f84bb097a18248548f63110619d402f885109ce131c26592608d1b11b48168027002a05e40588a2f0a9a3eea343ce291c4e4412340cebb1e7919ae29386068a5f1f6c2974631878e3642264c4c9092f02c450f894f14661cb481f904b0a1e2412238c5d90ea611c423984968c2f02c4522449783ae125a308ca090d66266a2dec333100916e621a8a368b4f110499d45758dc20c2a2aac43f239114263298f7889f70aec5d944e5857a08f224bc5f90b791236221941e89174a348d74403888607e21c7c5d72851070666f880a831b080410187b081a7436c6d440b18162034c31d86350c5a18fc6a940d38916030e2478e151c2e16d482040b18916182406180b1080611b444187d321ce125c78684ed21ea26040aa80c10dfa1ab41c78a2a8187100c06188830fa6439c27684e51301030e24586088163122c30488e30806122c2e984631102220c442885510da1f4c87384970f9a3c3427690f5130227f401e81870dfa19543568839107a163c2c088a70f6e450437f891d13fe26ec0ab85e3018627ec24680d3015e02c492a851c81873c340ab84ed018205544718463134e030c4c58789131e46340c681c112c1100e24584fb08061d643be44fb89f6100c23686110c2e383c706910489f711b481244c98c6a18fc39c448b8992142424585a70ae9122e27d85090a3e1554245450989f611b42aa85091446383c8168e0d0b6b185430791048a1313ec284858b0a02235c50b8a310c6a11bc31f846d0e721cb441b850b214515563ac862d0c7e151438f85548b5f1f5443485508aab11b438490288a1316142c48581124e38cc51144fb8ba613ec2908501110614242c48581141a38cc48f44fb8ba613ec44188bb0aaa16d22b6c41d08b913ee3e990e70a3e11b427d44c98a3e174c23684c90b5e15d424585b511061f4c87384fb89da260406086ad09fe13ea246c0c50d5e1e243c5818d091a1cc42b645b58c0a14242f28581141915d628f858b0aea27f2245ca231406176c24545af8992125c44188bb0aab169c2e98e330aaa162449386050bca247a2aac7090a3e174c237846d0a12155451884c30d361cb43a645098a1218122d3c51f0b2215d4719891c8af710c422645559cfe38cc2aa80a7124d15d62eb848a8aab240c00389c289c7138c81345238e1227f2284c5e50bc6284a280c41b0fa6439c72d84ec89f728742908a088993138426f8de0892f1f4c8738f0d0a9a43d2248c6fd02aa3652247c6191c4e186430686131c524412245c47108da50a427e86ad01823782201c46d20590ff63258509230d0cae3258772854f1a9c354830c849f189c31886ca8397016c0e54231a1e2470495982408453017c0188aa2839700c40dc82710119061e328850080d3194c034413d88be1164210877c816b176479a4069857a09ac8dd4053830e12bc05a805300d23bba05ac4b5030d01a603480531d46308c607818680d3014c0c38fb300d235ac1b580b50d2a04f48e584af030d04f60c38fb3016a1a2c02984af1ddd02d60298187095e02d425a8eee816b02d40298069030e12bc77e8d6b06d61d1477c412d8abe047477040b580d2061c6b5836b030e3ecc34686870d26014c2578e811dae3be472c8eef1dea192492e4053830e12dc0e581870cda01a4029813d134602d40968845030e3ecc33780691dbe3b6c6e284dd0d0a1a2c0178d671cfa3b8c2478e54825b02d403481870cda04f44d18d6b06d6014c0e58fb30cde224c157846d0eae1d541148edf1dce)) (q (ReplayFast.packedGroup 6 0x29c7ac49fb814a32924f4c2f91c55278e2f693db05f2235a1ddc3a90776272a474c7b111d1277e2098e729387171c4e049bb857a3dca4cec97f0e1626724d9c97f02be244a4d3c9570e1625d24cdc98f1fd20aec808498f85820afc7ee498b925627241de89f692ef27243878a2c92c31c244de49538a4a301a3d9c3db0f65253e52a8525161125062ff932f16010c3618687bd060d249e00b8250923f14945b4491d956214845544017802e003407249158882500a488c95303d1240e2e880cb033d1aae2e58828855b0ab4355486583162a123eec443021607ca3e1c70f10c90bde17b87dd08a504d63e181348ee310c41e493b1219e03aa283c5070a1620a446b87709203103c9e1844e91ef10340648df71d25183e15283072232183c1694701881a1c02477cd3503d1238e20683c911c3393c2d446f788621682167c5cd02d21bda165c2cb059e101246ac0310262474a464c6831c7a47447b0489387160e1c83c43899faa0e247e6481184c248a238ac03300ba2042367c0b700920052353c89319e213fa1d0c3a10d4e1c54367465f80b2197a267c87d23c6133a458d03f1f3e049c7a348a58b821812073c13b01cd005600a90e8870300541c04485802a1212451c01518ed227600a8df090ff005461f486d802a36ea41dc0151ab11f9e00a8d428f7b00545e343a1802a0e820d3c015034d1ed600a94268f5700549e54643802a4802120c0150c8500a600a8028843319dc02e82710062086412087ab077202323d5c64d25a21ea210cc05d0c9a09c401887f50ff245fc910821907860232080c127020102c62e285e701611e6e0248ed88f1f2f5c0688c6c8cb7196c364477f91aa20ec6ff475d80ba29e23aac0531c5d1d0e13782571cb919ae4968935062624c231fc675268d18ee09888ee8c6b194401f82bd288918b667986dd1895114e2928452825310bc20685c703c61f4c0948db68c2f05840ef4615802a0b6416a80b70fcd0fae1fc83eb06e9037600a80d701b9183e00a8667178d000e921800323a918366b4860d1e8609847fe460d84f6098c79c44c987ba1132238cda921ba46820d5c3bf035500562388015099111c600a860d1475030e2e386391102436c9ee4073881a3842013c72d1d8d00562c88014804717b429b85c10c02220486d886d0ee2351c2b3401d81962a2200ac60f1476030c3078a3b002a01cc00e80230a3e162c2c2861708e2044c01346138b8e18e22dac3c90357171c0d5446f8216110c8b5446d88864d7a1f7cb930e460b9c74c438f8bf6100a0d5c6390327223441a80eb881a15ea013c3ef0ea9005600a80eb289601cc237802701861dfc3a985b50326244450e40eb80e61e14013c015289611bc8269035097a03ac8204015802a0474013846f08da130c039944b0c6a18b4237846d0f0a1a84826902d206a3d24820838f04aa19ec01991d4804f01cc00a81ab289611bc23684bb0f0a4114826902d206a3d24811827d00661d0a00ac533035618d431f85850e72009c2c5801502f21eaca25846f2066412c7a3903f20423ee428581bb123d118e13887b4835706ac237846d0c6a18b435084c30a66184c30a8f49208a09ec80c41ab80e606ac231861308e21dfa231c46f08c618ec25d9035023a09543358f4908da1d0c019902c8e87017c33d811d08da022c3d487a722ae4704249855f0b2640b42a28519208919aea25846f08da42f47b490b1215a19d402f803301161ea43d39157238214644d984928c77512c826846f208203ac81a44638356512c12a862d08de18fc23685330b1617e423884c30e3e50d423190c3216642e484387fb212d06ae12a81ab0c2b0474a25846f08da413481690351e9200cc02f808b0ab64884820889f097649ec82241ab80e6009c00e861523de06aa30ac62d08de11b431d8a3b0a66130ca1a8f330c2918ee03986b88c2b095408e944b08de11b425d828d028a18547fd8ff71e723fe480080330ab51856a25846f0c2a18ec7a08f3f1e8a1fec79d463ba89611bc53c87a721e218ec8189229201518ee00e8023247a22da30ad44b08de3f747f58fe50ff63f8a309c0730f09148e07785228c230f6c0f1407380e628ec307c5c70c1b50944ef45d7887e44e22eacfa720f20bbc849452398263bda264c5c71475125e2f3866a891f37b49e94273882e16a2135c44102790966464825904d609bc12b907c84b321fc12c827288e74e548a043f78fae43ba1f7d44b114622921c7d44b08de40d4285904c823710ec36e80f510ad02c63cd875c80e7512c31d862d08de01cc3bd86150c1e186405886c9071e184470e91051dbe3c5477880eb8a162872058c0b1083e01cc30c860f0c2a1dec013801d01d61ab402b910507ee1d0c08d8f6b1a5a16140d7411ba89618d431f8585092d03ae1f7838f16fa03ac88240b1883e01cc30786150ef618ec31683ef01be1b1c07585b503ae02c2075c4010f1d02c62c280730c32512c3bd84c880e718d42378027003a18fc2398023091e168c30980b101d64e8c5f9811b08be051439d81d3035215f403940eb891e17642ea862d0c7e1c7ca25846f0bae18ec00a846d00461b3c07586110f7a42bc7c490bf2156430428584e10a46287a058c48f0bae008c00a80e50bb21754316863f0e3e184c2d1860d113a02c2306c635003a18fc01193a3022a) (q (ReplayFast.packedGroup 6 0x8d449a8189122d0716496890f0e5e06247ea41198c8201f431b873b13ba044422083e7040e082c10283750232076c1078ca5038a096c13383891fa5099e1cb889320e5096e84788931fa9071600d8025038a06a2107c2070e5e423c44983b91faa072448741db8e5e0edc847411980fa190431b873b13ba10fc1038119041e076c3498950841f081c10289550e5e0edc83f825720d9076e18989708233044414a807d087e096c48489068223099c03e843f088210a40888931126e24e449a829f0666104408c892d03b624341d5882310261baa0edc3d3032f081c1028b068233081c1028313046a083c82a411184ce01f421f819702221f644bc4111832e076c012807d003611040d4843f0042044421486370c821cec08c8207075203c42ea83170e8625fa2eacfa51f4e0e5c7c543a991e623ac472872f16b1065e0ed83a900fa10fc00d8021088204440cb8119930623d418b8118832f190403e86370e7617d40ed83a9087e006c0108441022210a422382070d9223cc475872f075a0ccc52588d7103e1de41ce939d07361b4c0cb867d0ba91b26320807d0c6e1cec0ed83a9087e006c0108441022203c4364831713311b263978fa6875301f421f8979133e10fc4d08637040e1904102873b0e5e3fbc107895507a62c1a0edc5f504ce01f421f84290d9225e44cf89a108220ccc3ec81db12aa083c1d483571026436c9b489a08fb310fc4d0899f066610a448b818907561f6440f938c8fb310fc4d083ab0666104440a86eb82be0d62364c07d0dd61b243ec8471139d1f66012801b088206a432086370e7610a43ec89190e5e06247e347d98666292c3a1ca3712251b260ed86eb0bea1b244db87430fb1076e05281da8d93190403e86370e7610a4364897f12ae1cbc18990168d9317d436446eb80fa10a42fa87df03d610fc31e8637040e1bac29148a18dba03f49f647d9840a260c4ad820f062641a23a1c07d085211544fd86c91306256c1e0831313f91b261998a4b16ce2542346c1891f9116fe3ec936684cf1bf403e843f088210a41f38207040a287405a826712fe24c44c18979132a179c387872f27a62d9c4c888d912a21774410876b13de1154583891284cf2874320807d0c6e1cec37e80b5087e110421483e70d1a1b243b585bf0bba179c13389b70e5e1682133c4110e1e26b413389d08d93110421f86fd016a1a3422a89dd0bce08144e3872f08220eb4765908f056241b2346c94713ae26bc4e084110d0317d4133c29f1d9501f64cc82670c5e01f43a9863d0d921a0431786410ea61c8450e8f168d0318bc32087530e42081450e8e43057a3a42133d0d70d1a099a27dc72f13c1099e14a826700f90a561e6829484cf099c4ad86410c6e1cec3978e2484cf081c10282671d0a38bc12e8e4884cf081c10282670e8638ea22bc60522a63a4a12dc6370c5e1a841e681cf8152329203ec07d0412082c21084051332228402b407d8c5e190412d868100fa107422b84fb0e42073c50e89291f7e057c4e344fb84b6074c340407d80fa13ec104820b080a228610287119c020af4703407d8d02082400d802504161c441e7841d1226260c20281d7126206a403e47118d02096c31782070026082400d864104161c442028009143e1c8409c830712f626747478e6705c6369a388c62f0c82115c390899d039e1c444a883d312ed073e0098025039e05da388c207040a1c42340c99908b21a04102820704b20954346c6370c5e1a82340c25b09f618bc3208205080e107452088a112ae174c39089a722261a3434048a18c820a546a78013040a008450e86810152038a340c68105820afc83246819f020af47c1425b89f61a044e4845f083a2284509862f040e1904102872104b6254484b82bd20e1284e1038205133a269c6bb82bd1ea2098482f48a18c5e004c0128641040a076c8ff87211142267480c82bd1fe12286102909720e222847df49c98d021172450c2bd13651a0627d820904161a04202868108b2081410388a10c5e004c01286411c02381c15e895121ae076c8ff899d0e4225de4d98fb68d03115c4e48205040e1a024b0c9770e1625824e4c457194a25c2346c0c12196233a12dc68d142641dc12d8f5c8ebf042c18344fb80ae446c27d865b84aa18dc3178207040a1a848df44fb883a18bc32082050ebe196c4ab897512a21c8438584fa8cb710744e4863d040e004c1048641040a008414a8a231a9e196c07181392022407c7f48fff208e0c1c7cd834f05c6267a4e4c41d0026009422b91ff145e27244bf8a2b1bc113ee80a84fb1fd928be31786410e420814393475f883a081c0098025040a1d7c4bf89510526076c8ff8a2f12251d7e20e820700260094102875f0526076c8ff8a2b1bc224ac51789c8945718f43178205145528be31e862f02be1b247da475f883a101c4ab89750ba628bc3ed88d10e161d7a517c9750ba618f4317820503c628ae364899a83b7081c10281da944718f432d8641040a3dec80f8fe91336353c4bf834f208d287e009801b0042038c00445418412082c20f8d3d0a82101250ec9c70e16290250cc6c5084e34f250bc4410842446a509c26d04ae3d5a506c1691231282e2fc801b0042493c0fb8443022928260c18de494070e9c4f449ff86462662484c999143624244d849fd840e0814830907304b6) (ReplayFast.packedGroup 6 0xb963a9881c82270814040842311c20c2452040218042044c4f942958ba639bc2764113822626620e7c20904160a52089c20728ae175a010c9990042073c2238113088e08241028a410ba60b943568981119e1e8427680c105a6108c47088ff12510b9610484470e3e004c012820505ae434c060817711c213b43ed88d121ea1bf43c38726852b1d4c2138d3d0d5a015c0438404839f081c20681cf05b6096c104820b040a0a543a98427143234f4169893d0d5a03042e880571d16067a14ac40d040a096c4a682f90dfd073e12d81cf052a0b941e2890c852b0f24487402193320e3412d82eb072e0ea41d98295081a00840528305143223940a0894c860b18f43178209040a0c1406082d705a6109c3634305852a164400d4021841208144ba842714320b4c182895e8037004c00d80250042067c0d485c714010ea614a8209040a27844ad8427143227ec1e882d3139a204c1824397840a0e343ac80810846224c184c30913b90e361758447040a044c2068a41071a0e944f489dc871b081c1028b0712e10c262068a0285d70c94483840d04b62524172c207078e0b6e3759454848b081c1048309060e1b4c3f941118dba4132040c63d0c5e082410282d3010234f2043c65b08520964122863d0c6e021c12d86e305ca0e5c206844d106204444d89013040e3fcc21482eb1dee1ec40f78fc1071a2772088c42907ce0824102811114320b4c06082da810f091412c865b010e0b941cb8429081a1e14226882f21b6164424883a90afe1d0a1cbc1cf06210d9e291891a860b03040d442e584b227ca0e7c3a5039d0b6e0d48a06810f40641039005048a18f431b808704b61b8c82682e5136106a62e8819e810f091412c865b12e2073c1d28207200a021c31b801b004a190439d83d50352414c43b8fc9072e0ea44e540878cb6091400481b30c7a18dc1038205200a3fc480c8971014a0a5c7a4805d0062021c4b987a7209a0d9c81a84a5028a0c1437242598c6e18bc103820505b6150412a86a108a2115412c45418ea60e1416d824508aa073c4b844518ea60e162a0807c85b74e2c31e86370dc6248400d8025129226c44ee82db046a25c49b0892903521a3216dc207210a1b7450d4245920e002612282090ea6002416d84430416075c2028427023a004c01080e3080e24fc08982070b8e244c3a68f7103c61f4c418888308a2113c2298385139d1d362e380c9121226344a9842b0bca466a16dc8f3127e0b6c094894885b723cc49f811d048a044c10482050182032c064812305b624f2091c40d085e17a43a6844f02464392479c24513e50b6e498842705b5002608e82450012044c31e86370036008447981150dca3c4c08e80130042038c48b48f3927e0474122811311e627cc2e3840d1b95250e4a391a1142924fe00486370c8218bc31e8d52926f171c47b4935887e150248dcf8f1f3a0b947c84913930a506c4f349098192260a3fbc41307c90eee1dd89b9075e26da3afcd0b064a0c844c247438ebe0d2c1a689d2892324343a187ea888b0f1c3fb43118766256a08cc3c9077e2462089c0130042044c4848118848b244c2484113841208142488119084e0b4a004d4570036008408e82450226244c3a982070412082c188800906161244222881d02311246104820508420b4c03e4311a8ae006c010811d048a044c103820909220c44214843f13e62774206844f105e438486d891b278a24fa48dca9b12911246122849113e61dec80c449188621034227882f21c2436c248893f15fe26aa122c913023a1d4c104820b03ae282c48d8245080a07bc68d4245823a17e401083e7048a2fea490c1d70ea6285a48dd4570c32081c802904d12360b9412289b09237186480c4917840e3dcc77b8bf692270474009802101c6242650c80e485b71b1416d48f38a4e281a475c40d0ba20782472c71f147923864dc88938e3e27044db80730e734f54417471f8026009439c88930afe05e447081c50afe258431786410e3e3eda470c8e51126238439c48e591261ce42bf88eb074a24ac21888e491d718bc00980250c8208140bc8d7e91cb175451648e18afe24a47198a269127161c39c4813877e0ecc4db47d9840e08240889457061112466d489b086eb082c102837709220dd239cc6410c6e1ce4218881301d620bc86d87d8902710c410283b313c2274c39693b10dae278c46b89830fa63fbc15d84ec8fb34ec44e9936d141d1d7e9d889448e871cbc48d46eb905e438486d83888b97172c3848f228dc3171420783bf0dc24502364d1511e111a4e3e983fe8cfb266c7bd898f0cf90a56215842d052a096c4d0467d93763dba30ec1990c3919ae20681408bab103447043a9852a081c222840d089a20bc41890e121b61f4c1c4890d150e250a1c4c7bf1d5643aa0a0c5e90b8e11340cf882f10660304870882d03d6181c077851f02810a56217842b1271099e2f485c50c09096e103820908861d7a107c5e70eed076e06481dc838b07145068920838b05840af89bc823327cc4ff8906822326c44cc831513e501f6320807d0c6e1cec4ee8111087e110421482070036009408c83cd079e06a40e2866b0bea076c4aa890f0e5e06247e882e305ca4faa0edc207040a1cbc0ed891703123f2c12b8fd083b7081c1898235122606247e841c5838a1cbc10390791faa)))) (q (q (ReplayFast.packedGroup 6 0x40cc0018e230cda02ec810808f2096031c7be802d025611fc82487bd0e96413c97786f500a60c0437340c7a066031c7e381b904f619d400184af0d1a40fc824821526a5031e00180510aae0724076408f84f6023a05dc27f1345023e02f80030aae12bc81f928f2602191c7be8b1b2091016613d9016809b08fc8014003a02e12dc001402f822a07bc05d4003896a3ee47a3802f00060134819849b1e8e400c02e904304f640fc19781310c8e022c82487a721e21c0c0638504809b3d1c0019003096a410c13d8fb9005e12bc81f87fb065e412c3248647209e41248d99052800712d48218fb9005e01648248003206611fc098803b895e40fa001c4b52086000c825867100b24124323827b00763fbc7dc849b0d3a40fc44f92210099000e02c9049096a410c01d8fef00063e7c7dc88c304fe4084193827b0cea0854647405980063e7c02c904b00cb0c0c0fe4059896a410c13d8fb9005e12bc81f81310ab60c9a026c27b005e04c42ad808f206606ec98e90208077000c7cf84b520863ee401d806b0c9a09bc80180591e8e0ae4824866500ca226c8bf915f10f20bb47be82af209e013427c8b1b01ce0e8481f847720950196821826f00ca01ac801904304de08ac34b830324350ae60359003208609bc01d850922fe226c9a38671254e412a02cd04304de01648bf889b0942019631f903280b309bc8af88790a123df4157904909f2487a001c4b52086000c7f7864d04de01647a384a1096640cc81f84992456256202cc0031fde01ac80184b5208609bc7dc803b00b2197c4b280650f5248847be904922fe227c33284f9163621e417682af209e0e84115d04b0ce24d1a032c4b52086000c7f7826f1f7200ec1158508800712d48218fb90006000401a802f1efa3d1c15c828100e206c426e924d20664124348904b0a362254459884b23b1000e25a904300063d1c23e828100e206c492690330d220194825851b23b2494c4248f7d115e137444a904888fb000c7a384b520860ae6801887d0ff2212c2509033093212cc81f4003896a410c7dc812504f60ae40dd81b520423f1c001900310fa1fe49108f60800709fc98e807b0496493481982df0cde1a44001851b20950ae615c8327893a40ca15cc27b099e400c092847f25e641244b4904a847f01ac80b42318e96413a035c2311e8e01ac819823f094240aa11fc2b9047e40fa15cc2b91f3e08c47a3806b2066095c256885920863df433b929e857308c47a3806b206616942569042847f08c47a3806b094e40ca118c231208608fc815865900ba01ac8198257094a40fc09886b50e2a2afc82584d909be0abc0489048846308fc815865900ba01ac81986770c6a08c445a9049018f0b7c063904a847f00c40359033047e410c326849b065e40fa11fc06b093e40ca118c2570cee141487886ea84571fbc910865e80d708c40358f47097212fc81f406b84621a0c0358031045640fc15c8f7d006e04ac23e86530a520b7c824832d209508ae01882310d0601ac12b87fb0262412c3ae86850f521e9c8bf90f10a1208fc1159048857300c41188257096240ac32c82b90f4e1fa441c865f2376231c7cf82af09b2142a15cc68300d643c4914823f23be412a118c06b2086193415c8f4700620cbc01b8231207d0ae68218683097240fc193904304633df4326868300d6095c3728f4700621bac87888890a0a3e7c16f813b016e045403a8fc704620ae404646eb8c9a1baa372c64d0d06095c37286eb91321a72372d0f1259621f47cf44b98d06095c8638f9f0972410c3268959064e22649658f7c8973095c8638f9f0dca3df402092cb02721fa441c8ed909711b9612b8859097312e481546b5826214a63ae91e3078d142e09d80e888ef19c4098855b263640cc02d8fc70aee4a1a147c74b2041001626f86a30ce2192c232850b0a523dd495e88c708ee211c002803d1fde0a3c7dc9331209d14a628586a3107220f445688a710ba1b7c35a8529087617142d046e38efe118c7be86cf1f71154e2e681690aa51b1e2e2870b117a4502350c0331f9d1a362ab8b1a8cd3004400681ae871705241c581b703350c9e13783268c3b10348cc4617877e0b822a1c3a70e01148e2e3842f0bd2181454288830fa6148c2a0c40d05c1148e0db90c885971c4402b405380a60b2a248c4350c3911462e686168897179c9ee443382d21c12203c1d71cd50eee1dd8f648803017433443fb875630f21e3c05d10210c262ef87188437196410d41ed8bea07b2162c3f306110ae612b82b88473104416241ff83fe08e21e2c43308950e8e21983a2875317b476a439787f6150a1c6c3f119ed0d961d588aa86b7014c1ad4037806e261a129c27104a50d3e0298364868f10d44f7430988021f9a182d3cf11010bae2928bb085c31d243024113884e1b149c8401b93320824105801b083e34f435680570226021c17242959bc226d2089ca4104120814010c41f05a6030469e86ad1bc1006e0108999041208140898d3d05ae434c20384270182238400d829513ed006e47080c10e3e0bac18e842d06320c1406f801b074a0b844ba89fb13150b860608207040a13b43e887db11a243d41a3834f10460b847ed43059216174c1df819e85d70a544da4113804226644f982eb010e044a175c6ad00ae082410582e50227044c4d8831d120d) (ReplayFast.packedGroup 6 0x40ca002c0011e8e017401690430cee000c8158033005e001444c889f1bce0cac87891c124423f1c810887d1c7a022c0e6812d1f3d00160358fef00023d1c001902b006600b4821864b065e40fc4b69049000a04ac0928f7d1f3e012c16884f501cd0016016904300023d1c001902b0066192c197903f12da412482983f5209e1d2c810861907fa23242a2854d0abe3ee40e88592800300dc0009049202e0014801806b1fde011401690430cee00bc001902b240616947be8f9f02720b4490c4001805a410c00290030cee405c01780032056192c34e8063113622647cf915700da061c7be92cb027202dc81984a7207e4af4000925105d100160169043000a19d401d4005800a00bc001902b005a410c325869d25ba226426c91c1097a40fc26f920320923df4255903309323e7c94f921f05a23fba002c02d2086000c8158039007a00fc7be8fb91fde0a0499884dd209e4124002828e805f00c40178f46806300b402c9042805f00b4821803100924124017900300e201348258255005a410c71184dd0cce011467890171efa08bc92682790d2e4084819835b24a62ccc17f8f9e805f00b40179042809b405c016904304f6098c13c8f4720064a8c810404984aa00b4821901704f6098c13c8f4720064084002d2a32096001401dc4ab206500160028037897a40fa002c02d2086000c002902a80633fbc1379016805f098c80b402d817600bc810802d200600dc0188fef0cc20a3480b83c72386412a01bc02d2006023c3fc92210fea455c0169003005e4084001902b261a0a347dc88a9209e1b347be8401202d00be016900300ba000c815803304ca00c47f7802f0fea1fe48ab9221109602340d981bb03723ee47e3814b09521fc4819904f1ebe47cc32a85eb08f6461c26385c90a8e2242017c02d2006099402e8003205600cc0178839108647043d7808d011606cc0dc811d00763f1c25490331ebe157c770402f805e12a4819402f80623fbc016900304ca0174001902b0066388c712887b116e3f1c16f8037109a1ebc647808d01163ee40d9811d009e052c3f8904f0caa461c2a2817d06c20dbc017803b9f3e049480b402f80ea00bc0e14037805a400c13288b705be21ec7af91f3006e41241968ece806f17ac001902b00661944774847b0a6e21c2018c04d005b00c47dc8003205600b41418fef0cb20a247a38033050e408480b8255040e0124819805f006e3df401d87a922ae45fc4638069047a014426c9049055e40fc06380910ab6412a01dc003205600cc32f81cb00750146001902b005a0a0c7f78659202e0a247a380492066017c01b8f7d00660a1c810825500d208f482482af09ea0244285904b0a923e7a024c003205600b41448f4700660a1c810901705063fbc12a80490f52455c8bf852b00d208f4981854520920abc029904e809300c47dc8003205600b41448f4700660a1c810901705063fbc12a82070cbe072c7cf8fc7094a1b3c81f88591ef900c6001902b005a0a247a3828720420a0c7f7825501121fbc9108c8f206612940638252805b405c0188fef00a24b947a38003205600b47dc826d094a40cc02f846301320124810403180624b947a39017024a3e7c03b918a811309c40ca403180a200c49728f47000640ac0168fb9007a1294819805f01121ea48ab88a9209e19745024051a5ca031c02890211e8e00b47dc80032056094c7f786611409031e81f8f470262405a028d2e51e8e46447e3805b000640ac018802d1f7200f404487a922ae22a4024cee5209d00c69728f47005a3ee40dd81b5204246447e3402d8d1600b473b8f46805b12ec81f80032056020c01980311f8e016c0168fef261a462c998902100ee413c0dc88b10caa02243d4915708f6137c270904909b63df2016c02d00a212ec81f80311f8e016c001902b0066157c0248f9f1186405c82581310ab64a148194049800640ac019868b024e022c3d491571ca64aec824403180a2157c345807b006245a4819403180f6462c7f79191204200c40a58003205612ec81f80330106081c02f877f0dc63df4458804901161ea40e4852c80a312ec02880bb89823d1a028d03f000640ac028930d1fde196401f91911f8e016c05d8f9f202e09b401b813101162afc7be87a9055e02dc02480fe8177000c815903f23223f1c02d80830cb200fc0778127202e0514136865f157e1ea415782bd22ae412423d8a6d09b2143c048904a80a301440d8903280a7489c8294051a5ca3d1c02f9021000640ac018805100ee230c8c5901720963fbc33d86590926235401b8847207e3df48ab917f02761e6a028d02125ca3d1c01884bb1f3e3d1c02f8003205600cc81f88b10a1a15640454003800612dc7a3403184ee405a001c003096a410a016c26d202d000e0019003095e40fc016849d206618ec80b4003895e02ec24080530f4e43c428282df0062020c0018051047e3fbc1b4885f202e4f0443e817f16e24a547cf40bb8006155c994808e80a7014c047c23f1fdd014e018826900060da480b84011efa014c24084f102f640fc0d9935280a7000c2ab9328806300c480b402d805a3fba018c00300a6127401840538d36020c8109003053208647f79331046100ee7e386cf1f3d00c601690332042023c825867504fa1a6c0418fef053600c44618f9f020200ea016d017093a)) (q (ReplayFast.packedGroup 6 0x43420d3d37f22a222920cbc07b035d0656290818b8dba36120c3c42f062a343c8d0417f822e3e820bec43d21c2436c1c8882282ef103c9b590cf1c2104b6561812d0f7d052e2e987d1118a1d5c4c0413b8ef64e8a098c5d1087a06a43398d4a825b024438580611796444c6ca88cf029205943d0819b09da48fc3e3412b8c1e483a048c0910bce171c235846924b1049e1b590d28123024451c411b8a7e1bea08cc42d1c0504560af83c32205041e2048e1082031e7c46d8da881db0d1c41080ec81ff041c081802081eb1714364914081db23643f540e7a1d6143c3df40dd8e3a4452063cd9b11ad024604885850b16164421880c71442248c232846b0b9a05842d78a8680a71cf402940c788d6119c39693b10bda361a05bc829016d02460488a43018e174c232846b26fa1c242a740c78b1628a2048c9f5122a02444a540bb879203aa05bc8d7276102662079454812316142c88091124617bc23584670e5a02ec2b340918b0a162c05b8867013217bc04880bba29a23649e640999442173404c40b78b16161443780b70b2a02442e68a20816f162c2c280b70be617bc50840b790de11ac23480911442218404cc46508d605842a8409188d6119c0c58568811f023c07a80f116d1023e62080f316710236164834e811701440fd408988620a7c20588e880ff01fc2cc811a810f01ac8a987f6809b10240af8e4f03b9012e1d983b9075a2b8201fc04b0099006e01f801a8103179c303407f8876149403ec6dd252501c626587ac80d7170c24b40698816372a004c0090c29019600480dc802b002400a406380120e0202ec0090909016e00488a280b300244364051801220ea01dc009034d00c600487b4805300243d5402580120902010c0090051006e295865925c1002632d8008802714c40a340098c7a18dc31782070c82002403e8051083e0abc0e780c11a7a1ab400d8e09070a24d422080812416167477b8294801300ec01880090042016c3a980591c0e004c03281188027016480c8e07039e004c012820500d205dc7d889b300c6266c0cf805d1385018e3a9876700c501a602c8e070ea6019202cc753040a006c165805900cb1094031c0872235016608c8013004a05dc4e3801b040a017415d80591f5d0176206844d10621f4c0cf81dd0b8e057c492405b807600c400480210f02081480c8ff100360aec15e8de111ca24ac2e3884480b3057c494403b801200844f585c7284a272a010c9f300260094102871f0ea6073c04387d91fba381c80c911b0ec6109480a81771f6207141a9857f137e187c48c40098b2200ec0d98031004201644f5893b0bd2065c1d283d1139626e419986950d86016c00481cf11f226140528063040a008410382971fba3fcc79d82130422017435093572012127c8054063840a073c03187851fe1018e4c2841305623b2a02dc9b9082618bc320820513ee1c84889870b118a40547f688230562006a02cc03b006200841038205160e0e9402c8947081a081c226882f21c2250c16d89ae80b3103402c83a50e72113202cc3d1074a24e44eb89b70dc2278400488f5014a19aa01dc6370c8200ec39f80010e5e277201dd41f010e08143c0803b20323fc400d82bb057a3782029c733000100c6029843100fa00c2029c021086200c40e782af085218dc317820700260094320838521ae107c22c91ff0e42006c39d8db91d221d547248e9506a60e544db4031886e272a010c05912ba0084473800912ea10c4018402180b22574010825b12aa10b4206803112ea073c4a88053053e35bc417883121b6208c3e9805b0b8e17344b789670afe4ec44b5405b840a016401081cf00a63f7480c89510416078c0f0899b02aa0d243b3876106fa255a018c05912ba008410287590ba61c7c02d896f12a2014c6b78fdd006220c416087ca80b301f40108441070a0abc00d8e088043008402c825912b901664968207081a016400d831512aa0c4416d4059925a10342178207089e20bc87090db071225542388962804325d44968209040a01644b785c700c600844ae4063885e016c4a8840f088e081c031831512aa0b6c12283a507ce0dd41dd4063881e1c8a02dc40f040a0abc00d844f05f220c202cc05912ea08241028021804201f202cc71f12b9014e4a8895d0ebe0c54473825b12a90146104820524be01f2027c0d3105d01363e48f7680971edc3e484e280931cbc000403b8c6e190439d84fb000100de396800080631714480402f88860b92016c5df0edd001639687512761000e03080af0f21000680b8005200600bc0008f47000640ac0198037113e488432f8f9f00ee00b4018903f098604c434b803a806300bc0008f47000640ac0198037113e488432f8f9f005a410c44d9157235e13648bf8031030e13947be8fef027600f602592088063412428f8005200600bc0008f47000640ac0198037113e488432f8f9f005a410c44d9157235e146444c91c100ca412c33880310b9200cc02f892f1c7a022c28b85110a6e04ac9884037800a400c017802d2086000c815927b20961a440008f470c961a7433a9033094601fc81f8131254e05140169043000640ac251903f00023d1c0178033006e022c3d49157235e45a42c2891c8077022c01bc05b22d215dc7e3400580023d1c001902b006600b4821864b065e40fc00280318946) (q (ReplayFast.packedGroup 6 0x3c826901900d6107c22e844108be111c157817f04aa0b9c0928f4905220a1482290050ce20ca446940778bca4e62031d1ab242a0b4a020d3d315d9003e2ff806b001e018c02080ad10b601e42eb8077240a484c8a440798bfe01ac007806300f20102056d20f00f34fec3be9135226e44542c18724808301ac007804100c64fec42d843f054a107c2ff940700f22c7c8e7837b17fa09040564079883e501c90785550d2239dc29a8c8480c7018c035800f0bfe484c8a480e125520a3c03ad21322920a9421f8bfd01c2107c16a877d226e44d488a8225225a08bc392827f0a7615548e7920505ee01e403a82e50b6215f2031c06b001e17fc17692a9008210fc152841f0efa14d41728063163e473c17b834f1b610bde21f82a5083e0f5c1a091370bae2ff44cb42ed801e010416cc06b0b4e04342fd843f03ee17fc3be8753007a15bc12642958022087c176403d854a107c01e424d8eca1aec26b40ad887e0a94172877c81470a940eb828f049a038405683d680c7483c3c48c848083015c05186ad16f9003e031806b083e010408b84e9001e075c2fd84411b02082c14a8459015b0d3c16940ab815a46fa020c06b0b4e01042ff853509b2018c2af80ab25160b62055c0ab05d712f425d860c8157171c055425f958e4df4560408da84a2e6a020c06300d6010408b85fb0882216c7508fe68083018c03585a705d60104292808c84af168c918408d811e347462040419a363214806804116663fec12f901b08aa385412b82631fca40dc330808d045d0bae03182eb00c601ac2d38f97190a40345998ffb05c60bda055c2eb01550bde5c480f3162d08c67a0900d04c23fea105c44110b60f5c22c40ab8156082c590420da84a307a055cb8905ee2c5a031c06b083e018c22c8441022e0fcc1f885ff0efa382c055853509b244542af8581072902ae08b8c85015608c436282d5041a0d941c2423187220e12031c58100c5002620f85fb0b4e3c040fb81a5001e190c0044063846201ac2ff8455072614d403181170bfe13641e6855f0efa44541cac6f305b30004047832c80c7107c2fd85a71e0207dc0d28d81001e190c03184f305b10e46293852515fa2d7c1a68c94846301ac22a841f0462003c08b84e90bf63c046c0864323c2313a118c06b079a0abc6428285051612ac25b83910a4a33b463c8231194d0e468068f971ff63f948178f8720490e160478f96807b452401e82d487032fcc03542218b6e08821bfcb0b162639fc57340bd801e018e22085fb03ae07dc03180bd0ae50dee152841f275a452203fc07f16710d96292891f129e31e41b28ca684cb406c7a082651ff50dd60318116855317142e18b02803310fc20f920f0aaa006489b91351b16331a00cc43f054a09449078019048101fe03f8b68844314fc11082a900490b6e2938c38851b206c446406b8b0201ac55086b900d60a340c082db0b120dd2180c0fd06010dd630488830fa6334466d87ad15f50a3635c85ff00d60a345bf4363914a454c3d6432d897a128c25784bb1e5e3e547c98f9900be19fc019848a85b71494664406b8d720cb40c0806b0b8e0b6a10dc2af1fe20b4c10d8b1b20590cb603585ff0f0a0c962ff8535062241020cbc40d065d01ae2c0806b0a4a171c2298883032e0cb4211840d0bfe1e148208535221606046e583251bfa2efa1b0c40d06c1065e20685c700d6114c4468835065e220c3e98dc70a4a17fc3c28c3903020d8c0cb8c5086df4f4c65043639e5a31221b0ce11183901ae2e385ff0f0a01ac0c08ced0c72220c87384f719f101ae20685c700d6220c5268ce086b74f4c65642598bfe09621a4c5df00b50d1e71a87d311062292167c5c11c6a1f4c44186050e1e166c167432f863a1ee2196c5ff0b120c9a0cbc19726f904862e38120865705a4380402f854a00ba0ecc1d91ae50c9e1ea804b1bf5058e0b18a5302be2a4a188caa90a422a9a180c5e91779012e188804b06010c4602583c9077e2b7a180cae90786314a176c3410c664932174c431110236fc44642dba84a2a647968a9e859717142e08aac826b04d430442c98a4a149c67042bd897a12bc02a42b18eee0ac436e93d318350aee21882b988763a72045c443011501ae035845319c10ac69e98c8a852b0fcc7808642851f17ec22181f903ee0694028428d8a4a149c65c42898e5e0f12141c3b717390a06916908c84fb4f4c39783ad26f504060808b0884f736a458442798e5e48349e9427187d64e9c1bd426f843a442416b87611ab909b62fa83e084d313ac29a414d829a0c1a0cdc19b06fe002a12dc431126d096629a82538f0a4102125c6c10d760092122c36300e5090689b8340847f1cf4000823d8e5e32c2118c333075a1b0a115c5e7091d086620981e2802f005c902421589a207ba109c7d30f75084639789d4841717a43d18afe841317c43154091843a434a001c0910005081e0488688840b02446ec41ff812207fa005c091001507f6048879683f7024443141ef812221d20e8c0910c49073e048878c807f00fc3db412f8ba623fa094c6d30c55048e6cc81ae820304043ca407f8a4a01fa090c129024604840978c04839b10fc77641cb9bfa220a0e2d401049601ec83541c38bce148426391a101fa1b748ba41979702233a0a6c14d032d06e61e482e0835310c42058da9062a) (ReplayFast.packedGroup 6 0x9fe0858441083e0a94954920f0aaa0a4489b91350f7a09fc4c443218b8633cc1768cb0862f0c5c2f385c3048202042e186011102436c3b68241169d0c5e00e85c316da3cdc65843018b860baa10bc76d042d0a460858d650fb90a1646e85212725096639e8036848310f443242179d6e2cba09ac72d1dfd04b6417814b1add021639c8e10803f02141908134803b007c00e8b00803f007c096801d071e179c0048aa7283a2ffa096c01d16c60d3464e40ada2262314870812c811f45ac0148427226e183a036c74700d5007603681c3011e01b400e408f80da023c2e180ac811f002453e406d80da17ec201801e80db023c0368aba836b17fc415407395f601cc579408f80da085c047824104b1023e036894100da06d444082170b86023a10dcb1315e22bea047c5ff0f0a43843df80ef087a17a4047904101820a1210bc06d036a220400f88830fa610fc3eb82a503bf202c56941b58bd2170c4a08606811f181c7a988831cc6023a0bdc3cd08b503a63a28761207901b60ef817b0a4e01b400ec0090bfe03a400e417b91061f4c036800902f502062908b6880db0c5c036833f010206d43e9883116b601cc5a741b586021794148406d862e007c0da82a50bfe1e141938423042e1f4c0368f2910ee1224816821b06230f6458c902284370d0c1528255043a44247f880c108a2006a10bc88303bf179c180406d8bfe0c9c0368b72836b17a415285ff023a170c16f8785064e0c440da8877042e0f640ef421788460d0c80c82af04aa087416a8217043506d60da81dfa046220487087bf03be03bc0608143050b12f409f41b587b2220444190e121b61f4c8d18ac307120a147a481b51e1a32da19fc5e90b86181444187d3069a397c1e4833e83bf220444190e10fa62b0c0db81de867f17a42e18f370c0a220c44687d3106a03ac72f4317862e0ca62e18325a84a2d3a18bc317003d08966cc82250d5a1b0402b8b2515b600a4084830c864717a43f643178bd210fc1888881110643843eb87d323460a9413c43118bd20c062e1860485ef34649e942ed8a4208aa175c52101550b9e2938a8a85b306241dc88ee8597062462f42c98876299a158c84103dd007e00f8c390b8e10ec67086dd1d310a5636e8b688523202c593427990162fa20bdc80b14f9020644187d310162cb200fc01f0a42170c03bd425194d007e00f82790c1222042e190db02f5007e00f85ff088217ec2d381f701de060c09e83a500ee1824440888521b61f340df858102c20d6a03bc5c300ee22040404077a1b62154020921100ed09e613c8b0911020a1e2f2806a82f705ec6d48b391e6e309a13cd0db04f62b72120c52714a908a60068294842710dc13c404d877a0132035c5c30e61005e035811d002d01de2908076822b104c08a41c385920c42029c55f00a506e6004823e832b17c42834193885e24420c5c40d07dd058e2e2816282f72da479b8ca682c7103c0dc412b8b8e150200fc01f0b6a04aa00fc941003d04ae00f81179982148466440bd8bca2da2036c42305f202f403640e588720c0205ec21d07b102b62f3877280fb0a7c056401f803e02f403e8c350bca171c303888d106a0d8203ec07d15fa171c0c540bd8b86007c072811715b2179c05e8606822f01f458440e5803e170c2f287310146036656e80bd8792064a051c5c3032901f621683c90c1222342068a5c803f007c6148cb90bca171c055401f8b86007c61585e50c06220486d80a2803f170c00f843b00f902b620b83330b7d02ae21d86dd232d028e2f382b90561023e3978ae880eb4f4c565406b98620c5c5fa401fa84a322a00bc93306462f32007c71d0ab900260358009274616240358009087e003c20f85ff003e3c641e6808f00ea0a942ff8535062238541a782d3002e249a00fc06b001217fc051801f00ea4aa200fc0a300d6002421f82a5001e107c2ff853506221df43a992a91c2a101417b801f00220cfc8e780e50255028e03580092552023e0eb806b001210fc20f80a305b101e6a128a4e80db439c047406381561832004c00f00d6002442d80e08013160400780630012003c0c0832480c70b2c03c4009801202b459985810bfe01ac00480ad0efa003c53888f100da036403189a90b4d01b63a9800f00d6177c2e3806d017a169a036c5e700d903662ff85350622036481b8803201903862f385c700db181444090e100d9036629a8d8e815b003c0048a71015a3a840bd40ad801e01ac2ff860d05d612d41188311242613fc07080d906ea05ea047d3ab042501b65548a8b2342298a004c06b083e0024036806b0012095400782af08be02b48b2828504fe0a1c7a48ff1208a40d4326822880c7298c5458aa903862a9a004c16300d6002420f82408013023c035816308aa045c03583cd07a600242c086c50da2018a120c4590882045a0b1c08f00d6003c20f85ff02f6171c2f392130efa160430288830fa6090422c92d707e20fcc0608e0b03be16240b1424187a60f3413f81630f160b5a0bdc00f015b1b9c1b38a8a80c7003c2c0816302f6018a047c00f0b022a9403cd4251539018e54b8fb6801f01ac00793a300c501b6963811680c701e4007806b083e02b45f9808f00da3b0c0318edd27c63a92047c06b001e2fcc0478fa0815b02b408b800f103105fe24184c2815b003c1c040798dce))))) (q (q (q (ReplayFast.packedGroup 6 0x33d46268cb319d2320c2fa843d098e1b7407e83e110ae2eec28f859e80df0014789806e80230a9421f940706f60b4c172801104520d0489b85d681db07d40b680fe818f07540528d20811f104414f80c680cf0414a15404d8b9a0caa002c04d19ae019c00283cf27f63134659808f17760edc39780ed16de216c67a86e70e7a4282076ccb3009a335c0338005011e1cbc5dd93fb189a3044189843b0bea03b4758877881db32cc5dd8c4d1d620912047ccb300ce00140268cd7079e108486b8c6b07e22dbc39787990fd633fc46c914d0ad61624681400580ce30440268cd7161e023c5dd8cb3076a10dc39780ed189a10fc1a68b6f0522100c1c787dd053a178468181830eea379400288d711b20f740c787ff104214dc1cf8cff04c609748b18ab881db2eec1898cb3086e1cbc67a85f10dba0d82047c067009a335c1e68cb321ae4b8c2208c4d07721cbc5b787eb0312236446e88210fca0e7c0f682ef05c60a02033cc831822013466b80ed078a2eec57c83c119660ccc1418c4d00ce2dbc42d87dd1412340a033c333086e1cbc1e08411146a17d43f58ecb11ae236415182a1102a20841ab8355073a0e6c3868067046e023a141c3330e5e0ef414143c5809a335c0768c1119061044210940718d63134659868116dd0ef6164881e83b315c40ec40ed99062c3c608841119661cbc0768c4d053e33d42f88eca81db0fec681838f01da2dba1d7c24f25750a06140908e875314c465a4205875608121acc29f0be201ca11ccc250b72305a102c3c318b902ee1ee87a4809b08146748c1106b20ea45b78443021632cc205804d283e1f7468181a1033a01949ad8bbb063e0ebc1e2404d996610c42238b0f0762013464185d507d233fa026ccb3161e0ec419982390862102c05d804d105e0ace1598822875332cc1d98c111966102c35e43958baa33fa11cc42b0816112411c883086b3304462681a919e908e60af833304710d262128ce2866b217c9f48502858310cc43582c2856b056c0cd4239902a1f4c0ee835506b20b0415a8238840f1afc1a44205888e136403782050ba203444284205888e1e1426c806f079210c42e885d513be302c43b8bda83a317444ef413b87f20cf418640cd8e7a300c00040c78dba0ea2037c06f19d1023e10281d1040e0cd41ab406f99ae01bc01e80cd011e34245b785cf091a04a46818cb313b2031c3b64129854a0e52066c13b011f01bc3c183bc80df335c01e80cd00de023c094406f881a2eec626831900dd04a65dd812918210f162188852825310c4222406f886232cc1d9806e819b00f41e280cd011f04ec0478b6e819b04a45b7848d0216340c659935b0eda030406688d6825330442058128878b1e141decc4d0dce044467a413b881a04a665985f502760ecc09442c388260b0a1ddc41314d61c3c69c43a194d64ed421943958fba110c085819d03420a44014935a811f1f74221810b033a0684047439387e60fc41e88e0a84070804101882287230eb420a43898bda1cb487f914f26fd0e162f6872d281a43fa1c0c433276a4d9a1bfc5d90ef6186a1bacefb23390d9e433843286cb17aca074361848a1de21add3670a6e14ba144c72f075a01cc1999396848b236c40388d910420a2209dc5f5085e1cbc1d9890527b603bc46c88df0616208441a823309920e6a098cac7075e2bd207cceb701f102de29b80b681130c541d38333011103363e98130807b00f4587407388263b2a01ec03d00e6091409d8add0ef62fcc0668aba848b02d444586630d5a10843a986cb0d522c04569822715ba0a7c21d81df082e1f4487088230662015c20284411612468455d42278ef64e2a098c5d11a9503e656187bf0fd6052407c872f033501ce0988add00e620bc86d827a826304c45808afb14aa10c448183b315e5086e397824482634d8c55d8af30dda01ca08cc4270ede2ae45ba4101844e2dd2048cae9076e2af201ecb0f1602024401e8b1303822b4a01ecb0102322c4c52a8f2101961f446f090e10d5a04c455d8897007a0402098ca5501722bfc56e411996022c4c299811915ba1b9c5848da90dba235c280903a82334d8c05c8aba8203040456e40cd88e22c22048cb0102622bec52a8b1315e610c408c80cd0196240c56e8ad31bc23d6c1d382a50d5a0244573413182622bec5898b0f15e610c49b181c115ba2b4c10d8b0d0e6e1db436b88d71c820c6457382f9043a2b1210dcb1326c62b7457d8b090b9e17c42638da911ae1f4c873857f105223ac722854b161504c61ad8abb02622aec57988cd161904c61b08af31626173c57d8b09081e070409884711b862b4c0608add1bba086a1b0cb0f0afe0dfa1adcb0315ee2bac55b85f502ed0b6e16d8a82869f179c21b8737031e165c2d0427f8b8e007413c8ce71e12220486d876d1939063e3b6818f04fd0cfe1558020861f1f443ea830f109d005e00b9448864317fc2c940e58a42039213cc5b504f10c3e434830e862f03d4619427f8e6e4f5a13cc279060209fc29383170c4109fe180827f0bce170c30083179102436c3b68a9c84ff179c2e186011102436c44187d304fd0c0600e823e84ff0f941ed93b084f30c8418b82790bc6170c302888121b61db464842798bc6170c302888121b61db42e1860511061f4c6538279060209fc61343279d6e3062190c01d0641) (ReplayFast.packedGroup 6 0x2a720c8c34f16a103961a78b448127157c03bc5ff0f0a21dc1904011818e024c00885c301ca01da049c01101160ca2008c02f04ba082c0638263032200442388ce080230f3c00885c7087217a45e0860501fa301c44187d31102438420b8e9303c2030404942638416081606385c70409097610580c704ba03f42e385e90c0a220486d8ca71e6e010212ec4390b8e2f02102c439173e08145e0424b94923cdc53b420b818e022c21d85c7052a3a620c5c4390315081607e8aa8817b235c6d440a388e23322017c02f018e028c21c85c70315028e01780c70b8e10e45e080fd199100be045802f16b63cb45b9402f8116031c125802f040a2d8c0518b68805f10b410580bd005d092e0458b5a848f2c340b18d0684172d6c18a8b2c83d7247c53141e9881a171c21785e9114a056c5c982e1150a220c07d80f707661f4c10581e2833f1f4c1224013814e004a049c1550125059e17382da82b7171c21785e91102220c87087d30c1607ac8648d4b02ce056c00141918bfe3cc2088c3051e11031e2e3811081270f3c20e81e903d6060c07781d5018e024c04d83f924762272081c5e921c2436c52c860b03d643ac0cf87010322143c0814245882e3a4c062820b83c200d415a42058bfe0252088d425184d040e01a800281ff17142e08c4881a714541b2408b8116034c07f8c191c3e30c207fc0d30116081460c82451862107422085ff1dda2b7422090d70bfe044407f8bcd188e2e3c1e5810281ff082c3a981d701fd08160698204848b09fc56e4205848e0914125888121b608140dc424b8c42312a123c009048b2a2c080860911061f4ca108bcc84872b9c13c8c70847b1be41a04239a836318a119c5b3046508de5898b0b0e122b3c56942338bb612042ae422fa83a254a114c52519da38cc67c4221982a38cc606421f95661eb4555421d95660d8c55541df83be2c02106d41d15a5068ea0e8c00832b1b7466440238b8e14dc011818f832a159a0b8c1b90b8e01ca0b7c72d0ac105b61dc93d082234454362816d1e95034e06985c700ed040e20b82731a4a1f4c0c1888303ee178445240ff8bf6063c2d3817502de03fa076d42517c5034e21d81028117034c0458c1881b30a1422540d3888e17fc3c2808b0dce044463c40c38766034a045c08b0186171c06c84310416068c076809b02e208340ea85e5074a04aa105c73d04220002102c76d184d036606c8612831f177c0c740c3818607462c481198e7a046400041a587660bda061c0c3003a09fc2e38eff0e5a2c3208cc72d0479030e08c84470bfe1e140c085b501862b4a08ccf2d0231063e38e8ab90a760f7c8b04119885a33e4081c6dd106d030e0d48b088117022c06185c7284a29fa061c08b0186096c5e484310a4a171c7a9872f178504062928c4081a71ccc2e5408b8116030c2e3842d0bce00bc30283151102034c53d40c3801208fc2f180c2812b177c36283488117171c31c888d106a065a039cf0914c22202037c7370eda21cc32b402f8b8e1872014ce191a2e09d47004021813e025c010401182260fcc2138458800b00140088073000a3c4c008c005084e1d4c037810303ae0044152846d0216110c0178adb0c1e0c1c6cc80db00521a44121807b0496022c08085a31be50046081806f002206cc002811917e602540e28e2d0dce40046598c4d046a2eea08cc06f0f0a21dc00881b313da046421d8395197e333c2e881610e02335a08ccc2f188a34542ea4103802232cc1a68b6e812b109c10e83cd04de09c406d810306760252081c3cd1c160fcc86b409582f22ae438e826f11f600a419e80950496091c9e4409d99ae313418c8bba80df001404e806f054a075c236802f0fba44dc6d5406f802201bc0818c5c80df0044037809d087e001415281190b722dba08ccc9b169a17443eb8b10813b02746414103869a2d0204ec00500de00442138753040a04640c781d708822fcc2fd85a7041607dc78081030306069401d8029043e027416b82d30d82093414e82210d3e0a5c1198413100232cc1998398831f08140c78239166d063e659841307c616e43e88b2b16c104660088d0307f632ca037ccd7002210c467481d1190500460378119002105b61b5813c82330014039c6c501be0b5c88a92d708c2004a008c00500de00f40088bf326c24e8c22f83cf02d90046002806f007a00449fd83cf21aa0fc41f9842908820e4c3cc86e700e6434c9948cb316de33d46268ce91776131c36e80fd076e215c84f84df213501ce21386c10ec212241bb82d10dce32cc5b78cf5189a33a45dd84c70dba03f41db88571f0a138484d4011800a109c037803d0022036c08c8073054a10fca0382d5045e189c89a8d4880e7046400280db01aa109c0c7816d2822216c02c8be703ee168c3b78b75053a01ca0c7c00507a6203488f84290dce2dbc67a8c4d1966320c2fa86dd1b520eb446c908d10420a2208cc00501aa030421387530d5a0b341688057023204a421f940723f20b9400c83a5066204240148151049a17f42b8858100021cbc62e83bb1955046606a811902da216c5f3818e82330f4c052880d05260a6c4c984bb028903362ee811880230014213806f007a0fb400880cc80e732cc0398c8282db2dbc6268cb3190609b45dd40cd80de00f40b6885b0199063e6268cb319060f845dd416d96de)) (q (ReplayFast.packedGroup 6 0x183425d8230801b0d0c008843f083a1174006894f0c12010452a85e5041900361a1801125c617fc3be88fd0686004421f841d005200b435686bf0276015c202834300220aac2ff877d005a1afc007800d045a038c1be8179195e0142006c5ff0efa00b435f800f06860044006803b008e0c2c50281b102fe13d4028c11f0105011e2ff877d005a1afc1a1801100c608bc021c60922a6017a014c5ff0efa1c5c38d876111fa0d0c008843f083a003c074836d06be0dac02e81530086006c02891c3045e182444187d300be46fc17e82491cee00a4202404389b2003412882c500e2011c64285e70b8e181444187d30086018c18594350d2e05fa038c00d0abe147c3048883110e1f4c3e0805f00c60c2c45f800100820cb415e80c100e2020e2e3807b94be3cdc54e4071826e03cc5964063a3860bf4031405f8b8e023202ed1551aca3afc15580e3023e19f42e3824b14b5016e21f813c80a34dcc1858249058901166bd8882808729945378273148d00ee02280428057157c12c401b867e094200ac4170b8e0782007c00f068600442ff805d021600540e18b7e802b003c015805d002a095401d855f0686004419084810a8a14f481680510036088c7f8401586860044007802b01da0174087810d0216095401d855f088607c403b83211c5212042a285db024640b400d8ff11a62088c0288015029e441c2ae84d31c620dc41b5805b09fd01761a18011001e00ac07682550076178c2af844303e601dc1908e2900e2017420383a9012501761a18011088607e42d68e29203207cc2f1855f0cd22dec03884070126038c26c84810ed23dfc81682a71b3e203c7f8402b80be003c01d855f068600442ff807b0216043408783210a8a020c7e4805d0a7a40b4028802b02ea3eec0a483d9204606dc4a7816b20821f1429a883f09b211e2041c00f0076157c02f8343002201ec0859019021a0f6458a866920463d2400a82771f7606ec562407b8686004422181f3010601ec02f803b0bc6157c1a1801108860c8406e8093054a0a4206ec4030b5a110c2988481234a095c0a284dd07b20a4428983ea812709fc15489410c0e220c3e981de8107017c007803b0abe0d0c00884431f4240640f983d9162a408c7a48277024a29a203dc05f012600ea02fc00f0686017c008400f8bfe1e14007834325c60042007c5ff0efa17fc3c2800f0686004403d810b0a6a09fc4a0803b0abe110c39e832100021c7455c85dd010607dc7e2853d0b561594028902f02ea38e2041c343002201ec087810d0216003c13f85ff11fa00ec2af844303ae048c06e8b15158a0ebc17d860c80f717fc3c2841d0efa003c47e803b0abe0d0c008844303ae41ac0388d8b080e04cc55c824f266615d2007c5ff0f0a0d0c00885ff00f6020c22181330bb614f40288175090e07dc2d5800f0ef9020e835807b86860044041841d0076157c1a18011088617fc03d90d704d21df4334807102661c7455c93fd06fa144c0a284f5027d037620e866910fd020e08781f1083a00ec2af84430bfe11640e381af02661df42ed87530e3a08cc883407b86860044971841d0076178c2af83430022110c2ff813301060e94723906b0b561df439e81830cd22dec58a871d1572037418480e327fa1bec186811f07f2171c1be860502aa071c442807b0f9a0c2c0df92c30c1a291a099c03b0abe0c82074c3431e320042041c34300221074099407187f2053201dc343002200ec1c7823e80770c0411f81b9034a00ec123858106860044077817b0c12220c3e990e70106087c07492e300e105ee10e894e81d3007c1104083846e020a02dc4bb097a016a038c6091106439c3e9825f00e22ed4a1087ad1709020e52b937d14a501c6539807114dd00ee0d28343002200ec02fc41d0886117201dc343002217ec221803b03ed016e087810d0886075c14d817b053100ee0dc81a50686004402d85a70b0208bc08684d9007615dc2bc92e30056120c0008083098206e430490251e8240bc441805f0cfe1f4c2498229108e455c23d88c70c8a19547f28a05207a0dac13240838306130c04189f9037a13fc0749036845f253c2f3822f0b8e181444187d314fa09cc55541bd929e179c11785c70c0a22143e681bd02c22aaa02dc05b048f169c0d2405b834a06e402d417b85f6088c43f405b868600442c0851f094612ec304888110aa01042f2805a81db10740bd405b81de147c2ef87530bf6107422181d703ee15cc2bc84c509a613ac28e8df300b61b4c34c82fb23623c62020c8830fa6220486d804106de170413980ec8453171c562808d84520584046422983c2105ca128b78834b069412e8263048e08a2134c10b0886075c152842308de037c56d860e84c70d0c1c78010848f179466a8431048d09760d2834300220e3c03b4229998a16d458241a5834a0d0c008823f0bfe0074147802b0bf6110c0fb84d903ae253c1148787208217ec0fb8c7b000215dc81a867f041508a62ff8741003a177c1a48785208209a42b941a58686004411f85ff003a0a3c01584d9088606943c385fb03ee31ec0008577206a19fc10590410b02087611485e70439082e25d84af097a41148168f49235e48d471e41a58bf60d0c00884430bfe00740fb81d70ea610942ef83490f0a1dac37e85ff0f0a00242b982692082179c1178aa1034a) (q (ReplayFast.packedGroup 6 0x312407f8472807333945d1872d07821b1a015c5e7188630ec61b8d1101b1008e011802b0bce068ca0d8c0c8057008c0158aaa804700ac01c85e7068e008c006885b151e08e45e84023801a01040118bd9283631d2011c5e7001a50745ea8023179d01060318aae807300ac2e0803902d20efc3804039886210342e0800d007223dc0428bce807310340068085151900ce218840d1102220c44690db0fa620d46e881e301d635bc1c182b2805700e4045802b0066216c0208ca9181233ac1ac8c42808300ac2e3804100ce017a020c02b007200cc2e38135008500ce045804100a200cc61640518116011c1d38050808f179ca0f8429025501060458047008230b2023c047195230240448c42808f011c028cbe5184206a465040478eda433c083403980560034007810b0bce171c0188039028a04fc28f80c10c0e454c10c403998b231cc1768c6c805700ac167808a80571704007810b0bce00ac018803900de011a015c7dd033a068424685e70216003c2e0800d0056014403b807100da38d43e988311106041c0358ca280db00345ec806d18e901de2e0807118de32640b4854280e3170431088830fa6354409f406780ce33b42f185210156311a033c5e3001e042c0a2851f0c02220486d876d1959017e66e8bf9001a31b402f8c37011e325a02fc5e3001e042c64b81450eda147c6f6404790b600346378c7505da316a01cc5e700ce01c402380390a420e04603403982d200e461a843b0f8500e60b48537082630e421d8da911ae23643e98867285a06348a68a6b0aa61544266818f0e0e1c4c01c805e80e3003c085806f828a04fc28f80c10c02454c53540678a6e179c006808b001e1f740858183028a147c300888300de50b462b84c718a9014602885e700e2003403382bb00f601dc2908bed191601f4615407b997232245f58359185101de2f386010106220c614807b178901c60068067091a32f45f88cc526ce1484a0c406781161234632405180e2003403381690a6e178c03b808300a232e45f6830f26cd0146006805100cd020e30080ab110632e45f6807b8fa64d9a03bcc29178a0d6c6154071801a019c2f187dd030601bc6448c8b06b62f7a033c5e318c6008c62940638bc62a340118a9080bf11ec39a82b080bb05a446b88dd0fa6219ca16882d14d615442628601018211d428f84fc80a336a41b388d6808f18041b38882808700c442d8c470bce312c6138023188100ce6618033017901065f78cc3199a023c646403b86660eb4160403397de0b246464031801e1f7408581a1033a00ae032813e804b2d141768b5480471cbc3b6887300450086090842f082e171c2f4860517263a64542888111060ba403087d3031a0914069815a803b17a42e382e90c0e04842178103040205f200dc581047d00360e8800c801f1f740d0819d0216110c04d80a500350036010801d005617fc3c3800d06860044012800f054a037c88483d9204602447968130803b00ac0068343002200941528113003a01da015c00d004a0d0c00881b51e3210fc21182a50ea60892012c0250019003e006800f004b00ac0dc400f801e17fc1a18011001a09fc012877d2746108c15280df22120f6481183c90b8e17a479b86050396324a007c5ff06860044007800d04fe00943be93a3006206e42f180e5032210c40b1403186860044007800d27460a9406f9109062100961528095222a1b140938f18801b0034010c27f003a007e015873d00922bba006c3430022007c9f99019001a14c482084d9004202a426084ab096e411481a902d0cea20147f886a702723e842868bb119920c7c60340218686004400680290042007c2989041023a0514018800f0bfe00942c981ad0a79009612a8f492032003c1a180110abe009401d84b5095240b481a80330ab623248268303200900ee822833b1c4e38a40c1815300760a5c14d82ff05f60d7201dc36906e6408c3a5905080630d0c008800d0a620514077801f1e924fcc80c800f07b20c4481182770b8e2e4c5e08435172d00962e38325087a2a1200fc01f068600440068029001e00940d6853d004100a6155810509aa035c05f40218a6200840a2814702120192012c581003f04642ff88fd0f0a1df401d834300224b8c00780252586281418580ef003e010a012c00d0a620d0c008803b25c610fc20e800f0052019c01283f906760e349b98021092a04240bf889c804b0d0c008800f001a00ec2988029055a177c0218041004a00c408d872903ce051473b830a808314c401480430bd21254020809f012e23b4202804705f6050c06085c70c0a220c3e98e93284a2fa2023c30b0d3203bc71b4041892a14c40a2814709860104084806509de076434c40438b8e0c92020c2490a6205140bf82fb11da1012014c6d3008601042f38029114a220486d90eb1641010e18182fd1cf60512020d1bf0f26183201dc6270c52081a014cb9b15820d3458e400d82321604006401f8b8e2022006c5ff001a1e14190855f09b2007a006c00d0231007e1179041094612ec25784bd206a41148168f490cea00cc105400d801a0d0c008843f001e4b8c014918901de08bc304888300821f4c2f28229003e083452a401f8c1222043eb85c700f6007c59640298686004400792e3001a08bc58f803b058e00a4562403b845e2c7c02182c70053) (ReplayFast.packedGroup 6 0xd46388c790a42018a01ac2cf047632b2015c05f00390096634821b18bd008600580a7003a00949fd812900424aa41d2841f26ea17fc3be80191686179c5a7833300562daa012c00b003a04a401c802516ba00d459e8423168a4f4c6fe88d6804b002c00e812900720a942e38113004a2d4a01cc00b003a04a40364035801600740948b5b0016104c00e8129010a2d3a017c413110629d4446401381be004a015d3e5051a0b0a00ec01d005e0074063843b0bce002c02e80a70b8e0a5410788dd105a1804010c51f0102051c06f8b62803b007408e81b3006900762f38021003a029c373802b087600e414a820f11b2208421d8b4f075a0f841448b2107a6423201cc5e70016107c42d8c6b19620f845dc402b8016107c59c86e710b631ac0e2873d0c5a08445c590831ece098484940218366047401a8021087610dc61340218e5a002c00e85e30826029c2e3811d2762235c46c88dd0fa6219c3ce882d0866180428f8145028e030406f80db01aa07940b281550182157c39e85e30686002c20f81b30dce01640ea858f074a0f4c01c874f0042500437e8353088207dc2d1876f05a241748378f4f12e6419a00ec01d005600be063801108e231e2015c01d087a00ac01785ff0f0a002c21e85c70082060408b9293032a30c2017c41300dd00ae02a801d80160074017805d1685007615d802b003a01142ff87850dce41341678066808b00ac00e82cf102e0efc2c78b73008e33f200ec01d1c96015a00ec4130b8e0072015c045085200ac218843b1896507c598402b808a002c2ff87850302157c16782b9085a163c01540458bfe1e140058181008a0b3c2e380650bce045c303888121b61ddc033ccd10b0618b2032c3bf15a220bc41990db105a179c3bb862d008e01a2022c4130b8e00742f185c7022e05ba020c04108e227940228cca808326940228c328073179c2e383a1008200e439682eb0d8e33ba02cc05905b9018e2f385c707ed017e2e385e7001604a4302888121b6509416f81b3023a0c949e689db192232c40f48583195900d62f385c7087a2a145e094250c0a220444180110fa600d462f4057a226336a01ad0db0fd643ac87085e70b8e104c16782191e0a080c057803502b203e4001c0030a2a03ec07b884f03fa158c378853880330a94089843f083e501c9d193fb019a1ab402b82e50032018c082805f0b0617f201ec941007900461a1801080c7054411e4061836609fa02fc75304990176094808a80ab171c08840459b6602b2005c58f0016303400582cf001a2f72021c413008500860108b3e808717040b480338bd20114302400b80ce17a4005855f036600cc20885c70c0a0b3c4408883144a43843e9942515861efc0f181e100c203140678159033500ce033800b0abe06cc00685e90b8e271463e843d0c0a50945e08a85110601840cf4021963a2cd41f08b488017002c01085e90b86034422b40218016008c0068b4316da008c5b580231eaa0e82005c00d0016171c011802100c617a430282cf1106439c8898d008043171c5a185e9082e181444190e7190e4dfc63e400b8042002c2f485c70c0a0b3c44090db279a33ea005c0210b8e008c5b5800b00461c3c2f3803304fa2d2a019c70f084200ec29b8433168e219c2ef872d00ba22ec3a79405042d0086011800d168600342e385e90c0a220486d93cd190100762f1861680371a9436f84d11165002e038800b0bce171c0068c69199201ac71a858f19a1002e005803301de171c5c9400b8016006c5fa8cc928362a8200dc00b0042048400e8051003500862e38023001a07ac5a185e70c0e220c44687d3106a43246a5805516590076011802102422aa453e801d030e2a2a00ec2df0242003454a801d008500862e3800d03d62d0c2f3805f0c0d002e005807100ca028c618400b823a00842a2806500e20b7c2e385e90c0a220c3e9888121c2003463489f117ea0864782816502b210f474c85a115861efc06280610006002c28a942d0ac61bc44124071804601945ad406f814e0efc0a040658066171c21785e90c0a223441a8ad1001a0192036c00d03562d0a035c7d10fa6438486d888301ce181a00ec40d020e0074417406996d20a1c5b14067804601a401180638b8e019c03540218046003403185c7004201bc2f4860511061f4c036406f967a0b3c5ab406d80da2fbc71a8bd080db202c00a8cbb02d23182010c0630b8e00cc2f4842f0c0a223441a8ad10b8e17a430288830fa62e4c2178a8500c222040d9800d081a04ac0f081e30316052401a878f015e00844be8bd317aa073c37b84c70f8e0d941c54033804606ac019405f9106223441a805e80d718142f282cf16c9019e44187d31c6a2daa032c5e9085e04ac1d98c5e80c7008c03180670b8e179c30288811106438486d87d300d6019487587bf0a1e38d4661406ba1b643840068b3d21d61efc2878c6280cf018c28f81ab004600cc2f485c700cd00ce00685c7164618e40198b3a80cf181444187d300cd01a60068b4280cf1f3c6a540659c6a2d5a031c5310bfe094a02fc7d31c6a08647828b2900ab10442188069068a15ea028c00d152a1adc5504043953a329ca0d8be880530eb419982128047163c011400f8bb6100c3ee810b001e00a42d681a1033a01640e48065090e01549ad83348083178c61b8c3b0a42)))) (q (q (ReplayFast.packedGroup 6 0x15b200ec7832099006e1dc872f086e1c240b688cb017622e200cc595276500462e983908003004400c8b430002321c00d891518d1006e008801b15ce00a42c38c8080370f2400d844703660f5463e81b31ac1006e223801c8003106c0008c8100322d0c008801f18d23dac0c1801b071231f200fc02115ce008c000c0191686004462f8437003e31a47b5872f0af2000200fc02115ce00441d885d5003d008600c8b4300662a5420d802518d20084640848d18320cbc0278c7880430094634802118fa030c62f4033804a31a400885870025009600c8b430022216c7b58c81030616341c28c7c8033006401240238ee2320200cc03300322a5401b8c8100460d2c57340338022006454a85330066019464340338eb210f401a8bdd203200cc0a58a61190100d601f803508bd00fe0338c870022006454a8533007e03bc0a180c109da1f4486d803701720c9c640403580ce321c0088019152a14cc01f80ef0286030427687d121c205140e9803480cf004400c8a950a660196113837f18f230642fb87fd0e5a320201fc01100322a543df87e511ba1f7c87387d3055e14cc4e284ed0182051c482898121d643d417c86790d5a1a8c32786ef25ae07ec14588a71ad600fc92a4003800638b2031c00301390016001800480c3000c4ec405f8006456a02ec003146901660018ab080af000c68440558006340a028c00316dd012e0018cd6808f000c587404580063042021c003177501060018cf4807b000c6264039800633a2017c00319fd00ae0018cb28033000c641801915ce163463e802b00723062015c02f190200ac00c8ae715fe03c43f187e1100e20849b08b9518be08d418d81990e6e0e8a01ccc7d005e320401585cd087a4e8c5ee941300721f42017c003190600bc00cc003087a31e454d87df0fa600f40b0801918f900f60018c831e1a3bcc6438c710ef606045ee841703b500e68708a9b18f100de0018c830ef600ce0018c87190615fc63e8e33005f161c5734023804231f464080230057000c641877b2252321a014c05318bd008e0098c688043000c2c68c82803f15fc63e401d800631a4641801d0afe320200ec003190616443b88ae68037000c00cc58b1905001e0018006802b17b421885d3025a070487090db15861efc3f590eb0e6a158c42780b30a2a006a009c00304b216440028c7f1d063412008c0031905003600180a080173bec3ad40098d66000e006800900160044001838f002632041a78c5e8027004c0108ae48007002c5a18023003e171c00580110482000c05c89c517ba006463c40038046179c2e38009003a0474005801105be321c0148bdd082e31e403580150b52078c0ae81570006188a00fc00b00462d0c005852318d1006620c843d0bce099c74c81a70b422a145e080b111021b6436a872b030a145435881ef104e213a004c00b0bce00ac00f8009006e0062004c00b190e00ac00485e70016007ea0e8bdc801300ac00f84210bce00242e38011037200bc362872d223218142d080c10f6500be2e3800b00c23c24571888301961f4c3088072803f002c00f85e7005650741218bdd1e3a321a015c00b1529008e00f800b15cd007e2e385e70c0a220486d80230eda002c62f40198012012c017400b8b8e179c30288830fa60ffc44084130032002c0098011003e10dc1998e9910461b4c14e846d00ad007e55a838f003d0066005811d0bd2004416f85c70826010c019860502ca056444088830056000e86d90e1087a1efc56190eb0fd6080c001400b8032002c2f385c70c0a220c3e990e707fe45042f385c70c0a220486d8a5715ea50743b681b915a9002e00885ff0016008c2e386211102220c86d87d3043203043b68041006e452454f803d0071010601180f50046188444090db0eda223441a86e9192500f690993a2806f00440dc841f0396188200cc5e7003200242e386051102220c86d87d307fe08640608079283a021c03a8011037245243b686c515d5002600580090e7a00dc01140198bce00642e386051102220c44690db0fa620d41ff8041283a021c022803d020e2b2a022c1b90eda3c74575404194a2041c527402f8bfe2dda00cc00b0046006431080871102436c3b68f1d1939006602880228023179c02a801900222b74011c00b002606e2008c01915ba011c00c8add0022008402085e30032022c0058f1d004610c402281010b8e00bc628404580322a2a011c011004200640118a80808300640208a8a80470104008801900463c7418b808a8047008c564825b15ad01062e3811d0bce0064008808b02ce181c44187d3008a010200cc0190bce015600887ed0115011e008885b04b1006600c85e704f6237441688c0803310ec005801302e10046063805500222d0c023843b00aa0064107869311ad011e02a804700af004c55d4055818e011c008805508e20c8c63c405588e2004c5844047840a01fc070402f805e181a022cdc7187101062098cd8807b002ca0e8acc80731fdc64f403595860b2c573402b8fa60862010c01300420034573402181ea0082014c0df0d8a109c88c402180262c4c00e801316122bcc014827d03061bf43ee911515ba023c569401d8026171c030803d002601841158af280330a5459c4013801600742ff802b083e0734005801d00564fec009843f004204a415285ff0032) (ReplayFast.packedGroup 5 0x4c02a8de50056060c0cc87dd00a1004600b80110055004e00b800f005612340288013079e36cc00040138096005c24680510bea05dc015400f8056007402a800f00161db446f8835002600ac0258007020e0002009c01d00aa004c00a803d088604f200ac01d00aa003c009802b00161db446f883504d6065c025401380562334028400f8026005c002801d00aa00ac21b876d11ae1f4c8738015007a4fec954800108360114199938f0ba6260487a802f0f62018400782b700a207941a885bc802b004c00e8055005600540229121008211044508050802b00ac00e80550eda236c40388d721ce1f4c00980170bda10dc02e829f08320dd42e9898121ea1ec416486b10d5e1bf41988339066e000420e837902aa05cc0f2802f018a0afc067853703fe1aac17882f30a2a1b6c10a4013802600140114013803a01542f6802b0e6e012c9ed88d7002e004c6ed8005003a01542f6802b0e6e012c9ed88d721ce005c4c082df008a018400a803100a1007600e803d0042012c2468051043600aa010c01d00b600f200ec01d01de07d402880fd0081007616f80030042009400282df1bd2014442d801c804b002c18e804b10b601440128de880430094010885b00a20b7c01590eb11b6237440387e505ea07b437383872119008601282df004200140058007009600ac0008409074e18ac2f88040804b0b7c001402380060072010c7831c7d0076373801c8037006c67380531939006e2c28038802f001402b400b804a17b402c802114c6002c559855f122a2a842188023155617642fc85cd081a009c00d888f0e5a4ec43b880b700024fbc46c8a55098a1bf48a6839721fe060c0fb84431516005c3188c6714e1009602c800b156600845318025122a2a82012caaf153a10ac01b8a55004600ca00dc3b31539002e0058aa100362aac27b88c521b6009454e401b80b216342bf8a550ee22aba005c02315560084531800b14aa01647b5818300362a72012d36d1551008e2c5805880170084531844100164354000400b8042298c54e885b155e106c2e9870b00150086011802100522abc01a8421004a4dd45454025804a2a72010c029155e00d401080590ef61a3c55940298052295401bc58700b100d60148a5500422a841df86b7009a2abc2c18aaa8033062438580188067238c555402980522abc01083c3087a057c2dd40298b0a0162010c059000217d421e802915422a740108ab3016a1c745558491155e161c52a816105b100a610d8a9c8033103c04c8193003220c2012c8a11551008e559802180b20084555857f155e233454e402188364dfc46290db278a2a7200fc4410efa)) (q (ReplayFast.packedGroup 3 0x12c015800d008e0eac00c80508007000402584090056003402383ab05be0104001820880030004007800700160014008801f00a100460068047069a00aa007c001000e002c00b804b0056003402384e7105e436c9b68040801b0044005800d000e0002006c02b001a015401d801c801b004c42d8051001e0f4c02183cf00020044005800d08aa00ac2fa83e1047600f2009c0110016003c1d2802b009610ac00380010812113441887d31c6a160c01740118056004c0008333002a00f400980110001004e009801d8b1e00ba009c02b001e0f3c025842b07a2005c2e983a501861a1c02a801300c5005600783a50056) (q (ReplayFast.packedGroup 2 0x40068047025e23fc02b85d10009000e000800d008e00ac1fd8055008217c421b80030826057c1c7800b000e1ca43ba88d70fa6205409787f703ba045402b801b01921bf4210805f0059001e024802a800b445400d400380020034023802b000600f4004800b000a0fec1c78054800b002400580170002) (ReplayFast.packedGroup 1 0x4642c2800d0056011c000834d00a100060158001001a011c0208003007a36a446b87d3102a0b2408a80450dfa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34209 : (runProg 6 (evenMask 217) (s34209,get4 s34209 0) p34209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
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
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h56 h60 h63 h64 h78 h80 h88 h91 h100 h103 h108 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,(R (R Z7419 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4602,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1497 93),(R Z5481 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6294 u16 16) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z139,Z3758,(R Z7611 u64 64),Z139⟩,⟨Z1018,Z4815,Z1018,Z1018⟩,⟨(R u100 Z1749 100),(R (R Z5639 u56 56) u120 120),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2590 49),(R Z6464 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z323,(R Z4020 u103 103),Z323,Z323⟩,⟨Z1192,(R (R Z5025 u56 56) u120 120),Z1192,Z1192⟩,⟨Z1974,(R (R Z5848 u56 56) u120 120),Z1974,Z1974⟩,⟨(R u60 Z2949 60),Z6654,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z511 u78 78),Z4319,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1362,Z5322,Z1362,Z1362⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6106,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6956,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,(R (R Z7442 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z922,Z4651,Z922,Z922⟩,⟨(R u93 Z1530 93),(R Z5525 u91 91),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2494 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z181,Z3800,Z7728,Z181⟩,⟨(R u29 Z1050 29),(R (R Z4855 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u100 Z1848 100),(R (R Z5680 u91 91) u103 103),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6502,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z356,Z4094,Z356,Z356⟩,⟨Z1213,(R (R Z5204 u56 56) u120 120),Z1213,Z1213⟩,⟨Z2032,(R Z5982 u88 88),Z2032,Z2032⟩,⟨(R Z2994 u124 124),(R Z6698 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z543,(R Z4374 u91 91),Z543,Z543⟩,⟨Z1385,(R Z5382 u103 103),Z1385,Z1385⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6152,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3337,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨Z960,(R (R Z4714 u56 56) u120 120),Z960,Z960⟩,⟨(R u93 Z1582 93),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2519 113),Z6390,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z247,Z3866,(R Z7847 u64 64),Z247⟩,⟨Z1114,Z4945,Z1114,Z1114⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5721 u56 56) u120 120),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2778,Z6548,Z2778,Z2778⟩⟩,⟨⟨(R Z402 u88 88),(R Z4224 u103 103),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1304 u91 91),Z5242,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2122 109),Z6020,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z6785 u16 16) u80 80),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4450,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u60 Z1428 60),Z5418,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2330 45),Z6196,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3395,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3704,(R Z7501 u88 88),(R u1 Z99 1)⟩,⟨Z995,Z4775,Z995,Z995⟩,⟨(R (R Z1658 u80 80) u88 88),Z5599,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),Z6432,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z292,Z3898,Z292,Z292⟩,⟨Z1149,Z4980,Z1149,Z1149⟩,⟨Z1937,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1937,Z1937⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6586,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z472 14),Z4280,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1341,Z5280,Z1341,Z1341⟩,⟨Z2204,Z6062,Z2204,Z2204⟩,⟨Z3195,(R Z6838 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4506 u91 91),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1474 29),(R Z5445 u91 91),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2382,(R Z6246 u88 88),Z2382,Z2382⟩,⟨Z3463,(R (R Z7401 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3545,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4608 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1501 29),Z5488,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z6304 u16 16) u80 80) u88 88),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R Z163 u36 36),Z3762,(R Z7632 u64 64),(R Z163 u36 36)⟩,⟨Z1025,Z4820,Z1025,Z1025⟩,⟨Z1763,(R Z5654 u91 91),Z1763,Z1763⟩,⟨(R u113 Z2604 113),(R Z6476 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z332,(R (R Z4036 u56 56) u120 120),Z332,Z332⟩,⟨(R Z1196 u88 88),(R (R (R Z5032 u56 56) u103 103) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1982,(R (R Z5864 u56 56) u120 120),Z1982,Z1982⟩,⟨(R u60 Z2958 60),Z6662,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z518,Z4334,Z518,Z518⟩,⟨Z1369,(R Z5332 u103 103),Z1369,Z1369⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6120,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3317,(R Z7030 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R (R Z7450 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z930,(R (R Z4659 u56 56) u120 120),Z930,Z930⟩,⟨Z1553,Z5533,Z1553,Z1553⟩,⟨(R u113 Z2507 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3816,(R Z7758 u64 64),(R u100 Z186 100)⟩,⟨(R u93 Z1077 93),(R (R (R Z4879 u56 56) u103 103) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5687 u91 91),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2714 113),Z6516,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z363,(R (R Z4106 u56 56) u120 120),Z363,Z363⟩,⟨(R Z1223 u56 56),Z5215,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R (R Z2051 u36 36) u56 56),Z5990,(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,⟨Z2999,(R Z6710 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z559 u91 91),Z4388,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1415,(R (R Z5386 u56 56) u120 120),Z1415,Z1415⟩,⟨(R u109 Z2317 109),Z6162,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3352,(R (R Z7117 u64 64) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,(R (R Z7481 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z981,Z4736,Z981,Z981⟩,⟨(R Z1627 u16 16),Z5570,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2524 49),(R Z6404 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3875,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1127,Z4952,Z1127,Z1127⟩,⟨(R u45 Z1879 45),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2782 u120 120),Z6556,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4238 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1315,(R Z5251 u91 91),Z1315,Z1315⟩,⟨Z2145,Z6030,Z2145,Z2145⟩,⟨(R u60 Z3061 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u108 Z595 108),Z4462,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u60 Z1432 60),(R Z5423 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2334 45),Z6204,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3427,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3710,(R (R Z7511 u64 64) u88 88),(R u1 Z103 1)⟩,⟨Z999,Z4788,Z999,Z999⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5604 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),Z6440,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3988,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1160,(R Z4991 u91 91),Z1160,Z1160⟩,⟨Z1948,(R (R Z5807 u56 56) u120 120),Z1948,Z1948⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6594,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z478 14),Z4288,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1347,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1347,Z1347⟩,⟨(R Z2211 u44 44),Z6070,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3206,(R Z6880 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4524 u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1485 93),(R (R (R Z5450 u56 56) u91 91) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),Z6254,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3488,(R (R Z7406 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u65 Z21 65)⟩,⟨Z900,(R Z4627 u103 103),Z900,Z900⟩,⟨(R u29 Z1505 29),(R (R Z5499 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2469,(R (R Z6314 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R Z167 u36 36),Z3767,(R (R Z7666 u64 64) u88 88),(R Z167 u36 36)⟩,⟨Z1035,(R Z4830 u103 103),Z1035,Z1035⟩,⟨(R Z1788 u36 36),(R (R (R Z5659 u56 56) u91 91) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2614 113),(R Z6484 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z347,Z4060,Z347,Z347⟩,⟨Z1200,Z5049,Z1200,Z1200⟩,⟨Z1989,Z5962,Z1989,Z1989⟩,⟨Z2965,(R Z6672 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z524,Z4342,Z524,Z524⟩,⟨Z1376,Z5343,Z1376,Z1376⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6130,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3321,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R (R Z7457 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z934,Z4676,Z934,Z934⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5538 u56 56) u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2511 113),Z6358,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3823,(R Z7793 u64 64),(R u1 Z201 1)⟩,⟨Z1096,(R (R Z4894 u56 56) u120 120),Z1096,Z1096⟩,⟨(R u100 Z1856 100),(R (R (R Z5694 u56 56) u91 91) u120 120),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2752,Z6526,Z2752,Z2752⟩⟩,⟨⟨Z372,Z4194,Z372,Z372⟩,⟨Z1254,Z5224,Z1254,Z1254⟩,⟨(R u100 Z2069 100),Z5998,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u60 Z3007 60),(R (R Z6764 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z563 u91 91),(R (R Z4406 u56 56) u120 120),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨Z1419,(R (R (R Z5393 u56 56) u103 103) u120 120),Z1419,Z1419⟩,⟨(R u109 Z2321 109),Z6178,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3366,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z70 65)⟩,⟨(R Z986 u91 91),Z4740,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5582 u56 56) u120 120),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),Z6412,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3879,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1140,Z4961,Z1140,Z1140⟩,⟨Z1894,(R (R Z5734 u56 56) u120 120),Z1894,Z1894⟩,⟨(R Z2786 u120 120),Z6564,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z452 65),Z4254,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1323,(R Z5256 u91 91),Z1323,Z1323⟩,⟨(R Z2158 u44 44),(R (R Z6042 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6805 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4486 u91 91),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1453,Z5432,Z1453,Z1453⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6218,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3451,Z7330,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R Z7565 u64 64),(R u65 Z117 65)⟩,⟨Z1003,(R (R Z4795 u56 56) u120 120),Z1003,Z1003⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5621 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6448 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z308,Z3994,Z308,Z308⟩,⟨Z1169,(R Z4997 u91 91),Z1169,Z1169⟩,⟨Z1963,(R Z5823 u103 103),Z1963,Z1963⟩,⟨(R u49 Z2907 49),Z6612,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z499,(R (R Z4298 u56 56) u120 120),Z499,Z499⟩,⟨Z1351,Z5305,Z1351,Z1351⟩,⟨(R u108 Z2221 108),Z6084,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6933 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z768,(R (R Z4537 u56 56) u120 120),Z768,Z768⟩,⟨(R u93 Z1489 93),Z5458,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6262,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3496,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u65 Z25 65)⟩,⟨Z907,(R (R (R Z4633 u56 56) u103 103) u120 120),Z907,Z907⟩,⟨(R u29 Z1509 29),(R (R Z5517 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u108 Z2478 108),(R (R Z6326 u16 16) u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u100 Z177 100),Z3793,(R (R Z7687 u64 64) u88 88),(R u100 Z177 100)⟩,⟨(R Z1040 u88 88),(R Z4838 u91 91),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1817 u103 103),(R Z5674 u91 91),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2626,Z6494,Z2626,Z2626⟩⟩,⟨⟨(R Z351 u103 103),Z4070,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1206,(R Z5196 u91 91),Z1206,Z1206⟩,⟨Z1995,(R (R Z5972 u16 16) u80 80),Z1995,Z1995⟩,⟨Z2989,Z6690,Z2989,Z2989⟩⟩,⟨⟨Z531,(R (R Z4354 u56 56) u120 120),Z531,Z531⟩,⟨Z1381,(R Z5354 u91 91),Z1381,Z1381⟩,⟨(R u45 Z2299 45),Z6138,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3328,(R (R Z7076 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R (R Z7463 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z953,(R (R Z4695 u56 56) u120 120),Z953,Z953⟩,⟨(R u29 Z1567 29),(R (R Z5555 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z6378,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3858,(R Z7816 u64 64),(R u65 Z226 65)⟩,⟨Z1106,Z4932,Z1106,Z1106⟩,⟨(R u100 Z1860 100),(R Z5717 u103 103),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2768,Z6536,Z2768,Z2768⟩⟩,⟨⟨Z380,(R Z4206 u91 91),Z380,Z380⟩,⟨(R u29 Z1267 29),(R (R Z5231 u56 56) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2107,Z6010,Z2107,Z2107⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6780 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z573,Z4426,Z573,Z573⟩,⟨(R u60 Z1423 60),(R (R Z5404 u56 56) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2325 109),(R Z6188 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3378,(R (R Z7200 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3689,Z7495,(R u1 Z89 1)⟩,⟨Z991,Z4768,Z991,Z991⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5591 u91 91),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),Z6420,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z283,Z3883,Z283,Z283⟩,⟨(R Z1145 u88 88),(R Z4971 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1924,Z5745,Z1924,Z1924⟩,⟨(R u63 Z2804 63),Z6578,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4265 u91 91),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1330,Z5263,Z1330,Z1330⟩,⟨(R u108 Z2178 108),(R Z6054 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3158,(R Z6818 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4496 u91 91),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1464 u91 91) u124 124),Z5437,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u109 Z2358 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3456,(R Z7397 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3737,(R Z7576 u88 88),(R u65 Z127 65)⟩,⟨Z1007,Z4804,Z1007,Z1007⟩,⟨(R Z1734 u36 36),(R (R (R Z5628 u56 56) u103 103) u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2586 49),(R Z6456 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z317,Z4006,Z317,Z317⟩,⟨Z1173,Z5007,Z1173,Z1173⟩,⟨Z1969,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1969,Z1969⟩,⟨(R u113 Z2939 113),Z6620,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4314,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1356,(R Z5315 u91 91),Z1356,Z1356⟩,⟨(R u108 Z2225 108),Z6092,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z6938 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4590 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1493 93),Z5474,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2412 109),Z6280,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3505,(R (R Z7414 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,(R (R Z7421 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4604,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1498 93),(R Z5482 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6298 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z141,Z3759,Z7628,Z141⟩,⟨Z1019,Z4817,Z1019,Z1019⟩,⟨(R u100 Z1751 100),(R (R Z5643 u56 56) u120 120),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2591 49),(R Z6470 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z328,Z4032,Z328,Z328⟩,⟨Z1193,Z5027,Z1193,Z1193⟩,⟨Z1975,(R (R Z5853 u56 56) u120 120),Z1975,Z1975⟩,⟨(R u60 Z2950 60),Z6656,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z512,(R Z4322 u91 91),Z512,Z512⟩,⟨Z1364,(R (R Z5323 u56 56) u120 120),Z1364,Z1364⟩,⟨(R u108 Z2272 108),(R (R Z6110 u16 16) u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z6979 u88 88),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨Z923,Z4656,Z923,Z923⟩,⟨(R u93 Z1531 93),(R Z5526 u91 91),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2497 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3810,Z7739,(R u100 Z183 100)⟩,⟨(R u29 Z1051 29),(R Z4868 u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R (R Z5681 u91 91) u103 103),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u49 Z2682 49),Z6504,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z357,Z4099,Z357,Z357⟩,⟨Z1215,Z5209,Z1215,Z1215⟩,⟨Z2034,(R Z5984 u88 88),Z2034,Z2034⟩,⟨(R Z2995 u124 124),Z6702,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z545,(R Z4376 u91 91),Z545,Z545⟩,⟨Z1386,Z5383,Z1386,Z1386⟩,⟨(R u109 Z2313 109),Z6154,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3339,Z7082,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R (R Z7477 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z968,(R (R Z4715 u56 56) u120 120),Z968,Z968⟩,⟨(R u93 Z1593 93),Z5566,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),Z6392,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3868,(R Z7850 u64 64),(R u14 Z249 14)⟩,⟨Z1116,Z4947,Z1116,Z1116⟩,⟨(R u100 Z1867 100),(R Z5725 u103 103),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2779,Z6550,Z2779,Z2779⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4226,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1307,(R (R Z5243 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2133,Z6022,Z2133,Z2133⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z6787 u16 16) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4452,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u60 Z1429 60),(R Z5419 u91 91),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2331 45),Z6198,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3399,(R (R Z7296 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3706,(R Z7506 u88 88),(R u1 Z100 1)⟩,⟨Z996,(R (R Z4780 u56 56) u120 120),Z996,Z996⟩,⟨Z1659,(R Z5600 u103 103),Z1659,Z1659⟩,⟨(R u113 Z2553 113),Z6434,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3938,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1154,Z4982,Z1154,Z1154⟩,⟨Z1940,Z5797,Z1940,Z1940⟩,⟨(R (R Z2835 u120 120) u127 127),Z6588,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z475,(R Z4282 u103 103),Z475,Z475⟩,⟨Z1342,(R (R Z5281 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2205,Z6064,Z2205,Z2205⟩,⟨Z3197,(R Z6847 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4508 u91 91),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z5446 u91 91) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),(R Z6248 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3464,(R (R Z7402 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4616,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1502 29),Z5489,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z6306 u16 16) u80 80),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R Z164 u36 36),Z3763,(R Z7637 u88 88),(R Z164 u36 36)⟩,⟨Z1029,(R (R Z4822 u56 56) u120 120),Z1029,Z1029⟩,⟨Z1765,(R (R Z5655 u91 91) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2605 113),(R Z6478 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z334,Z4042,Z334,Z334⟩,⟨(R Z1197 u88 88),(R (R Z5038 u56 56) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1983,Z5954,Z1983,Z1983⟩,⟨(R u60 Z2959 60),Z6664,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z519,Z4336,Z519,Z519⟩,⟨Z1370,Z5334,Z1370,Z1370⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z6122 u88 88),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3318,(R Z7056 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R (R Z7451 u16 16) u80 80),Z35⟩,⟨Z931,(R (R Z4660 u56 56) u120 120),Z931,Z931⟩,⟨(R u29 Z1554 29),(R Z5534 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z6350,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3817,(R Z7762 u64 64),(R u100 Z187 100)⟩,⟨(R u93 Z1082 93),(R (R Z4885 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5688 u91 91),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2731,Z6518,Z2731,Z2731⟩⟩,⟨⟨Z365,Z4114,Z365,Z365⟩,⟨(R Z1224 u56 56),Z5217,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R Z2052 u36 36),Z5992,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6712 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z560,(R Z4390 u103 103),Z560,Z560⟩,⟨Z1416,Z5388,Z1416,Z1416⟩,⟨(R u109 Z2318 109),Z6170,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3353,(R Z7127 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R (R Z7484 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z983 u91 91),Z4737,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R Z1628 u64 64),(R (R Z5573 u56 56) u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2525 49),Z6406,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3876,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1128,(R Z4954 u91 91),Z1128,Z1128⟩,⟨(R u45 Z1880 45),(R Z5730 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2783 u120 120),Z6558,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4239 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1316,(R Z5252 u91 91),Z1316,Z1316⟩,⟨Z2146,Z6034,Z2146,Z2146⟩,⟨(R u60 Z3067 60),(R Z6794 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z599,(R Z4470 u91 91),Z599,Z599⟩,⟨(R u60 Z1433 60),Z5426,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2335 45),Z6210,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3433,Z7318,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3715,Z7516,(R u1 Z104 1)⟩,⟨Z1000,Z4790,Z1000,Z1000⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5617 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),Z6442,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3990,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1161,(R Z4993 u91 91),Z1161,Z1161⟩,⟨Z1953,(R Z5817 u103 103),Z1953,Z1953⟩,⟨(R (R Z2839 u103 103) u127 127),Z6596,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z483,Z4290,Z483,Z483⟩,⟨Z1348,(R (R Z5294 u56 56) u120 120),Z1348,Z1348⟩,⟨(R Z2212 u44 44),Z6078,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3207,(R Z6883 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4534,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1486 93),Z5455,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2393 45),Z6256,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3489,(R (R Z7407 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u65 Z22 65)⟩,⟨Z901,(R Z4628 u103 103),Z901,Z901⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5501,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u108 Z2472 108),(R (R Z6316 u16 16) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z172,Z3769,(R Z7683 u88 88),Z172⟩,⟨(R Z1036 u88 88),Z4831,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1789 u36 36),(R Z5661 u91 91),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2615 113),(R Z6486 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4062,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1202,(R (R Z5052 u56 56) u120 120),Z1202,Z1202⟩,⟨Z1990,Z5964,Z1990,Z1990⟩,⟨Z2966,Z6674,Z2966,Z2966⟩⟩,⟨⟨Z525,Z4348,Z525,Z525⟩,⟨Z1377,Z5347,Z1377,Z1377⟩,⟨(R (R u108 Z2291 108) u124 124),Z6132,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨Z3323,(R (R Z7072 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R (R Z7459 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z936,Z4688,Z936,Z936⟩,⟨(R u29 Z1564 29),Z5540,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z6362,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3824,(R Z7795 u64 64),(R u1 Z207 1)⟩,⟨Z1098,(R (R Z4899 u56 56) u120 120),Z1098,Z1098⟩,⟨(R u100 Z1857 100),(R (R (R Z5698 u56 56) u91 91) u120 120),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2754,Z6528,Z2754,Z2754⟩⟩,⟨⟨(R Z374 u16 16),Z4196,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u29 Z1255 29),(R Z5227 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u100 Z2074 100),Z6000,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u60 Z3009 60),Z6766,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z565,(R (R Z4408 u56 56) u120 120),Z565,Z565⟩,⟨(R u60 Z1420 60),Z5398,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2322 109),Z6182,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3368,(R (R Z7191 u16 16) u80 80),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨(R Z988 u91 91),Z4744,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5587 u91 91),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),Z6414,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z270,Z3880,Z270,Z270⟩,⟨(R Z1142 u88 88),(R (R Z4962 u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1905 109),Z5738,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,(R Z6568 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z455,Z4256,Z455,Z455⟩,⟨Z1327,Z5259,Z1327,Z1327⟩,⟨(R Z2159 u44 44),Z6046,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6806 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4490 u91 91),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1456,Z5434,Z1456,Z1456⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6220,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3452,(R Z7332 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R Z7567 u88 88),(R u65 Z118 65)⟩,⟨Z1004,Z4797,Z1004,Z1004⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5625 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),(R Z6450 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z309,Z3998,Z309,Z309⟩,⟨Z1170,(R (R (R Z4998 u56 56) u91 91) u120 120),Z1170,Z1170⟩,⟨Z1964,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1964,Z1964⟩,⟨(R u113 Z2921 113),Z6614,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z501,(R (R Z4300 u56 56) u120 120),Z501,Z501⟩,⟨Z1353,(R (R Z5308 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u108 Z2222 108),Z6086,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4538 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1490 93),Z5459,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2397 45),Z6270,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3498,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R (R Z7436 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z908,(R (R (R Z4634 u56 56) u103 103) u120 120),Z908,Z908⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5521 u91 91),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2485 u80 80),(R (R Z6328 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z178,Z3794,Z7693,Z178⟩,⟨(R Z1041 u88 88),(R Z4840 u91 91),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u100 Z1845 100),(R Z5675 u91 91),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2628,Z6496,Z2628,Z2628⟩⟩,⟨⟨(R Z352 u103 103),(R Z4074 u91 91),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1207,Z5197,Z1207,Z1207⟩,⟨Z1996,Z5974,Z1996,Z1996⟩,⟨Z2990,Z6692,Z2990,Z2990⟩⟩,⟨⟨Z536,(R (R Z4356 u56 56) u120 120),Z536,Z536⟩,⟨Z1382,(R Z5356 u91 91),Z1382,Z1382⟩,⟨(R u45 Z2302 45),Z6146,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3331,(R (R Z7077 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R (R Z7464 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z954,(R (R Z4696 u56 56) u120 120),Z954,Z954⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5559 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2516 113),Z6380,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3859,(R Z7817 u64 64),(R u65 Z232 65)⟩,⟨Z1107,(R (R Z4933 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5718,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2769,Z6538,Z2769,Z2769⟩⟩,⟨⟨Z383,Z4210,Z383,Z383⟩,⟨(R u93 Z1286 93),(R Z5235 u91 91),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),Z6012,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z579,Z4436,Z579,Z579⟩,⟨Z1424,(R (R Z5408 u56 56) u120 120),Z1424,Z1424⟩,⟨(R u109 Z2326 109),Z6190,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3382,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3690,Z7498,(R u1 Z90 1)⟩,⟨Z992,Z4769,Z992,Z992⟩,⟨(R Z1655 u80 80),(R Z5592 u91 91),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2549 113),Z6426,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z285,Z3884,Z285,Z285⟩,⟨Z1146,Z4974,Z1146,Z1146⟩,⟨Z1925,(R (R Z5748 u56 56) u120 120),Z1925,Z1925⟩,⟨(R u63 Z2805 63),Z6580,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4266 u91 91),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1335,(R (R Z5264 u56 56) u120 120),Z1335,Z1335⟩,⟨Z2182,(R Z6056 u88 88),Z2182,Z2182⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6823 u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4497 u56 56) u91 91) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1468 29),Z5438,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2360 109),Z6238,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3458,(R (R Z7398 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3738,(R (R Z7577 u64 64) u88 88),(R u65 Z128 65)⟩,⟨Z1008,(R Z4805 u103 103),Z1008,Z1008⟩,⟨(R Z1735 u36 36),Z5633,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2587 49),(R Z6458 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z318,Z4013,Z318,Z318⟩,⟨Z1186,(R (R Z5008 u56 56) u120 120),Z1186,Z1186⟩,⟨Z1971,(R (R Z5839 u56 56) u120 120),Z1971,Z1971⟩,⟨Z2942,Z6622,Z2942,Z2942⟩⟩,⟨⟨(R Z508 u78 78),Z4316,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1357,Z5318,Z1357,Z1357⟩,⟨Z2235,Z6094,Z2235,Z2235⟩,⟨Z3306,(R (R Z6941 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨Z776,(R Z4592 u103 103),Z776,Z776⟩,⟨(R u93 Z1494 93),Z5475,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z6282,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3506,(R (R Z7415 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3538,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4605 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1499 93),(R Z5483 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6300 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z158,Z3760,(R Z7629 u64 64),Z158⟩,⟨Z1023,(R Z4818 u103 103),Z1023,Z1023⟩,⟨(R u100 Z1753 100),Z5645,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2602 113),(R Z6472 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z329,(R (R Z4033 u56 56) u120 120),Z329,Z329⟩,⟨Z1194,(R Z5030 u103 103),Z1194,Z1194⟩,⟨Z1976,Z5855,Z1976,Z1976⟩,⟨Z2952,Z6658,Z2952,Z2952⟩⟩,⟨⟨Z513,Z4326,Z513,Z513⟩,⟨Z1365,Z5325,Z1365,Z1365⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6114,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6988,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R (R Z7445 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z926,(R (R Z4657 u56 56) u120 120),Z926,Z926⟩,⟨(R u93 Z1533 93),(R Z5527 u91 91),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2505 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z184,Z3811,(R Z7740 u64 64),Z184⟩,⟨(R u93 Z1070 93),Z4869,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1850 100),(R (R Z5682 u91 91) u103 103),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2693 49),Z6510,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z359,Z4102,Z359,Z359⟩,⟨Z1218,Z5213,Z1218,Z1218⟩,⟨Z2039,Z5986,Z2039,Z2039⟩,⟨(R Z2996 u124 124),Z6704,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z551,Z4377,Z551,Z551⟩,⟨Z1413,Z5384,Z1413,Z1413⟩,⟨(R u109 Z2315 109),Z6156,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3341,(R Z7095 u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨Z969,(R (R Z4716 u56 56) u120 120),Z969,Z969⟩,⟨(R (R Z1604 u91 91) u127 127),Z5567,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2522,Z6394,Z2522,Z2522⟩⟩,⟨⟨(R u14 Z255 14),Z3873,(R Z7851 u64 64),(R u14 Z255 14)⟩,⟨Z1117,(R (R Z4948 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1871,(R Z5726 u103 103),Z1871,Z1871⟩,⟨Z2780,Z6552,Z2780,Z2780⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4230,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1310,(R Z5247 u91 91),Z1310,Z1310⟩,⟨Z2136,Z6024,Z2136,Z2136⟩,⟨(R u60 Z3054 60),(R (R Z6789 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z593,(R (R Z4453 u56 56) u120 120),Z593,Z593⟩,⟨Z1430,Z5420,Z1430,Z1430⟩,⟨(R u45 Z2332 45),Z6200,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3417,(R (R Z7299 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3707,(R Z7509 u88 88),(R u1 Z101 1)⟩,⟨Z997,Z4784,Z997,Z997⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5602,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z6436,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3974,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1155,Z4985,Z1155,Z1155⟩,⟨Z1943,Z5800,Z1943,Z1943⟩,⟨(R (R Z2836 u103 103) u120 120),Z6590,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u14 Z476 14),(R Z4284 u103 103),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1344,(R Z5285 u103 103),Z1344,Z1344⟩,⟨Z2209,Z6066,Z2209,Z2209⟩,⟨Z3198,(R Z6862 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4521 u103 103),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5447 u91 91),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2384 45),Z6250,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3465,(R (R Z7403 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R (R (R Z7426 u16 16) u80 80) u88 88),(R u65 Z19 65)⟩,⟨Z883,(R Z4624 u103 103),Z883,Z883⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5490 u56 56) u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u108 Z2466 108),(R (R Z6310 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R Z165 u36 36),Z3764,(R Z7639 u88 88),(R Z165 u36 36)⟩,⟨Z1030,(R Z4826 u91 91),Z1030,Z1030⟩,⟨Z1783,(R Z5656 u91 91),Z1783,Z1783⟩,⟨(R u113 Z2612 113),(R Z6480 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z340,Z4054,Z340,Z340⟩,⟨(R Z1198 u88 88),(R (R Z5043 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1984,Z5956,Z1984,Z1984⟩,⟨(R u60 Z2961 60),Z6666,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z521,(R Z4338 u103 103),Z521,Z521⟩,⟨Z1374,Z5335,Z1374,Z1374⟩,⟨(R u108 Z2281 108),(R Z6124 u88 88),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3319,(R (R Z7068 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z932,Z4666,Z932,Z932⟩,⟨(R u29 Z1555 29),Z5535,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),(R Z6354 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z188,Z3818,(R Z7765 u64 64),Z188⟩,⟨(R u93 Z1083 93),Z4887,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1854 100),(R (R (R Z5689 u56 56) u91 91) u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2734,Z6520,Z2734,Z2734⟩⟩,⟨⟨Z366,Z4190,Z366,Z366⟩,⟨(R Z1225 u56 56),(R (R Z5218 u56 56) u120 120),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R (R Z2053 u36 36) u56 56),Z5994,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z6716 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z561 u91 91),Z4394,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u60 Z1417 60),(R Z5391 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2319 109),Z6172,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3357,(R Z7172 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z68 65)⟩,⟨(R Z984 u91 91),Z4738,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5577 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z6408,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z263,Z3877,Z263,Z263⟩,⟨Z1131,Z4955,Z1131,Z1131⟩,⟨(R u45 Z1885 45),Z5732,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R Z2784 u120 120),Z6560,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4246,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,(R Z5253 u91 91),Z1321,Z1321⟩,⟨Z2156,Z6036,Z2156,Z2156⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z6803,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4478 u91 91),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1450,(R (R Z5427 u56 56) u120 120),Z1450,Z1450⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6212,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3434,(R Z7320 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,Z7520,(R u65 Z115 65)⟩,⟨Z1001,(R Z4791 u103 103),Z1001,Z1001⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5618,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z6444,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3991,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1165,(R (R Z4994 u91 91) u103 103),Z1165,Z1165⟩,⟨Z1956,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1956,Z1956⟩,⟨Z2893,Z6606,Z2893,Z2893⟩⟩,⟨⟨Z488,Z4292,Z488,Z488⟩,⟨Z1349,(R (R Z5299 u56 56) u120 120),Z1349,Z1349⟩,⟨(R Z2214 u44 44),Z6080,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3208,(R (R Z6886 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨(R Z750 u13 13),Z4535,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1487 93),(R Z5456 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6258,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3491,(R (R Z7408 u16 16) u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u65 Z23 65)⟩,⟨Z904,(R Z4630 u103 103),Z904,Z904⟩,⟨(R u29 Z1507 29),(R (R Z5504 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u108 Z2473 108),(R (R Z6318 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z173,Z3773,(R (R Z7684 u64 64) u88 88),Z173⟩,⟨(R Z1037 u88 88),(R (R Z4834 u56 56) u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u100 Z1799 100),(R (R Z5672 u91 91) u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2616 113),(R Z6488 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4064,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1203,Z5193,Z1203,Z1203⟩,⟨Z1993,Z5966,Z1993,Z1993⟩,⟨Z2978,Z6676,Z2978,Z2978⟩⟩,⟨⟨Z528,Z4350,Z528,Z528⟩,⟨Z1378,(R (R Z5348 u56 56) u120 120),Z1378,Z1378⟩,⟨(R u45 Z2297 45),Z6134,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3325,(R (R Z7073 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨Z941,(R (R Z4693 u56 56) u120 120),Z941,Z941⟩,⟨(R u29 Z1565 29),(R Z5551 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),Z6366,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3830,(R Z7796 u64 64),(R Z218 u13 13)⟩,⟨Z1101,(R Z4925 u91 91),Z1101,Z1101⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5700 u91 91),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R Z2755 u56 56),(R Z6532 u64 64),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z378 u16 16),Z4198,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u29 Z1261 29),Z5228,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6006,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u63 Z3016 63),Z6770,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z567,Z4414,Z567,Z567⟩,⟨Z1421,(R (R Z5399 u56 56) u120 120),Z1421,Z1421⟩,⟨(R u109 Z2323 109),Z6184,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3373,(R (R Z7197 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z87,Z3680,(R Z7489 u88 88),Z87⟩,⟨Z989,(R (R Z4747 u56 56) u120 120),Z989,Z989⟩,⟨Z1639,(R Z5589 u91 91),Z1639,Z1639⟩,⟨(R u49 Z2530 49),Z6416,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z276,Z3881,Z276,Z276⟩,⟨(R Z1143 u88 88),Z4964,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1906 109),(R (R Z5739 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z2801 63),Z6570,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z459,Z4258,Z459,Z459⟩,⟨Z1328,(R Z5260 u103 103),Z1328,Z1328⟩,⟨(R u108 Z2176 108),Z6050,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6809,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4492 u91 91),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z5435 u103 103),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u109 Z2356 109),Z6224,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3454,(R Z7341 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,(R Z7572 u88 88),(R u65 Z125 65)⟩,⟨Z1005,Z4800,Z1005,Z1005⟩,⟨Z1712,(R Z5626 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2578 49),(R Z6452 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z310,(R Z4002 u91 91),Z310,Z310⟩,⟨Z1171,(R Z5000 u91 91),Z1171,Z1171⟩,⟨Z1966,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1966,Z1966⟩,⟨(R u113 Z2928 113),Z6616,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z505,Z4306,Z505,Z505⟩,⟨Z1354,Z5313,Z1354,Z1354⟩,⟨(R u108 Z2223 108),Z6088,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6935 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4539 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6272,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3500,(R (R Z7412 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R (R Z7438 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z920,(R (R (R Z4636 u56 56) u103 103) u120 120),Z920,Z920⟩,⟨(R u93 Z1527 93),(R Z5523 u91 91),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z179,Z3795,(R Z7711 u64 64),Z179⟩,⟨Z1042,(R (R (R Z4845 u56 56) u91 91) u120 120),Z1042,Z1042⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R (R Z5676 u56 56) u91 91) u120 120),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R (R Z2651 u36 36) u56 56),Z6498,(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩⟩,⟨⟨Z353,Z4088,Z353,Z353⟩,⟨Z1209,Z5201,Z1209,Z1209⟩,⟨Z2001,Z5978,Z2001,Z2001⟩,⟨Z2991,Z6694,Z2991,Z2991⟩⟩,⟨⟨Z539,Z4362,Z539,Z539⟩,⟨Z1383,(R Z5358 u91 91),Z1383,Z1383⟩,⟨(R u45 Z2303 45),Z6148,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3333,(R (R Z7078 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R (R Z7465 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z957,Z4702,Z957,Z957⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5560 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2517 113),Z6382,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R Z7839 u64 64),(R u65 Z233 65)⟩,⟨Z1108,Z4941,Z1108,Z1108⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5719,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2770,Z6540,Z2770,Z2770⟩⟩,⟨⟨Z386,Z4218,Z386,Z386⟩,⟨(R u93 Z1287 93),Z5236,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z6014,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z6782 u16 16) u80 80),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4442,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1425,Z5410,Z1425,Z1425⟩,⟨(R u109 Z2328 109),Z6192,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3385,(R Z7271 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,Z7499,(R u1 Z91 1)⟩,⟨Z993,Z4770,Z993,Z993⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5593 u91 91),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),Z6428,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z286,Z3885,Z286,Z286⟩,⟨(R Z1147 u88 88),(R (R Z4975 u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1931,(R Z5789 u103 103),Z1931,Z1931⟩,⟨(R u63 Z2807 63),Z6582,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u14 Z470 14),Z4270,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1336,Z5266,Z1336,Z1336⟩,⟨Z2187,Z6058,Z2187,Z2187⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6826 u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R (R Z4498 u56 56) u91 91) u120 120),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1469 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2361 109),Z6242,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3460,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3741,Z7582,(R u65 Z129 65)⟩,⟨Z1009,(R (R Z4809 u56 56) u120 120),Z1009,Z1009⟩,⟨(R Z1736 u36 36),(R (R Z5634 u56 56) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2588 49),(R Z6460 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z320,Z4016,Z320,Z320⟩,⟨Z1187,(R Z5021 u103 103),Z1187,Z1187⟩,⟨Z1972,Z5841,Z1972,Z1972⟩,⟨Z2946,Z6624,Z2946,Z2946⟩⟩,⟨⟨Z509,Z4317,Z509,Z509⟩,⟨Z1358,(R Z5319 u103 103),Z1358,Z1358⟩,⟨Z2241,Z6096,Z2241,Z2241⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z6944 u16 16) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4596,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1495 93),Z5476,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6286,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3527,(R (R Z7417 u16 16) u80 80),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4606 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1500,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1500,Z1500⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z6302 u16 16) u80 80) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z162,Z3761,(R Z7631 u64 64),Z162⟩,⟨Z1024,Z4819,Z1024,Z1024⟩,⟨Z1756,(R (R Z5648 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2603 113),(R Z6474 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z331,(R (R Z4034 u56 56) u120 120),Z331,Z331⟩,⟨(R Z1195 u88 88),(R Z5031 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1978,(R (R Z5858 u56 56) u120 120),Z1978,Z1978⟩,⟨Z2956,Z6660,Z2956,Z2956⟩⟩,⟨⟨Z515,Z4333,Z515,Z515⟩,⟨Z1368,(R Z5328 u91 91),Z1368,Z1368⟩,⟨(R u108 Z2275 108),Z6118,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7015 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R (R Z7448 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z927,(R (R Z4658 u56 56) u120 120),Z927,Z927⟩,⟨(R u93 Z1535 93),(R (R (R Z5528 u56 56) u91 91) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3813,(R Z7747 u64 64),(R u100 Z185 100)⟩,⟨(R u93 Z1076 93),(R (R Z4872 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1851 100),(R (R (R (R Z5683 u56 56) u91 91) u103 103) u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2708 113),Z6512,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z360,Z4104,Z360,Z360⟩,⟨Z1222,(R Z5214 u103 103),Z1222,Z1222⟩,⟨Z2045,Z5988,Z2045,Z2045⟩,⟨(R Z2998 u124 124),(R Z6708 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z556,Z4386,Z556,Z556⟩,⟨Z1414,Z5385,Z1414,Z1414⟩,⟨(R u109 Z2316 109),Z6158,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3351,(R Z7116 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,(R (R Z7480 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z972,Z4735,Z972,Z972⟩,⟨Z1606,(R (R Z5568 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u49 Z2523 49),(R Z6402 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u14 Z256 14),Z3874,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1119,Z4950,Z1119,Z1119⟩,⟨(R u45 Z1873 45),(R Z5727 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2781 u120 120),Z6554,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4234,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1311,(R Z5249 u91 91),Z1311,Z1311⟩,⟨Z2144,(R Z6028 u64 64),Z2144,Z2144⟩,⟨(R u60 Z3056 60),(R (R Z6791 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z594,(R (R Z4454 u56 56) u120 120),Z594,Z594⟩,⟨(R u60 Z1431 60),Z5422,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6202,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3424,(R (R Z7305 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3708,(R Z7510 u88 88),(R u1 Z102 1)⟩,⟨Z998,Z4785,Z998,Z998⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5603,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),Z6438,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z296,Z3986,Z296,Z296⟩,⟨Z1158,(R (R Z4987 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1945,(R (R Z5803 u56 56) u120 120),Z1945,Z1945⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6592,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z477 14),Z4286,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1345,(R Z5287 u103 103),Z1345,Z1345⟩,⟨(R Z2210 u44 44),Z6068,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3199,Z6879,Z3199,Z3199⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4522 u103 103),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1484 93),(R Z5449 u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6252,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3467,(R (R Z7405 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z20 65)⟩,⟨Z894,(R Z4626 u103 103),Z894,Z894⟩,⟨(R u29 Z1504 29),Z5494,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u108 Z2467 108),(R (R Z6312 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R Z166 u36 36),Z3765,(R Z7641 u88 88),(R Z166 u36 36)⟩,⟨Z1031,Z4827,Z1031,Z1031⟩,⟨(R Z1787 u36 36),(R Z5658 u91 91),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2613 113),(R Z6482 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z343,Z4058,Z343,Z343⟩,⟨(R Z1199 u88 88),(R (R Z5047 u56 56) u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1987,Z5958,Z1987,Z1987⟩,⟨(R u60 Z2962 60),Z6668,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z522,(R Z4340 u103 103),Z522,Z522⟩,⟨Z1375,(R (R Z5336 u56 56) u120 120),Z1375,Z1375⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6126,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3320,(R (R Z7069 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R (R Z7453 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z933,Z4668,Z933,Z933⟩,⟨(R u29 Z1556 29),Z5537,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),(R Z6356 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3821,(R Z7790 u64 64),(R u1 Z195 1)⟩,⟨Z1095,(R (R Z4890 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5693 u91 91),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2743,Z6524,Z2743,Z2743⟩⟩,⟨⟨Z369,Z4192,Z369,Z369⟩,⟨(R Z1226 u56 56),(R Z5223 u91 91),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R (R Z2055 u36 36) u56 56),Z5996,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z6733 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z562 u91 91),Z4402,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1418,(R Z5392 u103 103),Z1418,Z1418⟩,⟨(R u109 Z2320 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3359,(R (R Z7188 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3668,(R (R Z7486 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z985,(R Z4739 u91 91),Z985,Z985⟩,⟨(R (R Z1630 u16 16) u64 64),Z5579,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),Z6410,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u14 Z264 14),Z3878,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1139,Z4957,Z1139,Z1139⟩,⟨(R u45 Z1886 45),Z5733,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2785,Z6562,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z447 65),Z4248,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,(R (R (R Z5254 u56 56) u91 91) u120 120),Z1322,Z1322⟩,⟨(R Z2157 u44 44),Z6038,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6804,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z605,(R (R Z4482 u91 91) u103 103),Z605,Z605⟩,⟨Z1451,(R Z5431 u91 91),Z1451,Z1451⟩,⟨(R u45 Z2337 45),Z6216,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3437,Z7323,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,Z7562,(R u65 Z116 65)⟩,⟨Z1002,Z4792,Z1002,Z1002⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5619,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,(R Z6446 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z300,Z3992,Z300,Z300⟩,⟨Z1167,(R Z4996 u91 91),Z1167,Z1167⟩,⟨Z1957,(R Z5821 u103 103),Z1957,Z1957⟩,⟨(R u49 Z2895 49),Z6608,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z495,Z4294,Z495,Z495⟩,⟨Z1350,(R (R Z5303 u56 56) u120 120),Z1350,Z1350⟩,⟨(R u108 Z2219 108),Z6082,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3209,(R (R Z6932 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z767,Z4536,Z767,Z767⟩,⟨(R u93 Z1488 93),Z5457,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z6260,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3495,(R (R Z7409 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z24 65)⟩,⟨Z906,(R Z4632 u103 103),Z906,Z906⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5516,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2475,(R (R Z6320 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u100 Z174 100),Z3774,(R (R Z7686 u64 64) u88 88),(R u100 Z174 100)⟩,⟨(R Z1038 u88 88),Z4836,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u100 Z1800 100),(R Z5673 u91 91),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2617 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4066,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1204,Z5194,Z1204,Z1204⟩,⟨Z1994,(R (R Z5970 u16 16) u80 80),Z1994,Z1994⟩,⟨Z2979,Z6680,Z2979,Z2979⟩⟩,⟨⟨Z529,Z4352,Z529,Z529⟩,⟨Z1380,(R Z5352 u91 91),Z1380,Z1380⟩,⟨(R u45 Z2298 45),Z6136,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3327,(R (R Z7074 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R (R Z7462 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z945,(R (R Z4694 u56 56) u120 120),Z945,Z945⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5552,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2514 113),Z6368,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R Z7811 u64 64),(R u65 Z221 65)⟩,⟨Z1105,Z4928,Z1105,Z1105⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R (R Z5703 u56 56) u91 91) u120 120),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R Z2757 u56 56),Z6534,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z379 u16 16),Z4202,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 Z1266 29),Z5230,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2084 45),Z6008,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 Z3018 63),(R (R Z6779 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z568,(R Z4422 u91 91),Z568,Z568⟩,⟨(R u60 Z1422 60),Z5403,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2324 109),(R Z6186 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3375,(R (R Z7199 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3684,Z7490,Z88⟩,⟨Z990,Z4749,Z990,Z990⟩,⟨Z1645,(R (R Z5590 u91 91) u103 103),Z1645,Z1645⟩,⟨(R u49 Z2531 49),Z6418,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z277,Z3882,Z277,Z277⟩,⟨(R Z1144 u88 88),Z4968,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1920 u103 103),(R (R Z5743 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z2802 63),Z6572,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u14 Z460 14),Z4262,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1329,Z5261,Z1329,Z1329⟩,⟨(R u108 Z2177 108),Z6052,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6815,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4494 u91 91),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1463 u91 91) u124 124),Z5436,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u109 Z2357 109),Z6228,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3455,(R Z7376 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R Z7575 u88 88),(R u65 Z126 65)⟩,⟨Z1006,(R Z4801 u91 91),Z1006,Z1006⟩,⟨(R Z1733 u36 36),(R Z5627 u103 103),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2579 49),(R Z6454 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z315,(R Z4004 u91 91),Z315,Z315⟩,⟨Z1172,Z5003,Z1172,Z1172⟩,⟨Z1967,(R Z5830 u103 103),Z1967,Z1967⟩,⟨(R u113 Z2933 113),Z6618,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4308,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1355,Z5314,Z1355,Z1355⟩,⟨(R u108 Z2224 108),Z6090,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z6936 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4546,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1492 93),(R Z5473 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),Z6278,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3501,(R (R Z7413 u16 16) u80 80),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,(R (R Z7439 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z921,(R Z4644 u103 103),Z921,Z921⟩,⟨(R u93 Z1528 93),(R (R Z5524 u91 91) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2491 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3799,Z7723,(R u100 Z180 100)⟩,⟨(R u29 Z1044 29),(R Z4847 u91 91),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1847 100),(R Z5678 u91 91),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2664 100),Z6500,(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨Z354,(R Z4092 u103 103),Z354,Z354⟩,⟨Z1212,Z5203,Z1212,Z1212⟩,⟨Z2030,Z5980,Z2030,Z2030⟩,⟨(R Z2993 u124 124),Z6696,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z542,Z4370,Z542,Z542⟩,⟨Z1384,Z5368,Z1384,Z1384⟩,⟨(R u45 Z2306 45),Z6150,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3335,(R (R Z7080 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,(R (R Z7466 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z959,Z4704,Z959,Z959⟩,⟨(R u93 Z1581 93),(R Z5561 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2518 113),Z6386,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z244,Z3861,(R Z7845 u64 64),Z244⟩,⟨Z1111,Z4943,Z1111,Z1111⟩,⟨(R u100 Z1863 100),Z5720,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2777,Z6546,Z2777,Z2777⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4222 u103 103),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1299 93),Z5240,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),Z6016,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R Z6784 u16 16) u80 80),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4446,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u60 Z1426 60),(R (R Z5413 u56 56) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2329,Z6194,Z2329,Z2329⟩,⟨Z3392,(R Z7291 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3703,(R Z7500 u64 64),(R u1 Z92 1)⟩,⟨Z994,(R Z4772 u91 91),Z994,Z994⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5594 u56 56) u91 91) u120 120),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),Z6430,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z289,Z3886,Z289,Z289⟩,⟨Z1148,(R Z4979 u91 91),Z1148,Z1148⟩,⟨Z1936,(R Z5791 u103 103),Z1936,Z1936⟩,⟨(R Z2810 u56 56),Z6584,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u14 Z471 14),Z4278,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1337,(R Z5277 u103 103),Z1337,Z1337⟩,⟨Z2189,Z6060,Z2189,Z2189⟩,⟨(R Z3183 u61 61),(R (R Z6828 u64 64) u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R (R Z4500 u56 56) u91 91) u120 120),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1473 29),(R Z5443 u91 91),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2363 109),Z6244,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3462,(R (R Z7400 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,Z7586,(R u65 Z130 65)⟩,⟨Z1017,(R Z4814 u91 91),Z1017,Z1017⟩,⟨Z1737,Z5638,Z1737,Z1737⟩,⟨(R u49 Z2589 49),(R Z6462 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z321,(R Z4018 u103 103),Z321,Z321⟩,⟨Z1191,Z5024,Z1191,Z1191⟩,⟨Z1973,(R (R Z5843 u56 56) u120 120),Z1973,Z1973⟩,⟨(R u60 Z2947 60),(R Z6628 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z510 u78 78),Z4318,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1359,Z5321,Z1359,Z1359⟩,⟨(R u108 Z2269 108),Z6102,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4600,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1496 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,Z6288,Z2435,Z2435⟩,⟨Z3528,(R (R Z7418 u16 16) u80 80),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34209 ok34209)
