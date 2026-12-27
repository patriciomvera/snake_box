import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s33238 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 9076870015751124008968) (lf 57349)) (node (lf 972861642219094152) (lf 7526956208386795044880) (lf 1108019663248212084) (lf 972861642219094152)) (node (lf 35737953443865) (lf 7896071241543333707806) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101305037) (lf 891797947766325260) (lf 15101305037) (lf 15101305037))) (node (node (lf 13356032135) (lf 3424633) (lf 9076870019049658892302) (lf 13356032135)) (node (lf 88858040197222780681601030) (lf 819734304535265296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 516127) (lf 7379508371979579588652) (lf 516127) (lf 516127)) (node (lf 16443613413) (lf 1130534358420930582) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835717) (lf 878294296917508126) (lf 134152767569976) (lf 112711552835717)) (node (lf 7315234853) (lf 864774696976515096) (lf 7315234853) (lf 7315234853)) (node (lf 128107668906183) (lf 95665028497454) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911023) (lf 1071957876786708536) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516071190675) (lf 95665028358190) (lf 972886382303821862) (lf 99516071190675)) (node (lf 64325255864357) (lf 7527091322972686172188) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308434414017740820) (lf 123158187999296) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260675) (lf 6051171642093026263048) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3375433) (lf 127552744914956) (lf 1204363)) (node (lf 103914386137229) (lf 6198817656675055681552) (lf 103914386137229) (lf 103914386137229)) (node (lf 833265998702641304) (lf 7084324435803647606824) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1826975) (lf 747682759824424974) (lf 1826975) (lf 1826975))) (node (node (lf 110510650499207) (lf 756694357259911184) (lf 972885281584218132) (lf 110510650499207)) (node (lf 1384489) (lf 117657408552976) (lf 1384489) (lf 1384489)) (node (lf 140750441906360) (lf 7896071249239915102252) (lf 140750441906360) (lf 140750441906360)) (node (lf 6912794663) (lf 2056408) (lf 6912794663) (lf 6912794663))) (node (node (lf 87420906365067) (lf 10940039198) (lf 15839461484) (lf 87420906365067)) (node (lf 3154436111) (lf 6198817663272125448220) (lf 3154436111) (lf 3154436111)) (node (lf 1679563) (lf 105565196386356) (lf 1679563) (lf 1679563)) (node (lf 7852679253) (lf 1098986071620747332) (lf 7852679253) (lf 7852679253))) (node (node (lf 30238650343447) (lf 918834384642424867) (lf 1044953873154637880) (lf 30238650343447)) (node (lf 134702322458773) (lf 918820093407363100) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 123158993305676) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211535) (lf 6124994647185017716744) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 81373390077966) (lf 4630814725)) (node (lf 999903581552459918) (lf 7527028265980833103888) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564843) (lf 810740299420041256) (lf 1564843) (lf 1564843)) (node (lf 843843) (lf 10403086356) (lf 843843) (lf 843843))) (node (node (lf 7379454317793767399556) (lf 878288798956634136) (lf 17181098006) (lf 7379454317793767399556)) (node (lf 57727112224777) (lf 711652309645639704) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026932878649893058) (lf 117659287601196) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047028777) (lf 891802896575283236) (lf 7047028777) (lf 7047028777))) (node (node (lf 6420178585566483398790) (lf 783720904101576748) (lf 7231871364596804927524) (lf 6420178585566483398790)) (node (lf 4362461229) (lf 8264898035527627112476) (lf 4362461229) (lf 4362461229)) (node (lf 130305886822541) (lf 7527136373262611120182) (lf 130305886822541) (lf 130305886822541)) (node (lf 135805928259766) (lf 140754334302278) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118209782161559) (lf 12886237248) (lf 1071975471724216388) (lf 118209782161559)) (node (lf 93696104730989123407855638) (lf 756691606333358110) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866687640) (lf 10402988040) (lf 123159866687640) (lf 123159866687640)) (node (lf 3408159) (lf 972867688592605192) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 7305649321597894688782) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 7527055287578597376016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559221) (lf 109962437656616) (lf 12953559221) (lf 12953559221)) (node (lf 1990819) (lf 1071941933398343700) (lf 1990819) (lf 1990819))) (node (node (lf 80999653353768227677749252) (lf 878296495806578716) (lf 17181212708) (lf 80999653353768227677749252)) (node (lf 1044936279962468516) (lf 7895990173451506008088) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8486466154191170060422) (lf 7379562416274619760686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 1044926383417786406) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 94568939651116) (lf 1098997067341004836) (lf 14161191059)) (node (lf 7583834153) (lf 7527055294175667142684) (lf 7583834153) (lf 7583834153)) (node (lf 1646737) (lf 963870383332311094) (lf 1646737) (lf 1646737)) (node (lf 210014640652382) (lf 1071986464089030764) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 31337759301641) (lf 1335380) (lf 9003056051943247773766) (lf 31337759301641)) (node (lf 1515577) (lf 7084360459103108497438) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 1130533257969762312) (lf 1827019) (lf 1827019)) (node (lf 3244331) (lf 8707754990291166740488) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548871) (lf 3522881) (lf 1153056753664835592) (lf 548871)) (node (lf 972878684850651272) (lf 83572547584016) (lf 9076897090125446414440) (lf 972878684850651272)) (node (lf 106115288719541) (lf 109961766567966) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 1044920335097200652) (lf 1826911) (lf 1826911))) (node (node (lf 22541666230281) (lf 3219847) (lf 101165002326036) (lf 22541666230281)) (node (lf 88859811120685952352403462) (lf 864770298930003984) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 8264952087519248678956) (lf 12819292335) (lf 12819292335)) (node (lf 16443547813) (lf 11141341222) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046280383705464964) (lf 878297595452440606) (lf 14497120324) (lf 7527046280383705464964)) (node (lf 130303739125925) (lf 8265042148516679974936) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638012101) (lf 123156980039726) (lf 15638012101) (lf 15638012101)) (node (lf 7584211049) (lf 140749837656120) (lf 7584211049) (lf 7584211049))) (node (node (lf 99516071190661) (lf 13087653934) (lf 1071975469710950438) (lf 99516071190661)) (node (lf 93091568007182266614972436) (lf 100066027552796) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104422856248672326) (lf 1008916274136907848) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3449251) (lf 8707502788712033533960) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3440973) (lf 17181016076) (lf 1597587)) (node (lf 990895282651873420) (lf 6715326490739862650896) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499763) (lf 774711502401011752) (lf 499763) (lf 499763)) (node (lf 193520556818524) (lf 891797947900542990) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 92918464454789) (lf 783705504496336912) (lf 1044953870738718740) (lf 92918464454789)) (node (lf 57727112241189) (lf 5829873772398985314328) (lf 57727112241189) (lf 57727112241189)) (node (lf 680003) (lf 8265042159511796252716) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 15973179502) (lf 15638257831) (lf 15638257831))) (node (node (lf 96216999387271) (lf 878296496611885096) (lf 2097368) (lf 96216999387271)) (node (lf 61026049810471) (lf 7084261378811794538524) (lf 61026049810471) (lf 61026049810471)) (node (lf 59929625468997) (lf 109963242962996) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443654324) (lf 140754334285892) (lf 16443654324) (lf 16443654324))) (node (node (lf 47830836371475) (lf 107214598438966) (lf 140751985377336) (lf 47830836371475)) (node (lf 9002839869819446395028) (lf 85769423847452) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 15033172052) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162391) (lf 91268592222216) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 1153003977508569102) (lf 13221568645)) (node (lf 352291) (lf 6420241635954756255760) (lf 352291) (lf 352291)) (node (lf 1466523) (lf 7896026211044618059816) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 747682760227078164) (lf 1925349) (lf 1925349))) (node (node (lf 9597722763) (lf 878297595049787416) (lf 1153030366324899862) (lf 9597722763)) (node (lf 57728185999369) (lf 6641584554839210524696) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026932878448541828) (lf 6715425586424339398702) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108541542600) (lf 1130531060825522212) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1140973577) (lf 810742495423397932) (lf 1153012775078117412) (lf 1140973577)) (node (lf 3154452497) (lf 6641602571436743295004) (lf 3154452497) (lf 3154452497)) (node (lf 1663119) (lf 864791191529979958) (lf 1663119) (lf 1663119)) (node (lf 1112522164304265398) (lf 130856380489838) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615985488007) (lf 963880284506996808) (lf 9003056050843736145988) (lf 100615985488007)) (node (lf 135802102669479) (lf 7084324430306089467934) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 1130494775062216712) (lf 778333) (lf 778333)) (node (lf 3178789) (lf 1153011673687425032) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617434119) (lf 3178861) (lf 972868788506902542) (lf 2617434119)) (node (lf 99517145063557) (lf 95667175669776) (lf 99517145063557) (lf 99517145063557)) (node (lf 12685058205) (lf 117659019165736) (lf 12685058205) (lf 12685058205)) (node (lf 7852597349) (lf 10403102742) (lf 7852597349) (lf 7852597349))) (node (node (lf 112709673787531) (lf 819740898585133084) (lf 14496874534) (lf 112709673787531)) (node (lf 1044936279962452104) (lf 7084360455804573614104) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259986953) (lf 8265006131814288850990) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307497500845) (lf 1130534359494672422) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1220629) (lf 13087637548) (lf 1153051257985663012) (lf 1220629)) (node (lf 11216124825265393434640) (lf 95667980976156) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 15101173905) (lf 8265042170506912530496) (lf 15101173905) (lf 15101173905)) (node (lf 1720439936224313406) (lf 1130537662861443182) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1261038683667202056) (lf 14362001475) (lf 1153052359779008582) (lf 1261038683667202056)) (node (lf 3825655861) (lf 7896017198347805163550) (lf 3825655861) (lf 3825655861)) (node (lf 2056403) (lf 1130538755527983112) (lf 2056403) (lf 2056403)) (node (lf 3309873) (lf 1153030365385375752) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 8707529812508821061644) (lf 1138821)) (node (lf 1286299) (lf 6641530507245635469328) (lf 1153055660864077932) (lf 1286299)) (node (lf 106115288719513) (lf 10603888670) (lf 106115288719513) (lf 106115288719513)) (node (lf 778327) (lf 1130534357749841932) (lf 778327) (lf 778327))) (node (node (lf 79790579942186610048679940) (lf 3408255) (lf 129752305074196) (lf 79790579942186610048679940)) (node (lf 127004935774343) (lf 7527172381168909221904) (lf 127004935774343) (lf 127004935774343)) (node (lf 1441187619047702584) (lf 7527091331768779194412) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986815079) (lf 13153894427) (lf 7986815079) (lf 7986815079))) (node (node (lf 1171471) (lf 878307491057238046) (lf 134153572876356) (lf 1171471)) (node (lf 846771849111306380) (lf 112160387203096) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595131529) (lf 8264961099116549947444) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577896691) (lf 118760410406980) (lf 16577896691) (lf 16577896691))) (node (node (lf 810733705035423890) (lf 98961684193332) (lf 1153049059096592422) (lf 810733705035423890)) (node (lf 134702591025331) (lf 864776897878818844) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415315) (lf 1008916275210747976) (lf 135804250415315) (lf 135804250415315)) (node (lf 3227913) (lf 1152999579059339272) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 1153012773467504652) (lf 1409359877)) (node (lf 10551960965571011592206) (lf 8264852992934283558928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 417835) (lf 7379481348182792060968) (lf 417835) (lf 417835)) (node (lf 15101321433) (lf 1044920335231418382) (lf 15101321433) (lf 15101321433))) (node (node (lf 110511187435657) (lf 900827137522073616) (lf 9003074038853966594068) (lf 110511187435657)) (node (lf 31338833174537) (lf 7084252369413516525592) (lf 31338833174537) (lf 31338833174537)) (node (lf 1728707) (lf 7896125292435443646508) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 16846340214) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745239183) (lf 819747502097350696) (lf 134156257230956) (lf 11745239183)) (node (lf 131403384938639) (lf 86871887822876) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249052438445024641036) (lf 112162266251316) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2023543) (lf 1130531063107223622) (lf 2023543) (lf 2023543))) (node (node (lf 87421443301523) (lf 900825483422752832) (lf 1153052358839484472) (lf 87421443301523)) (node (lf 31339772796951) (lf 123155772080156) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061472918) (lf 15033303136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3424537) (lf 14496628744) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074183301) (lf 3473761) (lf 107761669537806) (lf 11074183301)) (node (lf 1400995) (lf 7527046280379342618640) (lf 1400995) (lf 1400995)) (node (lf 2056347) (lf 7379562412976084877352) (lf 2056347) (lf 2056347)) (node (lf 1925351) (lf 882790749048438804) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 963877532842246168) (lf 91270471270436) (lf 1155085)) (node (lf 101716168335497) (lf 6420241640352802766872) (lf 101716168335497) (lf 101716168335497)) (node (lf 12027664485213765386246) (lf 810743597954924590) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108541313192) (lf 1107975678689460260) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 9731956873) (lf 864785690750451747) (lf 1153029267752779812) (lf 9731956873)) (node (lf 7583686673) (lf 7527046286976412385308) (lf 7583686673) (lf 7583686673)) (node (lf 1958111) (lf 900819988549009462) (lf 1958111) (lf 1958111)) (node (lf 7852597305) (lf 1062977065811017832) (lf 7852597305) (lf 7852597305))) (node (node (lf 7895918115861830975622) (lf 112155823800355) (lf 1153055658179723332) (lf 7895918115861830975622)) (node (lf 135802505322663) (lf 774706004842872862) (lf 135802505322663) (lf 135802505322663)) (node (lf 680011) (lf 1130511267736879112) (lf 680011) (lf 680011)) (node (lf 3309861) (lf 9002758780282980319240) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3342701) (lf 972886380693209102) (lf 10134560903)) (node (lf 125906229436549) (lf 7527082309176361648144) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592303) (lf 6641611587432091074604) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 882790749182656534) (lf 7315693605) (lf 7315693605))) (node (node (lf 86321394720901) (lf 85767544659996) (lf 134151559610406) (lf 86321394720901)) (node (lf 11745468587) (lf 98966247473176) (lf 11745468587) (lf 11745468587)) (node (lf 1477237857281687560) (lf 900815590502498350) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 130307833036972) (lf 140754334040102) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 29139004497941) (lf 878301994572759086) (lf 8560118003799113007142) (lf 29139004497941)) (node (lf 12282405043) (lf 7527082315773431414812) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 918839884616663104) (lf 5839167571) (lf 5839167571)) (node (lf 17248813248) (lf 1130538762775740532) (lf 17248813248) (lf 17248813248))) (node (node (lf 101715094462601) (lf 1335408) (lf 1062977069904658536) (lf 101715094462601)) (node (lf 3825655849) (lf 7084369466302363254814) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956932425629850) (lf 698139315498287116) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3424565) (lf 1108004264716713992) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 101164465455116) (lf 1138823)) (node (lf 1286173) (lf 7526974222785304559632) (lf 1286173) (lf 1286173)) (node (lf 101716973658265) (lf 10604118046) (lf 101716973658265) (lf 101716973658265)) (node (lf 1843423) (lf 698140415144149006) (lf 1843423) (lf 1843423))) (node (node (lf 79791760605869320014209030) (lf 107214463729699) (lf 8707601874500905631764) (lf 79791760605869320014209030)) (node (lf 8486322024707362447522) (lf 1008885487811330064) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1153027620231151800) (lf 819749697698054188) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927751) (lf 13288824902) (lf 7449927751) (lf 7449927751))) (node (node (lf 81604190059559036492267526) (lf 107212987596830) (lf 127556637229126) (lf 81604190059559036492267526)) (node (lf 8707709974640019669132) (lf 117657945423896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906121) (lf 7527136372163099492404) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577880243) (lf 1062957274601717828) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 12080144436) (lf 1153055656166457382) (lf 1237015)) (node (lf 101716973625493) (lf 900805694897848348) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 112157702914124) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178765) (lf 7305577260705321746440) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 1044953870201847820) (lf 2483134469)) (node (lf 105014031999119) (lf 6641584550441164013584) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548459) (lf 95668786282536) (lf 1548459) (lf 1548459)) (node (lf 17248821465) (lf 1130534357884059662) (lf 17248821465) (lf 17248821465))) (node (node (lf 7379382255801213173892) (lf 10939924496) (lf 108861718052886) (lf 7379382255801213173892)) (node (lf 2751766537) (lf 85772107743256) (lf 2751766537) (lf 2751766537)) (node (lf 55531042086981) (lf 1008900880974118956) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 747687708499165220) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911367) (lf 918826693899681832) (lf 17181818990) (lf 96217938911367)) (node (lf 1071961176664260750) (lf 7084306414808068325404) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13758931085) (lf 117659824472116) (lf 13758931085) (lf 13758931085)) (node (lf 7986667575) (lf 1130534361642156102) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985504407) (lf 963877535526600768) (lf 9076689904751377694788) (lf 100615985504407)) (node (lf 65424767508503) (lf 6715371534432717832222) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441666201) (lf 1130481580922486792) (lf 119311441666201) (lf 119311441666201)) (node (lf 3440925) (lf 134149546344456) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3162467) (lf 130851414065166) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 6641611572038928285712) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575901) (lf 864783494948585512) (lf 4362575901) (lf 4362575901)) (node (lf 1990891) (lf 138003206012948) (lf 1990891) (lf 1990891))) (node (node (lf 42334217707533) (lf 711654507528044572) (lf 14496858148) (lf 42334217707533)) (node (lf 128105521160357) (lf 7895981166252251250712) (lf 128105521160357) (lf 128105521160357)) (node (lf 14430052551) (lf 7896026214343152943150) (lf 14430052551) (lf 14430052551)) (node (lf 13355938164705535279146) (lf 891803996086911014) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1543675923) (lf 918828887084204067) (lf 9002902910864219226148) (lf 1543675923)) (node (lf 4362444817) (lf 94568469331996) (lf 4362444817) (lf 4362444817)) (node (lf 1679561) (lf 8265060179407863906358) (lf 1679561) (lf 1679561)) (node (lf 206716105719864) (lf 1099005862830047336) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 7896026205551422750854) (lf 13691543628) (lf 1071975471858434118) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 783713202218582046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 138003205914632) (lf 1810635) (lf 1810635)) (node (lf 3227943) (lf 972885280778911752) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3309935) (lf 1062968268845580302) (lf 11208351879)) (node (lf 8412526037914533249156) (lf 7084369458605781860368) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228309023) (lf 8264925065921484406828) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 138003206029334) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479126669) (lf 10940022812) (lf 14497022008) (lf 112710479126669)) (node (lf 8633859947400709554314) (lf 8264961083723387158552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 8265060175009817395246) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584210991) (lf 1130512370469748792) (lf 7584210991) (lf 7584210991))) (node (node (lf 46732801187861) (lf 95668451049518) (lf 8707745999584586399782) (lf 46732801187861)) (node (lf 16308920467) (lf 810733702350274588) (lf 16308920467) (lf 16308920467)) (node (lf 1089988771729391762) (lf 12885590080) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3187075) (lf 8707493781512778776584) (lf 3187075) (lf 3187075))) (node (node (lf 119307280490633) (lf 6198790635077291409424) (lf 1099008065946943596) (lf 119307280490633)) (node (lf 4362543157) (lf 819742001116659742) (lf 4362543157) (lf 4362543157)) (node (lf 6510321693) (lf 747682759690207244) (lf 6510321693) (lf 6510321693)) (node (lf 3522871) (lf 1153049057083326472) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 1153052355618258952) (lf 90117)) (node (lf 972878684850667668) (lf 684626313834856464) (lf 140753864687732) (lf 972878684850667668)) (node (lf 4362543145) (lf 864777997390446622) (lf 4362543145) (lf 4362543145)) (node (lf 15101304989) (lf 1130512367516958732) (lf 15101304989) (lf 15101304989))) (node (node (lf 7305658333200028598407) (lf 3449251) (lf 1153052356020912142) (lf 7305658333200028598407)) (node (lf 88859811120685952419553314) (lf 100065222246416) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575607) (lf 7527082324569524437036) (lf 12953575607) (lf 12953575607)) (node (lf 15906676933) (lf 1130538756467507222) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552966797) (lf 774708756708950046) (lf 135252279214136) (lf 112711552966797)) (node (lf 7315234829) (lf 7896071238244798824472) (lf 7315234829) (lf 7315234829)) (node (lf 119310502125705) (lf 11677630510) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407344877742) (lf 1130534360702631992) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339626131) (lf 107214061568046) (lf 8707755006783841157158) (lf 99516339626131)) (node (lf 64325255864341) (lf 819740899725983772) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262509764628) (lf 12885819456) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3293443) (lf 6124958618387998687240) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3457353) (lf 129751768203276) (lf 1335435)) (node (lf 846763051944411276) (lf 6346391609265000529936) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864792845495894168) (lf 7379472340983537303592) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1843297) (lf 1130494775464869902) (lf 1843297) (lf 1843297))) (node (node (lf 92919001325703) (lf 774708755769425936) (lf 972886381095862292) (lf 92919001325703)) (node (lf 2751782949) (lf 1008885488885170192) (lf 2751782949) (lf 2751782949)) (node (lf 565315) (lf 864785693971841068) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 15570526312) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387275) (lf 10603749406) (lf 15973679214) (lf 96216999387275)) (node (lf 7449468967) (lf 6346391615862070296604) (lf 7449468967) (lf 7449468967)) (node (lf 13758980235) (lf 900818887158333492) (lf 13758980235) (lf 13758980235)) (node (lf 7852433461) (lf 1130537660042870852) (lf 7852433461) (lf 7852433461))) (node (node (lf 47830836387863) (lf 100061195821110) (lf 1062968271664152632) (lf 47830836387863)) (node (lf 6936804533563976614036) (lf 112160655638556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164759) (lf 13691125836) (lf 135804116164759) (lf 135804116164759)) (node (lf 3244303) (lf 7305586267904576503816) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3473755) (lf 82472901722126) (lf 9463472261)) (node (lf 8191210140077751713934) (lf 756683907872915472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564827) (lf 98967321215016) (lf 1564827) (lf 1564827)) (node (lf 843811) (lf 16845537300) (lf 843811) (lf 843811))) (node (node (lf 1138699) (lf 756694357796782104) (lf 9076536757075279380502) (lf 1138699)) (node (lf 3825541129) (lf 8264852997332330070040) (lf 3825541129) (lf 3825541129)) (node (lf 918844288368394372) (lf 1008900882047959084) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807456308923179341512744) (lf 1130512369127571492) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1187857) (lf 878297596391964716) (lf 7305658340891777351716) (lf 1187857)) (node (lf 3154485265) (lf 756690506821730332) (lf 3154485265) (lf 3154485265)) (node (lf 8707854107422429315212) (lf 864791189650931766) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 135805928128694) (lf 127557845606504) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 100615985488019) (lf 12885450816) (lf 1108004268743245892) (lf 100615985488019)) (node (lf 101717107957927) (lf 92369580261406) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311374549144) (lf 16845438984) (lf 119311374549144) (lf 119311374549144)) (node (lf 3440927) (lf 8707601867903835865096) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543626759) (lf 3309929) (lf 1153011674090078222) (lf 1543626759)) (node (lf 99517413531813) (lf 783705505637187600) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559213) (lf 112161460944936) (lf 12953559213) (lf 12953559213)) (node (lf 8929278100447367282850) (lf 1130537656821645332) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000834017446539126980612) (lf 783712101566103580) (lf 101166210285606) (lf 81000834017446539126980612)) (node (lf 1044928033423917192) (lf 8264925054926368129048) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1646665) (lf 7527136368864564609070) (lf 1646665) (lf 1646665)) (node (lf 62129722466349) (lf 1130531060959739942) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013723795) (lf 107213927350316) (lf 8707908128071660404772) (lf 12013723795)) (node (lf 7583637521) (lf 783712102706954268) (lf 7583637521) (lf 7583637521)) (node (lf 1843345) (lf 117659958689846) (lf 1843345) (lf 1843345)) (node (lf 210014640652350) (lf 1130534364192292972) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 31337759285257) (lf 688195) (lf 1153049061244076102) (lf 31337759285257)) (node (lf 35737953558581) (lf 7379508364282998194206) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056415) (lf 1071941932593037320) (lf 2056415) (lf 2056415)) (node (lf 3178801) (lf 8781541966586139164680) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 78074720927756) (lf 548875)) (node (lf 237595) (lf 5829873768000938803216) (lf 1153055660595642472) (lf 237595)) (node (lf 101717107974313) (lf 918821191039942686) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510338135) (lf 1130531059214909452) (lf 6510338135) (lf 6510338135))) (node (node (lf 40133852274697) (lf 3416479) (lf 108861583835156) (lf 40133852274697)) (node (lf 100617059377319) (lf 8265006115321614434320) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292319) (lf 810742498443296812) (lf 12819292319) (lf 12819292319)) (node (lf 15369543845) (lf 16845684774) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046286980976582794) (lf 810737553727979550) (lf 127556503011396) (lf 7527046286980976582794)) (node (lf 130303739125901) (lf 109961363914776) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490495625) (lf 11677859886) (lf 13490495625) (lf 13490495625)) (node (lf 7584194665) (lf 140754334187576) (lf 7584194665) (lf 7584194665))) (node (node (lf 99516339626117) (lf 864790095440904244) (lf 1098997067475222566) (lf 99516339626117)) (node (lf 93091568025198314593222676) (lf 7527136358968959959068) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104422856248672278) (lf 109958679658568) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3547567) (lf 8781289765007005958152) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 972867688861040652) (lf 7158066364012550996100)) (node (lf 8117414155484147122316) (lf 7084261372214724771856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499739) (lf 94569274638376) (lf 499739) (lf 499739)) (node (lf 193520556818524) (lf 1130512367651176462) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 92919001325701) (lf 819734301515366416) (lf 1062968269248233492) (lf 92919001325701)) (node (lf 3825541159) (lf 6198808653873847435288) (lf 3825541159) (lf 3825541159)) (node (lf 1614019) (lf 900814490990870572) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 16846274670) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731956871) (lf 783718705078321192) (lf 129757942218856) (lf 9731956871)) (node (lf 61026049777679) (lf 7526983236581629083676) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 918833285667848244) (lf 59928551661581) (lf 59928551661581)) (node (lf 134706416615604) (lf 118760544624710) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 47832447049751) (lf 12215148598) (lf 8707908139066776682552) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 10469670940) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 917588) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211543) (lf 101164197019656) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 90169483231246) (lf 10000375941)) (node (lf 417827) (lf 6641602564839673528336) (lf 417827) (lf 417827)) (node (lf 2056371) (lf 8264961092519480180776) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 1130494775867523092) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 878301993096364056) (lf 1108004265656238102) (lf 13624254603)) (node (lf 101716168335525) (lf 7084306412609045069848) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 7084360467899201519662) (lf 1630279) (lf 1630279)) (node (lf 128108541542568) (lf 1062939682415673380) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1140957193) (lf 819749693805658147) (lf 8560118002699601379364) (lf 1140957193)) (node (lf 7583686697) (lf 6715389547731715719196) (lf 7583686697) (lf 7583686697)) (node (lf 1827015) (lf 105565330604086) (lf 1827015) (lf 1827015)) (node (lf 7986913385) (lf 138004682965102) (lf 7986913385) (lf 7986913385))) (node (node (lf 118208171532423) (lf 109964249923656) (lf 1153049061109858372) (lf 118208171532423)) (node (lf 135802102669463) (lf 7527046288075924013086) (lf 135802102669463) (lf 135802102669463)) (node (lf 761939) (lf 828747552714588168) (lf 761939) (lf 761939)) (node (lf 3195173) (lf 7231871349203642138632) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764917767) (lf 3195245) (lf 1153012773601722382) (lf 4764917767)) (node (lf 125906229469349) (lf 6715425569931664982032) (lf 125906229469349) (lf 125906229469349)) (node (lf 12684992669) (lf 1008898683024703528) (lf 12684992669) (lf 12684992669)) (node (lf 7047258181) (lf 738675561106538518) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049483) (lf 900805692213452828) (lf 127554489745446) (lf 95118293049483)) (node (lf 1400875) (lf 7379508360984463310872) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 864786793483468846) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307833233612) (lf 1130537658029604902) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 15944596496403) (lf 810743601377476654) (lf 1153052357497307172) (lf 15944596496403)) (node (lf 1466419) (lf 6715425576528734748700) (lf 1466419) (lf 1466419)) (node (lf 15101141137) (lf 900825486107148352) (lf 15101141137) (lf 15101141137)) (node (lf 2105568) (lf 1130538762373087342) (lf 2105568) (lf 2105568))) (node (node (lf 84122774184073) (lf 14362894422) (lf 9076897071433748742214) (lf 84122774184073)) (node (lf 35737953558569) (lf 8264952079822667284510) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728667) (lf 140747891343368) (lf 1728667) (lf 1728667)) (node (lf 3195187) (lf 1044953869933412360) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 82472767504396) (lf 1204357)) (node (lf 1302683) (lf 6715317483540607893520) (lf 1153055660998295662) (lf 1302683)) (node (lf 101717107875993) (lf 963857189192777758) (lf 101717107875993) (lf 101717107875993)) (node (lf 6376054815) (lf 1098963530625744908) (lf 6376054815) (lf 6376054815))) (node (node (lf 79791760533807327459983364) (lf 3441023) (lf 134150351650836) (lf 79791760533807327459983364)) (node (lf 100617059360903) (lf 8265042144118633463824) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197744825) (lf 819749695819005996) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274567) (lf 13154607172) (lf 7047274567) (lf 7047274567))) (node (node (lf 25839664226315) (lf 918841536971112478) (lf 135253084520516) (lf 25839664226315)) (node (lf 1062952877763674276) (lf 1008889885857841176) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15638143177) (lf 819754095744565300) (lf 15638143177) (lf 15638143177)) (node (lf 16443662547) (lf 138003206406212) (lf 16443662547) (lf 16443662547))) (node (node (lf 810731505810817156) (lf 963869287243235380) (lf 8781713119864653971494) (lf 810731505810817156)) (node (lf 134702322573461) (lf 105563585773596) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748119) (lf 123158724870216) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293449) (lf 81372987424776) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3473749) (lf 972878683977482252) (lf 2483101701)) (node (lf 10551960982613777399830) (lf 86871082516496) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11584834534455200006170) (lf 7895990182247599030312) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 17248821471) (lf 1130531059349127182) (lf 17248821471) (lf 17248821471))) (node (node (lf 110512261177481) (lf 79170474893328) (lf 90170020102166) (lf 110512261177481)) (node (lf 57728185999399) (lf 7379400274593406222360) (lf 57728185999399) (lf 57728185999399)) (node (lf 1613893) (lf 918828889500385324) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 2097179) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911371) (lf 878301994170105896) (lf 135255768875116) (lf 96217938911371)) (node (lf 855780147877691534) (lf 6346436651858344083484) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12249124504285601153036) (lf 1008905279020630068) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 974963) (lf 1062958374113345606) (lf 974963) (lf 974963))) (node (node (lf 100615582834835) (lf 900827140743299136) (lf 1153055657374416952) (lf 100615582834835)) (node (lf 65424767508531) (lf 10469900316) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798001593970114710) (lf 698134917183275016) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3490073) (lf 127552476479496) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 14496677902) (lf 13221666949)) (node (lf 1466531) (lf 774698306382430224) (lf 1466531) (lf 1466531)) (node (lf 9224227824150015983770) (lf 864783493069537320) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990887) (lf 891797948303196180) (lf 1990887) (lf 1990887))) (node (node (lf 24740957888523) (lf 107212585173016) (lf 101166076067876) (lf 24740957888523)) (node (lf 128105521160359) (lf 6641602569237720039448) (lf 128105521160359) (lf 128105521160359)) (node (lf 12027736542807803314182) (lf 98967723868206) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108407095464) (lf 1130504672680280102) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 9731940489) (lf 864785697394393132) (lf 972886382169604132) (lf 9731940489)) (node (lf 4362444841) (lf 774704903452196892) (lf 4362444841) (lf 4362444841)) (node (lf 1958031) (lf 109963377180726) (lf 1958031) (lf 1958031)) (node (lf 206716105818216) (lf 1130533264412213352) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 7896026205551489900690) (lf 112155823800387) (lf 1153056757691367492) (lf 7896026205551489900690)) (node (lf 135801968320663) (lf 94568603549726) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287955020955674) (lf 891797947497889800) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3326245) (lf 1153012773199069192) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3162479) (lf 8707754993589701623822) (lf 11208302727)) (node (lf 6641602578041397330052) (lf 810727103401459728) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592287) (lf 7084333445201925619756) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 1130511268676403222) (lf 7852564549) (lf 7852564549))) (node (node (lf 95117487743109) (lf 963856087936163868) (lf 135251071254566) (lf 95117487743109)) (node (lf 11611234443) (lf 7084369463003828371480) (lf 11611234443) (lf 11611234443)) (node (lf 13490512069) (lf 109962840309806) (lf 13490512069) (lf 13490512069)) (node (lf 1067481769849749676) (lf 882806692436803640) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46731190542357) (lf 864786796906020910) (lf 1153022670817132582) (lf 46731190542357)) (node (lf 12148170899) (lf 810733700471226396) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 112163071557696) (lf 16309215443) (lf 16309215443)) (node (lf 17248813248) (lf 140754334679156) (lf 17248813248) (lf 17248813248))) (node (node (lf 119307280507017) (lf 917571) (lf 1099005866923688040) (lf 119307280507017)) (node (lf 3825655833) (lf 7527091324072197799966) (lf 3825655833) (lf 3825655833)) (node (lf 1810525) (lf 698140415009931276) (lf 1810525) (lf 1810525)) (node (lf 3522869) (lf 140751984984072) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 107761535320076) (lf 1204359)) (node (lf 10478164980977407000588) (lf 702640712344371216) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288604825) (lf 6420241649148895789096) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101321375) (lf 1130485979371716622) (lf 15101321375) (lf 15101321375))) (node (node (lf 79791760605869320014209028) (lf 684626312694005776) (lf 972868788909555732) (lf 79791760605869320014209028)) (node (lf 8486285992611741450374) (lf 79172354080784) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1153027620231151800) (lf 100067101294636) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927719) (lf 16845946950) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961448974183116652550) (lf 963857187447791646) (lf 134153707094086) (lf 9961448974183116652550)) (node (lf 1062952877763625100) (lf 1008889886931681304) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560262138234951729288) (lf 864790090139303988) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16309182643) (lf 1130533261996294212) (lf 16309182643) (lf 16309182643))) (node (node (lf 17044108140563) (lf 13087703092) (lf 1153029269094957112) (lf 17044108140563)) (node (lf 134702591025317) (lf 109961632350236) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 13690896460) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195149) (lf 8559955857719852957704) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 1062968268711362572) (lf 4630618117)) (node (lf 855771350710796430) (lf 6715371526736136437776) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548443) (lf 7084360464600666636328) (lf 1548443) (lf 1548443)) (node (lf 1153045214564942040) (lf 1130537656418992142) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7379454313395251101828) (lf 9664225296) (lf 14496743446) (lf 7379454313395251101828)) (node (lf 7046766629) (lf 6346391613663047041048) (lf 7046766629) (lf 7046766629)) (node (lf 97926681079912863791333380) (lf 94565516869676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584161865) (lf 828752501791981604) (lf 7584161865) (lf 7584161865))) (node (node (lf 10671480967) (lf 107213658914856) (lf 17181868148) (lf 10671480967)) (node (lf 1071961176664227982) (lf 7379454319987958022172) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15906611405) (lf 123157382692916) (lf 15906611405) (lf 15906611405)) (node (lf 7986667575) (lf 1098987171132375110) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171548823) (lf 105564055928896) (lf 1153030369411907652) (lf 118208171548823)) (node (lf 65424633258007) (lf 7084306415907579953182) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709622395033) (lf 698139315229851656) (lf 123709622395033) (lf 123709622395033)) (node (lf 3473693) (lf 17180983304) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1006706695) (lf 3309923) (lf 134149948997646) (lf 1006706695)) (node (lf 88255274414894044227608610) (lf 6715398548333900709904) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4094074925) (lf 105564391079976) (lf 4094074925) (lf 4094074925)) (node (lf 1925315) (lf 1044920335634071572) (lf 1925315) (lf 1925315))) (node (node (lf 24740957888517) (lf 878288799225069596) (lf 127554355527716) (lf 24740957888517)) (node (lf 128104447385737) (lf 94568200896536) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503909063) (lf 8264961095818015064110) (lf 15503909063) (lf 15503909063)) (node (lf 16040960235) (lf 1130512369261789222) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422740499) (lf 918828892922937388) (lf 9076689887159191650340) (lf 3422740499)) (node (lf 7583834157) (lf 6641611578635998052380) (lf 7583834157) (lf 7583834157)) (node (lf 1843405) (lf 112162400469046) (lf 1843405) (lf 1843405)) (node (lf 206715971502136) (lf 1108013062084804712) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 1253401) (lf 13690830915) (lf 1098997069622706246) (lf 1253401)) (node (lf 9076626847213796245654) (lf 7895990176750040891422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 1044920334828765192) (lf 2056413) (lf 2056413)) (node (lf 3260711) (lf 8707745983091911983112) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355835527) (lf 3342703) (lf 1071975468100337678) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 7379517363785671557136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516151) (lf 783720900679024684) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 1044920335768289302) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552868493) (lf 10469531676) (lf 127555697705016) (lf 112711552868493)) (node (lf 1417261) (lf 100065759117336) (lf 1417261) (lf 1417261)) (node (lf 14564270279) (lf 918829989012013102) (lf 14564270279) (lf 14564270279)) (node (lf 7449927727) (lf 138003206307896) (lf 7449927727) (lf 7449927727))) (node (node (lf 83417800140907063963435012) (lf 963877534318641198) (lf 8781532975879558823974) (lf 83417800140907063963435012)) (node (lf 8929043885775664726162) (lf 98966515908636) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 963875880890449984) (lf 64327135043605) (lf 64327135043605)) (node (lf 3195139) (lf 5460875831733246869512) (lf 3195139) (lf 3195139))) (node (node (lf 119309428007061) (lf 6420151563962208682000) (lf 140753327816812) (lf 119309428007061)) (node (lf 31339638497305) (lf 100066161770526) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241820749) (lf 1130494775330652172) (lf 6241820749) (lf 6241820749)) (node (lf 3359035) (lf 9003074032256896827400) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548869) (lf 3408193) (lf 9076897037348888281096) (lf 548869)) (node (lf 7969822186296669536392) (lf 8264825971336519286800) (lf 140753998905462) (lf 7969822186296669536392)) (node (lf 4362543129) (lf 105563719991326) (lf 4362543129) (lf 4362543129)) (node (lf 14832738461) (lf 118757658820620) (lf 14832738461) (lf 14832738461))) (node (node (lf 1122313) (lf 3539321) (lf 1153056754067488782) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 7379562399781945344016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575599) (lf 810742496564248620) (lf 12953575599) (lf 12953575599)) (node (lf 15906676901) (lf 11007123492) (lf 15906676901) (lf 15906676901))) (node (node (lf 6346382602072256233604) (lf 878296495940796446) (lf 17181376568) (lf 6346382602072256233604)) (node (lf 59926403915789) (lf 105563317338136) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 117659421818926) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129856946281) (lf 1130537659237564472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86321931657349) (lf 11678277678) (lf 8781541983078813581350) (lf 86321931657349)) (node (lf 64324987297813) (lf 7896026204447548293148) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 918844282663174216) (lf 1761367) (lf 1761367)) (node (lf 3326211) (lf 7305550239107557474312) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3375437) (lf 130851279847436) (lf 1597579)) (node (lf 990878240020267148) (lf 6420178585559972954128) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864792845361676440) (lf 7527046293573482151976) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 193520556818524) (lf 1130504671069667342) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 110511187370119) (lf 878296495001272336) (lf 8707754996888236507156) (lf 110511187370119)) (node (lf 31338833174565) (lf 123154966773776) (lf 31338833174565) (lf 31338833174565)) (node (lf 581699) (lf 105564659515436) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 16846225512) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956875) (lf 13087522846) (lf 16376332404) (lf 9731956875)) (node (lf 7449600047) (lf 6641539521041959993372) (lf 7449600047) (lf 7449600047)) (node (lf 1663115) (lf 8265042163909842763828) (lf 1663115) (lf 1663115)) (node (lf 16443654372) (lf 1107993270875504708) (lf 16443654372) (lf 16443654372))) (node (node (lf 47832447000599) (lf 107214598209590) (lf 1098997068683182136) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 963856087936303132) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 117655261069396) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195157) (lf 8781325793804024987656) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 7231799294908138962958) (lf 10000343173)) (node (lf 303139) (lf 756683909751963664) (lf 303139) (lf 303139)) (node (lf 2056383) (lf 7084369471799921393704) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 738675560972320788) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1006739467) (lf 774708756306296856) (lf 7305658333195195957270) (lf 1006739467)) (node (lf 7046897705) (lf 86871619387416) (lf 7046897705) (lf 7046897705)) (node (lf 8412634141899923931268) (lf 123156845821996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608430249) (lf 118758262923300) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9346855575561) (lf 810742494416699427) (lf 8560036937906308562980) (lf 9346855575561)) (node (lf 7583686701) (lf 92369446043676) (lf 7583686701) (lf 7583686701)) (node (lf 1663175) (lf 7896071254737473241142) (lf 1663175) (lf 1663175)) (node (lf 1112522164304265398) (lf 138004280311912) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118208171532435) (lf 13087801408) (lf 140751985475652) (lf 118208171532435)) (node (lf 105015777091751) (lf 6641602572536254922782) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008925627905540248) (lf 738675560167014408) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3490079) (lf 8781388844198808289288) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3342697) (lf 7231871352502177021966) (lf 2617368583)) (node (lf 95119098552453) (lf 8264925050528321617936) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559197) (lf 11274977320) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 1107970730417373204) (lf 1876069) (lf 1876069))) (node (node (lf 86321394720907) (lf 878297595318222876) (lf 107763280150566) (lf 86321394720907)) (node (lf 8560118005452542083208) (lf 95667712540696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259987013) (lf 864786791604420654) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016382146554406048989228) (lf 1062940781927301158) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161207443) (lf 11544059948) (lf 9003056033251550101540) (lf 14161207443)) (node (lf 7583834129) (lf 7895990175650529263644) (lf 7583834129) (lf 7583834129)) (node (lf 15101173961) (lf 123157516910646) (lf 15101173961) (lf 15101173961)) (node (lf 210014640521278) (lf 1099008061853302892) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1261038683667218452) (lf 1597524) (lf 9003074066341757288518) (lf 1261038683667218452)) (node (lf 31339772813353) (lf 7527082316872943042590) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826971) (lf 1130534357481406472) (lf 1826971) (lf 1826971)) (node (lf 3211569) (lf 9002902895471056437256) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 81373255860236) (lf 77978150488493595035746308)) (node (lf 253979) (lf 6198808649475800924176) (lf 1153056760107286632) (lf 253979)) (node (lf 101717107974297) (lf 7896125284738862252062) (lf 101717107974297) (lf 101717107974297)) (node (lf 794719) (lf 1062934733606715404) (lf 794719) (lf 794719))) (node (node (lf 40134926016521) (lf 3359103) (lf 14496727060) (lf 40134926016521)) (node (lf 96218610196615) (lf 864770300809052176) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819226783) (lf 98967589650476) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 12349300792) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980775231620) (lf 819744752982736926) (lf 129755526299716) (lf 7527046286980775231620)) (node (lf 130304812884133) (lf 918817892505059352) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906181) (lf 7084369478396991160372) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990771) (lf 891820488761327684) (lf 1990771) (lf 1990771))) (node (node (lf 6641530511650192507012) (lf 900827139937992756) (lf 1108004266729979942) (lf 6641530511650192507012)) (node (lf 101716973740197) (lf 864776895999770652) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038389123694614) (lf 13422461000) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3178761) (lf 9002650693891923230728) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3375445) (lf 9002749775282748817420) (lf 1089541)) (node (lf 1302559) (lf 7526983229984559317008) (lf 1302559) (lf 1302559)) (node (lf 516147) (lf 6715398561528040243240) (lf 516147) (lf 516147)) (node (lf 23623114846) (lf 118757658837006) (lf 23623114846) (lf 23623114846))) (node (node (lf 110511187370117) (lf 864780748316999696) (lf 1098997066267262996) (lf 110511187370117)) (node (lf 2751782921) (lf 6420169582758764707864) (lf 2751782921) (lf 2751782921)) (node (lf 1630403) (lf 109962706092076) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 16375832692) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938927759) (lf 878297596123529256) (lf 134155988795496) (lf 96217938927759)) (node (lf 131403384971431) (lf 7895918118056491204636) (lf 131403384971431) (lf 131403384971431)) (node (lf 59929625468941) (lf 8265060178308352278580) (lf 59929625468941) (lf 59929625468941)) (node (lf 134706416615604) (lf 138003206422598) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 84023517438318590189256710) (lf 12214362166) (lf 1153049060304551992) (lf 84023517438318590189256710)) (node (lf 9002857885867424645268) (lf 963856089681149980) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 123159664394326) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277079) (lf 107761266884616) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 91268994875406) (lf 11074117765)) (node (lf 1351843) (lf 7084324422609508073488) (lf 1351843) (lf 1351843)) (node (lf 1400987) (lf 819747498674798632) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 828747553519894548) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 900827138058944536) (lf 140751985098774) (lf 11476787339)) (node (lf 92919941079177) (lf 756688307798474776) (lf 92919941079177) (lf 92919941079177)) (node (lf 47833655336967) (lf 7896017207143898185774) (lf 47833655336967) (lf 47833655336967)) (node (lf 1049465172316979368) (lf 1071946881670430756) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 79724190736521) (lf 819749701120606252) (lf 8707691955289546227748) (lf 79724190736521)) (node (lf 4362461201) (lf 7084324429206577840156) (lf 4362461201) (lf 4362461201)) (node (lf 1958087) (lf 7896107283534492270646) (lf 1958087) (lf 1958087)) (node (lf 7986913337) (lf 138005085618292) (lf 7986913337) (lf 7986913337))) (node (node (lf 118209782210711) (lf 13422362691) (lf 1153051260133146692) (lf 118209782210711)) (node (lf 135801968418983) (lf 774706002963824670) (lf 135801968418983) (lf 135801968418983)) (node (lf 778323) (lf 1130504670667014152) (lf 778323) (lf 778323)) (node (lf 3227941) (lf 7305658325498614562824) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3244397) (lf 1153022669206519822) (lf 4765048839)) (node (lf 99517413499013) (lf 7084360451406527102992) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 123156577386536) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 1130494776001740822) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479093899) (lf 900827138327379996) (lf 129753513033766) (lf 112710479093899)) (node (lf 3154485291) (lf 8264952076524132401176) (lf 3154485291) (lf 3154485291)) (node (lf 1477237857281687620) (lf 105564793733166) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 130307833233580) (lf 1130538757541249062) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 29139004465171) (lf 878300895061114926) (lf 1153055656032239652) (lf 29139004465171)) (node (lf 3691421747) (lf 7084360458003596869660) (lf 3691421747) (lf 3691421747)) (node (lf 123158994157712) (lf 109964048269376) (lf 123158994157712) (lf 123158994157712)) (node (lf 2105536) (lf 140753461534830) (lf 2105536) (lf 2105536))) (node (node (lf 101715094462613) (lf 15033172035) (lf 1153055658313941062) (lf 101715094462613)) (node (lf 35737953558553) (lf 810734801861902366) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056395) (lf 140754333794312) (lf 2056395) (lf 2056395)) (node (lf 3375413) (lf 1062968268442927112) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 90169349013516) (lf 1335429)) (node (lf 1269907) (lf 7084252365015470014480) (lf 1153056760509939822) (lf 1269907)) (node (lf 106115288703145) (lf 117658348077086) (lf 106115288703145) (lf 106115288703145)) (node (lf 778271) (lf 1107970729880502284) (lf 778271) (lf 778271))) (node (node (lf 79791760605864921497911300) (lf 3506559) (lf 17181081620) (lf 79791760605864921497911300)) (node (lf 127005875364007) (lf 109960827043856) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197728441) (lf 7896026213243641315372) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274535) (lf 16845930564) (lf 7047274535) (lf 7047274535))) (node (node (lf 25840603766799) (lf 89620801552414) (lf 17181474884) (lf 25840603766799)) (node (lf 1062944631225090188) (lf 10201235480) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564270217) (lf 100067638165556) (lf 14564270217) (lf 14564270217)) (node (lf 16443662515) (lf 1044942876092203076) (lf 16443662515) (lf 16443662515))) (node (node (lf 810733704834072708) (lf 107214464221236) (lf 1153051258119880742) (lf 810733704834072708)) (node (lf 103916265447589) (lf 7527172387765978988572) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881991) (lf 13422690376) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326217) (lf 6051198663690790535176) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 972885281047347212) (lf 4630585349)) (node (lf 10551960982613777399822) (lf 6346436645261274316816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564861) (lf 8264925063722461151272) (lf 1564861) (lf 1564861)) (node (lf 15101305049) (lf 1062934733740933134) (lf 15101305049) (lf 15101305049))) (node (node (lf 110512261243017) (lf 89619862257680) (lf 91269531746326) (lf 110512261243017)) (node (lf 57727112241161) (lf 7895909108658213191704) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412161093) (lf 112161729380396) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 2097307) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480971) (lf 864783498371137576) (lf 17181802604) (lf 10671480971)) (node (lf 1071961176664260774) (lf 6420223628153316507676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 13758980293) (lf 12080283700) (lf 13758980293) (lf 13758980293)) (node (lf 974935) (lf 1130533262130511942) (lf 974935) (lf 974935))) (node (node (lf 118207768879251) (lf 105558753960000) (lf 1153056756886061112) (lf 118207768879251)) (node (lf 31339772698647) (lf 6346436652957855711262) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509769) (lf 1130480481410842632) (lf 123709622509769) (lf 123709622509769)) (node (lf 3375389) (lf 129751499767816) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 127552879132686) (lf 13221798021)) (node (lf 1351717) (lf 774698308261478416) (lf 1351717) (lf 1351717)) (node (lf 4362575925) (lf 7896071247040891846696) (lf 4362575925) (lf 4362575925)) (node (lf 1892547) (lf 1130512368053829652) (lf 1892547) (lf 1892547))) (node (node (lf 24740957921293) (lf 10939990040) (lf 107763145932836) (lf 24740957921293)) (node (lf 128104447402121) (lf 7527046284777389129752) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217821732469624815622) (lf 7084369475098456277038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 882796796832153638) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724123619464) (lf 900814494413422636) (lf 8707755005684329529380) (lf 79724123619464)) (node (lf 3020234769) (lf 7895981168451274506268) (lf 3020234769) (lf 3020234769)) (node (lf 16040648847) (lf 918834385179476022) (lf 16040648847) (lf 16040648847)) (node (lf 1693418338862825528) (lf 1071984265065775208) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 7896026202252887867526) (lf 112163272949836) (lf 1044953874094161990) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 6715398556030482104350) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 1130512367248523272) (lf 1827037) (lf 1827037)) (node (lf 3162407) (lf 8707691939896383438856) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3244399) (lf 9076689875064563744782) (lf 13355786375)) (node (lf 8412526040113757855906) (lf 8264952072126085890064) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 532543) (lf 7379481350381815316524) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 891797948437413910) (lf 7852564517) (lf 7852564517))) (node (node (lf 112709673787525) (lf 1008892084880957468) (lf 17181229094) (lf 112709673787525)) (node (lf 15772000427) (lf 7379517368183718068248) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125765) (lf 918829987132964910) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307430383788) (lf 1130511270958104632) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 46732801155093) (lf 900827139535339566) (lf 7305793449980110340134) (lf 46732801155093)) (node (lf 12282388627) (lf 7896017197248293535772) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 963875879145603136) (lf 14430134419) (lf 14430134419)) (node (lf 17248813248) (lf 140754334695542) (lf 17248813248) (lf 17248813248))) (node (node (lf 119309428007063) (lf 1597552) (lf 1108013066178445416) (lf 119309428007063)) (node (lf 35737953542185) (lf 819741999237611550) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321749) (lf 10403020812) (lf 6510321749) (lf 6510321749)) (node (lf 3359031) (lf 8707908112678497615880) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 108861046964236) (lf 1335431)) (node (lf 10478164998020038606868) (lf 702640714223419408) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 864792845495992488) (lf 6641602578033813061672) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827031) (lf 10403037198) (lf 1827031) (lf 1827031))) (node (node (lf 84122371432583) (lf 702640711203520528) (lf 8707691946493453205524) (lf 84122371432583)) (node (lf 8486322021408760414342) (lf 9664364560) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140750441922748) (lf 7527136367765052981292) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986798663) (lf 1769499) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961448981879765196810) (lf 963877533244899358) (lf 17181491270) (lf 9961448981879765196810)) (node (lf 1433647) (lf 123155503644696) (lf 1433647) (lf 1433647)) (node (lf 7181279307) (lf 7896071253637961613364) (lf 7181279307) (lf 7181279307)) (node (lf 9224480056519836713138) (lf 1071964473856475204) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30238247673875) (lf 878307492667850806) (lf 972886383511781432) (lf 30238247673875)) (node (lf 134702591025301) (lf 918820091528314908) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415255) (lf 963882477960216652) (lf 135804250415255) (lf 135804250415255)) (node (lf 3244301) (lf 8707529810309797806088) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 1098997065730392076) (lf 2483200005)) (node (lf 999886538786652302) (lf 7084306408210998558736) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2056381) (lf 810740297540993064) (lf 2056381) (lf 2056381)) (node (lf 843877) (lf 1130538755930636302) (lf 843877) (lf 843877))) (node (node (lf 7379454317793297612932) (lf 13087408144) (lf 127553416003606) (lf 7379454317793297612932)) (node (lf 31338833158153) (lf 6641539518842936737816) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115941660810297348) (lf 11543412780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584161833) (lf 1130504672546062372) (lf 7584161833) (lf 7584161833))) (node (node (lf 11745222791) (lf 11275624488) (lf 17181884534) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 7527028272577902870556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832738445) (lf 12080513076) (lf 14832738445) (lf 14832738445)) (node (lf 135805189939383) (lf 1130537660177088582) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100615582834823) (lf 105560633008192) (lf 1044953873959944260) (lf 100615582834823)) (node (lf 65424633159703) (lf 756691604454309918) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159866687688) (lf 1130484879457419272) (lf 123159866687688) (lf 123159866687688)) (node (lf 3522845) (lf 6125057697579801018376) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543577607) (lf 3342691) (lf 135249460641806) (lf 1543577607)) (node (lf 88255274378863047984037892) (lf 7084333429808762830864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094074909) (lf 8265042157312772997160) (lf 4094074909) (lf 4094074909)) (node (lf 1925283) (lf 1130531059751780372) (lf 1925283) (lf 1925283))) (node (node (lf 42333143932933) (lf 756694358065217564) (lf 129753378816036) (lf 42333143932933)) (node (lf 128105521160329) (lf 7084333434206809341976) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430036103) (lf 819750797209681966) (lf 14430036103) (lf 14430036103)) (node (lf 15906726059) (lf 118758397141030) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 918841537910636588) (lf 1153030367264423972) (lf 10134659219)) (node (lf 7583670289) (lf 6715398554930970476572) (lf 7583670289) (lf 7583670289)) (node (lf 1679505) (lf 12214501430) (lf 1679505) (lf 1679505)) (node (lf 2056435) (lf 1130538761970434152) (lf 2056435) (lf 2056435))) (node (node (lf 13745439023113) (lf 13691805772) (lf 1108004268877463622) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 8264925058224903012382) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 1130531058946473992) (lf 1810587) (lf 1810587)) (node (lf 3309863) (lf 1153029265873731592) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 140751985033230) (lf 11208417415)) (node (lf 1368103) (lf 819734302656217104) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 95669054717996) (lf 4228243487) (lf 4228243487)) (node (lf 15638241477) (lf 1130531059885998102) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049477) (lf 13087506460) (lf 129754720993336) (lf 95118293049477)) (node (lf 3020251149) (lf 7379562404179991855128) (lf 3020251149) (lf 3020251149)) (node (lf 15638012103) (lf 112161863598126) (lf 15638012103) (lf 15638012103)) (node (lf 13503521126143666995246) (lf 1044936279022436408) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 83418980840614172431630340) (lf 95665028186147) (lf 9076680881059448520742) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 7084369465202851627036) (lf 1482805) (lf 1482805)) (node (lf 12544200348022960848916) (lf 117660629778496) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3219847) (lf 5534662808028219293704) (lf 3219847) (lf 3219847))) (node (node (lf 119309428007049) (lf 6641512492847125954576) (lf 1108016364713328750) (lf 119309428007049)) (node (lf 3825639465) (lf 7527136360068471586846) (lf 3825639465) (lf 3825639465)) (node (lf 6241820701) (lf 828747552983023628) (lf 6241820701) (lf 6241820701)) (node (lf 3391803) (lf 1153051256106614792) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 1153055654153191432) (lf 90119)) (node (lf 972878684850667656) (lf 684626315713904656) (lf 1153051262549065832) (lf 972878684850667656)) (node (lf 3825541145) (lf 8265042151815214858270) (lf 3825541145) (lf 3825541145)) (node (lf 123160135041180) (lf 138003205947404) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 13745036271621) (lf 3187075) (lf 91269397528596) (lf 13745036271621)) (node (lf 88859811120682653817520134) (lf 7527136352371890192400) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575583) (lf 7896017206044386557996) (lf 12953575583) (lf 12953575583)) (node (lf 16443547845) (lf 16845668388) (lf 16443547845) (lf 16443547845))) (node (node (lf 7526974222789667537028) (lf 783715955963707422) (lf 108864805060676) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 900803493995544600) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270277) (lf 1008901981559586862) (lf 14564270277) (lf 14564270277)) (node (lf 7584211053) (lf 1130538758749208632) (lf 7584211053) (lf 7584211053))) (node (node (lf 99516339658901) (lf 11677491246) (lf 1153030367398641702) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 8264961085922410414108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 112163608428616) (lf 65426780905495) (lf 65426780905495)) (node (lf 3350935) (lf 972855593964519432) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3391821) (lf 134149814779916) (lf 1335443)) (node (lf 990895282651873428) (lf 6641539514444890226704) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516157) (lf 8264916056523206393896) (lf 516157) (lf 516157)) (node (lf 193520556818524) (lf 882790748645785614) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 84122371432581) (lf 783715955024183312) (lf 9076689878363098628116) (lf 84122371432581)) (node (lf 22542605918217) (lf 9664593936) (lf 22542605918217) (lf 22542605918217)) (node (lf 614467) (lf 7527172396562072010796) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 15838961772) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365063) (lf 774711505823563816) (lf 16510550134) (lf 87420906365063)) (node (lf 7449468943) (lf 6715326497336932417564) (lf 7449468943) (lf 7449468943)) (node (lf 1679437) (lf 900818889037381684) (lf 1679437) (lf 1679437)) (node (lf 134706416615604) (lf 1130538759554515012) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 30238650327059) (lf 963877534855512118) (lf 1108004267937939512) (lf 30238650327059)) (node (lf 9002857885867424759956) (lf 1008892084881096732) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 14362001492) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277077) (lf 90169080578056) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3539291) (lf 7305586271203111387150) (lf 11074084997)) (node (lf 319523) (lf 92368640737296) (lf 319523) (lf 319523)) (node (lf 1466539) (lf 819747496795750440) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 1130493676355878932) (lf 1892581) (lf 1892581))) (node (node (lf 80396297311661228071944203) (lf 783715955561054232) (lf 9076545764274534137878) (lf 80396297311661228071944203)) (node (lf 7046766601) (lf 6420223625954293252120) (lf 7046766601) (lf 7046766601)) (node (lf 1026930679425286276) (lf 11543642156) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474212521) (lf 1044925283906158628) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1140973581) (lf 810742501865848876) (lf 9002758795676143108132) (lf 1140973581)) (node (lf 4362461225) (lf 6420241642551826022428) (lf 4362461225) (lf 4362461225)) (node (lf 1958091) (lf 8265006136212335362102) (lf 1958091) (lf 1958091)) (node (lf 135805122822326) (lf 138004548747372) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 118209782145171) (lf 918844280247222339) (lf 8707908145663846449220) (lf 118209782145171)) (node (lf 101717107859607) (lf 6715389548831227346974) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866572952) (lf 747682759421771784) (lf 123159866572952) (lf 123159866572952)) (node (lf 3522847) (lf 9002749773083725561864) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764852231) (lf 3391851) (lf 7305658328797149446158) (lf 4764852231)) (node (lf 125905692598437) (lf 783705507516235792) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685058221) (lf 8265105207707556298792) (lf 12685058221) (lf 12685058221)) (node (lf 7315726437) (lf 140754333892628) (lf 7315726437) (lf 7315726437))) (node (node (lf 95117487743115) (lf 810737553593761820) (lf 108862791794726) (lf 95117487743115)) (node (lf 1044936279962468488) (lf 6715425574329711493144) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 40136939708425) (lf 7896071250339426730030) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307900154029) (lf 1071947981182058534) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7748434236364146507923) (lf 11543273516) (lf 1153049058962374692) (lf 7748434236364146507923)) (node (lf 11215908652483279650832) (lf 783712104586002460) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 13758963857) (lf 12214730806) (lf 13758963857) (lf 13758963857)) (node (lf 210014103650366) (lf 1130537662727225452) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1261038683667218440) (lf 14362632278) (lf 1153051260267364422) (lf 1261038683667218440)) (node (lf 31339772813337) (lf 810734799982854174) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728715) (lf 1130537656016338952) (lf 1728715) (lf 1728715)) (node (lf 3244337) (lf 9076689871766028861448) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 972858892767887372) (lf 1106053)) (node (lf 221195) (lf 6420169578360718196752) (lf 1153052362329145452) (lf 221195)) (node (lf 106115288719529) (lf 112160789856286) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510338079) (lf 1071941932861472780) (lf 6510338079) (lf 6510338079))) (node (node (lf 40134926082057) (lf 3383707) (lf 127553281785876) (lf 40134926082057)) (node (lf 100616656707719) (lf 105562780467216) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581121) (lf 7084369473998944649260) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 16845832248) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046286980976582788) (lf 878301993499017246) (lf 130855037943876) (lf 7527046286980976582788)) (node (lf 130303739076749) (lf 7896125281440327368728) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502109321) (lf 7379517383576880857140) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986913395) (lf 1130512371275055172) (lf 7986913395) (lf 7986913395))) (node (node (lf 702645114753925252) (lf 918833285130780707) (lf 9003056034351061729318) (lf 702645114753925252)) (node (lf 101716973740181) (lf 7896071240443822080028) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748167) (lf 8265105225299742343240) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211529) (lf 9076437670186895654920) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3391829) (lf 1153011673955860492) (lf 872488965)) (node (lf 10551816850382935736334) (lf 711647911599128592) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516123) (lf 7084333443002902364200) (lf 516123) (lf 516123)) (node (lf 23623114844) (lf 138003205963790) (lf 23623114844) (lf 23623114844))) (node (node (lf 92919001391241) (lf 900809545336029200) (lf 9003056024455457079316) (lf 92919001391241)) (node (lf 7046766631) (lf 6641530511643681980440) (lf 7046766631) (lf 7046766631)) (node (lf 1663171) (lf 918828887621337132) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 16846323828) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671497359) (lf 819747494782369827) (lf 17181769832) (lf 10671497359)) (node (lf 131404458746023) (lf 711654510547943452) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249124504285601153092) (lf 918833287546896436) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16443539636) (lf 1044943975603830854) (lf 16443539636) (lf 16443539636))) (node (node (lf 84023517546404981246148614) (lf 13087719478) (lf 1153051259327840312) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 117658213859356) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 14362214486) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3408153) (lf 108860778528776) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 101164599672846) (lf 13221601413)) (node (lf 1368227) (lf 7379472327789397770256) (lf 1368227) (lf 1368227)) (node (lf 2056363) (lf 100066832859176) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 1130504671472320532) (lf 1876131) (lf 1876131))) (node (node (lf 7453250302387237781643) (lf 83568521404440) (lf 1153052356557783062) (lf 7453250302387237781643)) (node (lf 128104447402149) (lf 92369177608216) (lf 128104447402149) (lf 128104447402149)) (node (lf 12027736550504451858498) (lf 8264952088618760306734) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1049465172316979368) (lf 1130537657895387172) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731956877) (lf 878301994438541356) (lf 1153022670682914852) (lf 9731956877)) (node (lf 7583834159) (lf 7379472334386467536924) (lf 7583834159) (lf 7583834159)) (node (lf 1630351) (lf 8265042165009354391606) (lf 1630351) (lf 1630351)) (node (lf 7986815033) (lf 138005219836022) (lf 7986815033) (lf 7986815033))) (node (node (lf 6715326495144419672198) (lf 13423370312) (lf 1153052359644790852) (lf 6715326495144419672198)) (node (lf 135801968418967) (lf 8264916051025648255006) (lf 135801968418967) (lf 135801968418967)) (node (lf 778267) (lf 882790748243132424) (lf 778267) (lf 778267)) (node (lf 3260709) (lf 972868788104249352) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3309933) (lf 1153029266276384782) (lf 9597689991)) (node (lf 125906229502117) (lf 7379508356586416799760) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 11275206696) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 1130504671606538262) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552835723) (lf 918820090991370268) (lf 130853024677926) (lf 112711552835723)) (node (lf 90068884478223274941366282) (lf 810731503327019032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1477220814650114056) (lf 8265042160611307880494) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1067481769849749676) (lf 140748629696550) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46731190509587) (lf 819750800632234030) (lf 972878685722312742) (lf 46731190509587)) (node (lf 92487031301390908245950482) (lf 7379508363183486566428) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 7896125303430559924288) (lf 1728595) (lf 1728595)) (node (lf 17248813248) (lf 140754334629998) (lf 17248813248) (lf 17248813248))) (node (node (lf 119307280507029) (lf 15033983072) (lf 1153056757825585222) (lf 119307280507029)) (node (lf 4362543159) (lf 98966650126366) (lf 4362543159) (lf 4362543159)) (node (lf 1663131) (lf 698136016963354636) (lf 1663131) (lf 1663131)) (node (lf 3391797) (lf 1071975467697684488) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 91268860657676) (lf 1597573)) (node (lf 1269899) (lf 7379400270195359711248) (lf 1153056760912593012) (lf 1269899)) (node (lf 106115288703129) (lf 123155906297886) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101321431) (lf 698139315632504846) (lf 15101321431) (lf 15101321431))) (node (node (lf 79791760605869319544422404) (lf 3539327) (lf 972867689397911572) (lf 79791760605869319544422404)) (node (lf 6715398561535624495238) (lf 112159850332176) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115624304824) (lf 8264961094718503436332) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986864231) (lf 13288128539) (lf 7986864231) (lf 7986864231))) (node (node (lf 25840603750407) (lf 86867056287774) (lf 14497136710) (lf 25840603750407)) (node (lf 1062952877763674252) (lf 963853890657894424) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15638012041) (lf 7379562419573154644020) (lf 15638012041) (lf 15638012041)) (node (lf 16577880275) (lf 1130531062973005892) (lf 16577880275) (lf 16577880275))) (node (node (lf 810733705035423876) (lf 12080930868) (lf 1153052357631524902) (lf 810733705035423876)) (node (lf 103916265447573) (lf 900805693018800156) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881943) (lf 1008918473160163404) (lf 122610110881943) (lf 122610110881943)) (node (lf 3490059) (lf 6124985639985762959368) (lf 3490059) (lf 3490059)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 972886380558991372) (lf 1409392645)) (node (lf 86441664369572064459407374) (lf 6420223621556246741008) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548467) (lf 783718701655769128) (lf 1548467) (lf 1548467)) (node (lf 17248821469) (lf 1071941932995690510) (lf 17248821469) (lf 17248821469))) (node (node (lf 6198790635083801870468) (lf 107212048302096) (lf 107762206408726) (lf 6198790635083801870468)) (node (lf 3825541157) (lf 8264843990133075312664) (lf 3825541157) (lf 3825541157)) (node (lf 42336097181701) (lf 963864884029325356) (lf 42336097181701) (lf 42336097181701)) (node (lf 9076870068535266164902) (lf 2097403) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745222795) (lf 900827139132686376) (lf 135255903092846) (lf 11745222795)) (node (lf 1071952929991475342) (lf 6641584557038233780252) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15906480325) (lf 963869283820683316) (lf 15906480325) (lf 15906480325)) (node (lf 974903) (lf 1071965573368102982) (lf 974903) (lf 974903))) (node (node (lf 87421443301511) (lf 107215269298240) (lf 972886384317087812) (lf 87421443301511)) (node (lf 65424767508519) (lf 6420223629252828135454) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622509721) (lf 698136016694919176) (lf 123709622509721) (lf 123709622509721)) (node (lf 3391773) (lf 130851011411976) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7231862348606289805445) (lf 3539297) (lf 129751902421006) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 94567664025616) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575917) (lf 8265006128515753967656) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 118757658886164) (lf 1892515) (lf 1892515))) (node (node (lf 42333143965709) (lf 10201096216) (lf 108862657576996) (lf 42333143965709)) (node (lf 101716168319113) (lf 774702704428941336) (lf 101716168319113) (lf 101716168319113)) (node (lf 12027736550504384708614) (lf 819750795330633774) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449960491) (lf 1130511269750145062) (lf 7449960491) (lf 7449960491))) (node (node (lf 1204243) (lf 900827139401121836) (lf 8781541981979301953572) (lf 1204243)) (node (lf 7583670313) (lf 774704905331245084) (lf 7583670313) (lf 7583670313)) (node (lf 1071978770662473870) (lf 7896125297933001785398) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 206716105818168) (lf 1130534363923857512) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 7896026205551489900678) (lf 112157702848579) (lf 1062968272603676742) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 7084333437505344225310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 118757658787848) (lf 1810643) (lf 1810643)) (node (lf 3211559) (lf 1153022668803866632) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3285391) (lf 1153030365788028942) (lf 10134610055)) (node (lf 8412490009117514285188) (lf 98965710602256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228309039) (lf 7527055302971760164908) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 1130512368188047382) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293082253) (lf 107212853608476) (lf 108863999754296) (lf 95118293082253)) (node (lf 11745452171) (lf 7896026202248525037592) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 7896125293534955274286) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 891813891691561016) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465157) (lf 918841538044854318) (lf 972885282792177702) (lf 29139004465157)) (node (lf 16308953267) (lf 8264952078723155656732) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 105560633147456) (lf 16309182611) (lf 16309182611)) (node (lf 3162371) (lf 76974940848136) (lf 3162371) (lf 3162371))) (node (node (lf 101715094446217) (lf 5756068777307456864272) (lf 140753059381352) (lf 101715094446217)) (node (lf 35737953542169) (lf 7896026205547059920926) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321741) (lf 738675560435449868) (lf 6510321741) (lf 6510321741)) (node (lf 3424567) (lf 9003056017858387312648) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 14496661516) (lf 1597575)) (node (lf 10478164998020038606860) (lf 85771570872336) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 864792845495992472) (lf 6715389554328785485864) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14967038111) (lf 738675560569667598) (lf 14967038111) (lf 14967038111))) (node (node (lf 92918464454791) (lf 711647910458277904) (lf 9002839851673342902292) (lf 92918464454791)) (node (lf 8486322024707295297670) (lf 8265105194513416765456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140750441922744) (lf 864785692092792876) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986798631) (lf 1769627) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961448981879765196806) (lf 107212987826206) (lf 15571026024) (lf 9961448981879765196806)) (node (lf 3154468903) (lf 10201464856) (lf 3154468903) (lf 3154468903)) (node (lf 5167996939) (lf 8265006135112823734324) (lf 5167996939) (lf 5167996939)) (node (lf 2007157) (lf 1130534361507938372) (lf 2007157) (lf 2007157))) (node (node (lf 17044108140551) (lf 900827140072210486) (lf 1153030368606601272) (lf 17044108140551)) (node (lf 134702859460757) (lf 7896125283639350624284) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116164807) (lf 117661435084876) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162383) (lf 8781316786604770230280) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 1153052355886694412) (lf 4630683653)) (node (lf 999903581552459926) (lf 7379454313390888255504) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564851) (lf 8264952085320225423400) (lf 1564851) (lf 1564851)) (node (lf 876645) (lf 698140415546802196) (lf 876645) (lf 876645))) (node (node (lf 7379454317793767399558) (lf 702645109250031640) (lf 129752439291926) (lf 7379454317793767399558)) (node (lf 57728185999397) (lf 7084261376612771282968) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115943859833552900) (lf 963864885774172204) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129453998121) (lf 882795697320525860) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11745353871) (lf 13087604776) (lf 6789149506826970382372) (lf 11745353871)) (node (lf 3154485289) (lf 756690504942682140) (lf 3154485289) (lf 3154485289)) (node (lf 15906480269) (lf 7379562420672666271798) (lf 15906480269) (lf 15906480269)) (node (lf 135805928259798) (lf 1130538759688732742) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118207768879239) (lf 12885426211) (lf 1062968272469459012) (lf 118207768879239)) (node (lf 93696104730989123407855654) (lf 8264898036627138740254) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008925627905540248) (lf 1130485978969063432) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3359007) (lf 7305649318299359805448) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 17181032462) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 7379481334988652527632) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094009373) (lf 900812291967615016) (lf 4094009373) (lf 4094009373)) (node (lf 1990851) (lf 1062934734143586324) (lf 1990851) (lf 1990851))) (node (node (lf 42334217805837) (lf 774708756574732316) (lf 134151425392676) (lf 42334217805837)) (node (lf 828755251310133384) (lf 783709903683698712) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15503777927) (lf 100067235512366) (lf 15503777927) (lf 15503777927)) (node (lf 9224444023324234301610) (lf 138003206160422) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 963864889196724268) (lf 1062968270321975332) (lf 12013707411)) (node (lf 4362412049) (lf 7084333436405832597532) (lf 4362412049) (lf 4362412049)) (node (lf 1843401) (lf 8265105215404137693238) (lf 1843401) (lf 1843401)) (node (lf 2056427) (lf 140754334580840) (lf 2056427) (lf 2056427))) (node (node (lf 31337759301653) (lf 117653516222531) (lf 140751985492038) (lf 31337759301653)) (node (lf 9076653868811560468630) (lf 95668115193886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 1062934733338279944) (lf 1827027) (lf 1827027)) (node (lf 3326247) (lf 972886380290555912) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 1153051256509267982) (lf 13355901063)) (node (lf 30239724216359) (lf 8264961079325340647440) (lf 30239724216359) (lf 30239724216359)) (node (lf 516143) (lf 7084360466799689891884) (lf 516143) (lf 516143)) (node (lf 15638241445) (lf 1071941933532561430) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479093893) (lf 756694358199435294) (lf 130854232637496) (lf 112710479093893)) (node (lf 3020201997) (lf 7527136356769936703512) (lf 3020201997) (lf 3020201997)) (node (lf 13490512009) (lf 963865983540953134) (lf 13490512009) (lf 13490512009)) (node (lf 16040943791) (lf 1130531062167699512) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321931657363) (lf 95668451278894) (lf 1153029267886997542) (lf 86321931657363)) (node (lf 31339638464533) (lf 7379517370382741323804) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509879316) (lf 1008911877164236864) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3227907) (lf 78074452492296) (lf 3227907) (lf 3227907))) (node (node (lf 828746454143238280) (lf 6715299469142098378768) (lf 140753462034542) (lf 828746454143238280)) (node (lf 3825639449) (lf 864777995511398430) (lf 3825639449) (lf 3825639449)) (node (lf 6241755165) (lf 882790748511567884) (lf 6241755165) (lf 6241755165)) (node (lf 3522875) (lf 9003083039456151584776) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p33238 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2064985409b8d3e4c4204cc6db0ddd000604c8001013513de27b86c8a7170f2414e5389894600d425e538389564e0a9b6d36d0dd54bce979880ea70f091c34f83bd050d4e0e0299382a70b091c3508286a5871aa496153838a1a131a97ec24703c20ed497e8098a7030c84142537f875e16143a2537d9002207c985537b8096043a9bcd28b103116c62d887dea6ef21243ee53758d5649ac9b9c6590e05165e2cb85938b2617c29b8d2df10bd4dbe1918284a6db196439245b19002207c26945af8b5e177c2d8536b8e221a1c33153698b8e13642e053678d0e4baa91ec4ab24794d961de8876a6c71a742c384d48f2721243c9536183e601c405e43dd8d6201d427043db87b610fc1ee535f80860534996535d8cf61b3a96ac24525a921de1238876a6b707540e98013025e02e29acc7d90f4721fc3d153578cbe194c9aac59b09c14d4e009800f039d4d4600781d090ef1a5403482868fb706bc3ed87ad90ee1eb21d6c2dd0a3202fa1d4c3ad086e0ea29a7c61d09b216a2944c08125114d36284867d0d914d2e22a84571919075e87c81e32119074e0eb801b03a54d2689d90e1070a42529a3c24d009a09ca397c40708062ba2394c72f0c961ca237ac02101da4912378c6f50c921bc29a2c5150c754d0e3918d78a6831a2c13d533f8db61c0a99ec0c90209090621d84350c36090299dc13500550a7e245848d053d4ce624483d4a66719840155033a66640ca99bc647266b1924381486590022192999d03d0ea240e23bcc77910bd09761228039060a0972998c15d03254cbe0648140a65b032408447478e221caa3a1c7430ca61d1a928c21324a217c2995c24f26531acc14f5327890a4a5a992c439088212723ffc8970866202c3ff532387824c8644987f791061fda98fc31306360bcc0835295891a4a5298ec7410e7e0f4c2d5531b879616aa114c21104514c660648106a62f085c1088106a62b0944179802aa5df01849775313a44a106c0c65311876e0a1a987c485092d205e3c687798ef2205c269530d803a198a985c6a109a7129426944c1895613028d3d2010ea2469a984c4a500da1352983c05f00da3f92982c37108a546863a691a0a60710ec2268310a603014c0c752ff849e1abc33152fd850e4bee91c878ca5f305942c98578a5ef29dc3918a9ca5eb02543e5c7cb25e722243c747e790fe1f9a978c6c3050a48e442f47e3910e1f8a977c4a509a6025440b88870f192236446888f10594bb617883329cc73c141bf8e629063220c41852eb8956143c02484c6a5d3198c3ae87170be14b9e28686c8a5cb1a8c36552e3880a0fcc6a4488187e6101469f47898f12220225dc4a30975133e25284cea5c31f2496fc887102d4b7696e90eb0546436a96ec2bb055e434296dc24504b94b6603880b8a5af1a8c36452d586fe19b401e825e821f05740c7410b82160044087523f891648fa969c20d08f2068411952d18e6a1d82250c85310aa201a11fc213047d127e2fa8624832f162c94287c28323064400981968183128421a849e817f030400780bea59f014c261477d8aea153c2d5477b801a1df43bd52cd8c561d9c965d22b10954b2642787b191061ec2963c67d09814b1633f82cf0d994b0e12783c705a60a72960c66d04b94aa625692a8a57f153482c52bd8b32138295dc37708a54ae63a7918ca56f0dc41eb52b389564aca95ac4ab049a015401552b38992156426347a591121e92439c88710e5152e2a2854b0b4217c2958ce391c6e17c2957d2ab10c14ab634580550989204e4248812a55722243e552a98b3613ec27052a782be114a3e9c5990e891e1e3c387d2819f085c06752a581ae03645ab52998a9e153419c478b8f8e18ac3c588568f7f4a643df52a38dee0ce2950c84b0c554a7e359829ca53b093c14f529b82ba073a90ec60324394a66447884aa52f0bc419c52958c42084c09f8240a50708449415293849e1ad414f529188ca1272947c8110f3b21fc3ce528184224a023d3c8770f4d21b643f886ca51b1c4439247f38f161fca945c889101d4a2635a829c906f223c41b52878f6e213241dc85510754a163c48838a5071814940c465045149fe40988490fa149f6231925c82071814081527b8fe2220c3dc527985e2494a93bc80f1112218293ac365069e297a939c6db0dd949c61788334a4df1a94364526d8c8e1d02369d11f0ea243e2368c6d10c8e1b4a935c6ab0e8149a62318496a4cf106c24b5265882e488a1efc3df24c7111c19e526181fe08a292fc25104a6114a92ec2f1062d496e3a690f8a4b31d2c88f525784020e3c1035255900a1ede44587b6a4a7098c2338310a4a3059411f47ef91161fba458c4af096217c2457c8b1115e00aa927c5710b154936080826d0631492e1b8924985e2119c229524788d2061c1135245845208942348192a4870db41e052418826081a91fc213037208fa91ec687098d48ee3e49239910e1f52404c78b101121663bc88590c8948de0de8206a46b0574015523384260902172c26905c948c6401922f911e1efa916c8950f8b21543e2522b911e2232914c497244f10dc1eb5225882a488e2308496a443119c189521f911a223c40141038422040c90ec46b0451089e1088226a437082c2fc845904394866106860f08e608ca317c0b5041118b631785c90c591b7e36f844d0be1) (ReplayFast.packedGroup 6 0x2184361542980da1a849b754278d1609e2a12c463092e508e2208316a8431a2c13b541f8092130aa0ec07103e202daa0dc04704e51f3e310823e8f4f1e9c3e75419830e11a4a0bc605044d505629c84c2a8271a5415a8284a823188c3b9540f8d4201b419192c0a81b0cc4357929ca5730cc495c540b8822125aa04c4830931501e314878110994e86033938f064e4e82196c3710745047e1968452823b047c003811ca80b194437554038556211aa00c48709394a3e33780c500760c0c071928f097549862439260a7ff1a8c9fec6790d954fee3db921aa7f31a0c26453f7890a126a9fad2df2615215636d8854a7e719cc25e5245850e4ddc26a463f91061f6431f9244a7e319ac44153ef86420a129f6c2d501794efe9df811aa7d7012433e84c4a5a30c8496853e98d4a1b3a9f3c465044d4f96243823aa78f122c11d514b86e6059a8a2c2d500e602ea89fd14522960abc89f53bf8f461dfa9bcd37909a94eb630d823c911f01d4447539b8cfa4e8a291c523019d3b0e7608ec30be10f7e24483dea72f188411e47838f061f729c0d3630cd600fc430928b09794dae03283210d2a0a129b1c66b0d854d6e9bb9384a6b3019c97e52c1a5824c2a98ec0e500554bf698586a106424b02978c61b24654b9e3018224a5a3046c9ac8284a583207c3ef8284a28b0b141559144a5731abc14d52618c4248ca922c8750df9468635a84e0911f1a9c270488b8d664c72444c07726b50ac615892fc910f084492248838d2a4bc243fc667277d21f695c916e8dbf1d7c36f46d38da64492433c05b278d2176383939a90b7017c9c0485589564daa429c06d272d21262529362908f01b49d648458e964682421c2452581210630892d0907f19f4973421d84160872117c20d045d08d6106823490171814930425b848a096a130c24504c10966122825884bf091412f421f8416087a10dc20b043512fe25184be846f083411b4233841a08ca118c20d04610a2612382888503091c14044d5894a1352142c24705090a0e123828289af129426b47f990161fe23e3c80b0f8d1ef640587bc8f2f21543cb40c790aa031a400c85510a51ece42a87b28f0b20043c2479590021e523c1c8490f052076424881c905721f4415482390fa208a3f8c8830fe11b6644586d88f03222c3c04433911610ca413c88b104d1f8644787e08feb223c3fa42ef90fe0bba1b7c88906dd1e6e444879a8eef221c3bb46d990ce1b62322c85d0c8920f642d86448ba7211c2e947fd9082174a3f5c8430ba51f8641e85d28f2f21142e94781907e174a219c7fd08650dbe3f5836e85df1f8417740c78f2e031a006c78100191dfe3bf800c8eef1ddc00647838f0600323c2c78500194e3e033938ea6af01fc9ab43ad83fa0eb29c2c06d27090f7625683dc853f093c14f5341849a4d0212ec67104b94be625892f8a61701b498552d5857e4b52967c4ab259d4f8e2429268a58f12ac96352a980fe4aa2962c6a925894876108921c82cf08540b3471d8eba1c7217cc25105f10a6e127829a8533093c14c42238422088a112c211044908ae108822a84f7093413d4279849a09e213ac24d04e909de1268276852f093c14b44c38956130a264c4ab0991138625684e086f7094c1bd4579896215e2139c24d04e508f6109823c8487084c121423b842608ea262c4ab09890f4e03e83d2a77b1ac49de52c380fa4b0a949c08125254ab625592aca7c3111c22083d6a7bf00ac32a829a863706c40154315862a10e418d53dd818a046a978c2af25e14f6e28184ad0b320f721cbc683072d492e244924a8fbf20043ef53bf858a4efa9ecc5d70b510f0e1e18452a5e3091c191870925e116c634985b0a59b1a4c3bc529f8c1a4b321e9c24f07a64a7a9b8d3710d854f5e2f385b2a7ab093c1e486b305311bd630286f4a717093c9c553d3909a20be445882ea7a3091c1958284897b128c25e4287848e0a1a9e7c14501294ca603e824f07a64ca29e6c69309a54f2e09b802aa6df091c9b753c98b1220e62e98839110621029e3c69527014f16335868f0e121b0a9e1c14b01290e76388868707394e2e359938a90cb1e5443286c2a78321943ca53bf8e161b0a9dbc1f7276d4e4e97d80908b4b16949c9450180fe14029dec4ad00fe169c270486b911221aa3ccc79902361e7e443879e90eb21fc43a539b860619bc295939a8fb701840ee81590fb54eee3ea83688fb70ef42c387db27094ee60fc93b7808a02f29dac6fd10f71f7c400887aa70719f49c144c78956013c26347fb911e1fec21944f78d4e13da9d9c46707554e0612382ad27014ec6388873ea75f19e404c44d1894a13429d6c3b527094eae0fc93a9808a02e29bec06d26fa4e12944c24f25114e9e036809b26fb4df43ef53a58cf64b929d1c4ab098d4e8608d87a310354c4635286ca901f203c444806d26211f8e30e81610b551f563f187d4a73f10e4199539d89060f5421b84968f53221c3d453958bce16a21cbc4ab009e4e521c7c397071e114a04dc24701354e6e36a86e4a6ab05640d745018d4e12b42809354a733195432b802aa72f12941de9363270a4dde9bb881ca72b150426244f78cfa13da9c9c59f0be14af625686a50a024af29c8c6990df94e3e34c84d2a71b070410343d180c2134a1e6c3cd07a2114a14ec24f05390e761ce872aa623)) (q (ReplayFast.packedGroup 6 0x56ac765827705420b341678ddf1ea2052c27595b18d264bbaad5c4ab1e3200ec32686af04220bfc4ae88e101ae56bc7a8892905420ae436685171bbd24a62558f190cee0bfc01d84ad1e6624a416a8ddf09ce56aaad7c8a5095a3ccc2558f1909ca0aec421895712521f4405987931bbe018404a55ad8bba17bc25585432b5a56a2a15d42b108556b61808968ab570184a4d55a98c9a12b425595a9060625742958ebf04ee0b3c78a870b12c556a610a82111bfe38046fb866f04ee0a8416582cd059e37f46d98e09006a13ac030870b0d261b0c4318793012e076c0f1818f1be1250e10a82171286250401555a7860237daad2c24f042a085cad282a1058e36cc023802b0c9a09daad2c217042a4ad46ff868f049e568c01584ad0c9a380413b84e5059a0f446d955a3842e085495a8dff005a011c0288db31be213ac9c086c30af6218c70987930d1256840f18dfd0596566aad0c097294601846f7959f8a9e3802acec1a30461566e1cd8274ab33037c10f55978516104c173559584a2093c19955938bf2534aac8c1c5039600aaac7c60d041617e43c0558d85ee0ce2ac5c60d2a3e56269658628ab0f122c30f81cd047d561624581b90475560e30f81bb0479560630f81bb047d072624581c9047555fe2fc9574aafb17e4aba957ba50e18aa3dfc7bf0c5955e63c58234aaef48ac91784812a9e08d437b81110aad4f5e30e93d70aad55d622f80d5043d55ce2b8857eaae30a3416f428f88260a3c16f433b8c3a13742ab43378676110419b554788d2551aab7c0af05d1546e30984810ae217ec391951aaadb0a2c1ed4d0f87f20fbc68754eb85164f869f08334a9971d94a6583f929d555ae39a924eaad3180c92355678e6e34faab2c0f9044954161b69504aac7121419a55618d660a62aafc57502cd55762429266aab7011405d55598d7a3182aabc461082e126aaaac079052d554e9de91a107ad554637c954f890218543b3554d8fe61d6aaa5c45b04ae0ff41c555498a4a033aaa3c187044555163428276aa87121493253738ca64dcaaa0c73706da1ffc3b2553f851a0a4c21047178e2e15e2a4cc719293154f63ab94cb0ec908de3b4922d046d4a8e08892a2aa771be43b1553985160cd2a9bc0f9250554d60cc924e8fe71fcc44255338332162a092c525024954c61499338aa5f11d4a7ec61129f954b639a952b88ea1d92a05c483281554a6178952782620ccaa92c83b0b15548e2078496aa4348aca8fc60d298553e623580f7044605fc0c2809d015e4c54a7c551d8ae2546e39a857f111a1d92a89c0f32a25546613183a2aa2f1aa436455158df21d9aa89c0e70055049609280ceaa230dc41d3550f8d064e8aa86c73103320f6aa85c61529855426301921d044e012c075817f0055541e13e83beaa0b11e430981ab0e7208dc1e087f70f85540e3578298aa03180c11354ff80f20ce23aac7370eca532c3aa54fb88d653ea41ac29302520cca3dec7bd106953f639a8764a9f7180ca5d54f981ee088c18b8311030a53d2a7bc31129eb1a1413c54f38836028c10354f1830e0e9aa77c263074953b623194c8a9d71c8c3ab54e986da1cdc13f83bf0fee224ca6154e78e6e3532a72c6170b6e18eaa71c7231b1953862db94df89ba06fc2d754dd8c3218eaa6dc131264d536630d923ea9831234a6054d789021d949168234a9ab48ac3b254d382e20872a68c4470625533e24b8441062553363ab94cb8f12224aa64c4850939531e30193e6a98b1cec3b254c388f61cdc3b254bda97a14c2a60c12d25e152fe20d80c0a97b20ac3dd483b90762252a5dc0f7045152e63db87aea96f1a0c18894b585ea1baa911c4830812488aa59c05104e552c60cc873107b152be1458332a95b180c94054ab8c0608a2862c4830822126a7d1d0c51f4601b40358fa09f4743147e680691f45431602e805f00c24312a54c6772881529e33f94a5808e09da447c505111d528e02d8149012152860f1943f0f960002a4fc04b032548d603b9234a93b1a84142549ba882052c97a549982be0deaa4bc07928195256019814b25ea51faa49c61f047d52460a58000a7e715ec9f952458b0a0ebc922548f8d16141c26352b980f24ae2a46c78d2472219aa45c04d04ed51660289458a913187c919548789c61b22a42c71506f5520e03e83c70539520602784c2865f0524977411f865e047aa3fc66d288151f63458055099151ee2419264a8f3201424854778d2613a401994758cda51a2a39c02f25dd51c601a8096a8df19b43478709285651029e7c02f00b64f3aa36c507274551ae2cd84f5234151a64328094a8cf1a2c02a93a2a8cb15142cac5950b1e17c2a0ac04f282905f60be825ea8c713cc26354618cfa1424263545f80a648f2a2ec03525dd1fae41587eaa8b7149c963536f8d364dbaa2cc2d90cfe515e1cc8278a8ab1a6c42d545187025142a29c67b0d91514633a825e8f4f0dc41ec417d8f4e05f2a27d2fb05091b3e354867f0d9d513628986d0a8971aa436754498d6a0a6aa23c073017951160f992d8a6e34dc4269544380ca4b42a20c03905fe4b6aa1fc03f06fe097aa1ec58509ad50ee03483b5050d4b46062814725a11ff641887fca8731a2413c543786e212241ec54358baa16b2a19c1b502cd50c61578321186150be33f8276a85b1214912542ba556) (q (ReplayFast.packedGroup 6 0x1e4c42e8ebf00a6391405986fb012102ce10a821303b6078c0ee8ebb1cd60f1c0e740a9816602a47424501829600b42f785e50bba17ac4bb809500c201747618e6b0a023b124bbc14b005a17bc2f285dd0bd614b4a5180911c3e1bee030854f1d8514b60f181e11c8a3b1473580530a023afc2738ec0815302a4059852d054256b415c82bb05361aa46ed452d8152370437d80b31d521b54a1787070ce209743e6886d0dca14b43f3896302960da4192814b285e10ec226831714aa084c5e885631986252630795788df702a421d844d062e00e40598ea90e0e50bc2ee85e50bde17ac36f802d1bee36cc33882b925b61f2491c89770df637e402f936e8df71b543838df70ce200b415c92db255621843e487a9048a005400b843b089236ec70486a905a637f437d8dff0946252442c870d0cc619ec70983a50702322a4a4c6970d32385470092bd1c091bee6fe8df7048a005400b843b0892014c33e8df10746198c1bf870d129231c437d88589b771a3c36184e309d613a46ff8e011c0a014ca3591a1252637c46f98585075e01740ee935492ef10ec2268317185102a60548df492b7085c1098f64815317742f780390092150c21d844d062e02cc7548707285e085c109895b015209743e6886d0fce21744b18f651c4d258e193814706d102a6024821704263afc2958c77184a0c9c05481411c3d256e024870712b6250c75f495b8542012415d82a312b614ac78a88a51da9256e3838cb291c302ac730817315a902ce0598ea8914b1aa414d40b38bba17bc10b8215256a150c01c80470876113418b86d50e0e22944708dff1b6619bc0598df905361a343548e09058e568a059c2ad01652386383830311c2250e2958cb291c30c0c3838dcf11c23b5414d86a91e2a0b1c61448e186460ab460d48a58e0e01440238217042a4ad401682a104d2229418188e11b9e39440a589431daa0c8c34d805f06d21f5414249438542085c10a92b505960b3c7798f1503c61a3c4a1887f278252424a1c4430892138c2748f0d1e224a4c8d086b5255216641ec48e186060844295866f10ba31dc5a88c8310de0c8c40984bb097e05e47248dbb059e13ac72d48a585421c1c36a8047042e085495a8dff1b6619bc0598df9059e382434795a281670c8c34d805f276a0a1201cc43b089a0c5c2f782150886177410b80b30072093412a92b52b6600ac2a188a511c20c0cad48e0f1bf20cd438383231305238625685dd0bde150c2268211088638347b08f191e66238419a8ee5064625dc06f88e491c31a6401d82a1059a0b3c6ef8f510296139c03080950e124f049b148a59d4e10ec22683170bba17bc10b821500724ad42a1824d0056095405984432b520cd4adb95a6807302cc21d844d062e085422182172b5650bc4ad803906720cd4127802b114a238470789298e0e258a470c4ab0a563a4a452d42f042223847068ecb01ae037445295af1ea2054449482b91bbd00e6a178215042e084c4a195a72b6e3d847658323064e00e47728e35049e050401581430caa56bc14d8f51054224a2adbc94312b614acadb85ef042a179410b92fd049e00ac2568556ab6f085410b821302821584add802b0c9e258426295b6ab7712ac4b195b78e0e3c72ad3c943042a085c7068e0f0e0e0c8c6fc824f12c600aaa17d42f2b4e3832ad5c0b30876113418b85ef042a110c2ee82170a8612ac015824f066a237c97e8943285e56dc706542f85fe0c0c76552fda5fa0c9c1908ee6a5fb17bc2f285dd0bd6388419192b091bf085c109855d028102ce21d844d062e17bc10a84430bba085cad580b30aa60ccca1788df049a4ad4ad9802b0a8612b4add8df91bde37fc700806525fa13942738e0905b636caaddc3032b76250a46fc4430876113418b95ab0aa60ccc05985ef042a177410b95b70606237c4a1802b0956150caddc95b0a563b541908e26ab6f37e46f78df706420c044a148df888610ec22683172b56154c19980b30606250cadb88df0aba228cadcc35112c1237e108830311be193c4ad852b01ae228c2b084c512c21c2c78a55b78606250c32b864f12c20d4445195b58ac21b22a17d5ab042a085ca17830312860d2c4b18961005556ce10a82172b6550be1508df905460abc6fb942f1c1156ce13b824d0c9a00aa4aec4730921256e10a821712b6257401555adab5a0a8c15c8dc6ab5b3ae41568dc49cbf397c15d82af1d71397e76382a31dc102ce21d844d062e56ac10a82171dca397c015824d1d960a8cad68f190a9a3ccc3508e0d049a3b2c17f89270422237c01c864f2b66256c26280d709c6228c97780b31bbd56ce706824d1d960bfc2ae85531146051c71a55ad9dca093476582a31c1a52a43e492392b5a153479955ad8d4201b4ad64e5f8876113418b95ab1dca383425584ad1e323ccc01d86a100da397c76582ff0cee0a8c96d87c9247256b69f785531c69397e77284ad1e661a842558f190076193413b827b0542397c7a882db1bbe052c27392ee9cbf0a8477284ad1e6601b435084ab1e32139472f95ad103a134aad6c06d0d42085c10987dd26d60a1471a831d1ecb05440a04e5f89563c642568f3309ca1ae41508ee500da00ec6ef82e702960e641cd80951cbe3d943c7928b27e556ae2f782150bba085c127802b095612b432685432b5a383478c8f330076) (ReplayFast.packedGroup 6 0x19be16e944c875b14542a68ca7075a140674c84e51d450eb602380450a021a8c1d6935c8a0308445a8843b08920eac3868c82875b08445a88045008e10ec22480ab05ba2b541d1817119050da60168db30092011c0228dff285e37dc1b48e09075a1a8c28b9452875b37c46fb8dff0876112443643698cde1c2c15d8843255621842a68e0109ca1a4c361416b9bea02a401c802d0876113418b814b075a0da40b585010aa638c2280c0610e16199c16384e90d2651a20b5c061094a052c181802d018a140436f8f1500aa014c7638e5b048a0ae412e87c90f9a1f443bb879d0f2603840b580908dbf052c27386de8a031c2c33382c709d21a4c43293ce86d300b42a6814b06063cbc38582c70a021e3c3eb87e506d20c7437d80531ca6154c714936b29463b640ee81e30d5e4a7473a8747878e3bda37dc5ef0bba150c4a18f0c8a03199c2f782150bca17742f5821725164aac12e8ec3256a3c3429584eb09750eb61d682b90ce251043e88793015200e4016854d0a02526c9e780610aa638a2280c43b0a020ae433894410f9248e43518303089a0c5c37d84e70e8e4d3478847478d461d1c41f8f208e8f018415c86a30e8e5134169883f1daa1a849f785531c4d1d1e21d825508920e943a3838119191d1e41f8ef28df710ec181844d062e3cac2f785dd107e150c786852b1969140615c867128821f343ce86a302960c0c016867b0a02038c00394872935140601685010a12516a296c6a326991406295867b0ce21a8c36482b909c613f4a4d80611e190eb6054814b060600e4016843b089a0c5c2f782150bba085c1d68501054214b495a80510cfe09a416c85430dca1bec2958ef31daa39440f1805f01221e3491c809b0e8e3c9237dc21116a2320c37d870d82f232ba37dcc8308861124726872707d21c441eb8c908dcb17742f78543196a14ac7798f211ca20e0c646452d860610ec22683170a5a1a8c2f785dd196a4d342a1452d8d461b92280c3ad0606021421d844d062e1404ad68c2a8a031bec05443ad815200e421d844d062e0eb429685010df719fc97245018d460a6c18e82c307c2052c181843b089214043c893a50fce0e941b383f9183914b61d680a90d46052c1818039005a0b3c2a98e1f018a14b43c7879b01c61b96295934d1d7d14b602d82c3005a025429694a2875b0eb416782d31d750eb605486a3075a19fc36546df8a564a3a1d6d44d1d8902a601c8015002e10ec22683170bde179422185dd089217ac36f80a9066a1bec15083ad05720b1c16188130dca3b347aa870d1e01204e22485eb1bee38246fe870d8cfe1aa49c588708dcb17742f780390bca17ac36f844d088602a419a86fb05420eb415c82c705861b942a18339005a005400b843b062e052c38688130a5625da409c30302622942386c70d1e2a19bc42e852b09ce1fa6437881309751c3634c84a506061b5435487e91d763bcc33f866f10ba14ac331886912b21c3442c47e98d5211242f592c327161fa433f88718cc6566c38e47e98bca132c2f585b31d7e39ac768852b0b0e32c2372c015002e11242f580551d8e21c475d43ad8df60a84226844301520cd42ee85e50bde17ac36f8039002a005c22483ad0dca12cc3f482bb056e376c6e588718d5219f49c586630e3a14249ae46e5875a36cc0548ea90e0e1b5418e8dcf10ba21a4439939110f10eb6226844301520ce4098803900921bec75486e50fd20aec15b8f151de60eb478846e5889a110c0548039008e50bc2ee85ef0092150c02287070daa1bec19a831d005a10ec18b85e50bd61b946fb885d10d221cc37e869925323b0a372c707054210ec22482bb056e1b942958e091be2145c354935d10db384c1d5857b070a3212372c66f0daa08445a886e510d221bc438887310261e1c37e84bf04c21a3434b8179053a39341e48e648df702a401c802d0df621b43f483010ce24b6c3e4887318e2378c0248f1c98e30c7422684430daa1c1c37e869910f2012494c8f0c90f3113422192991ba521b621d844d062e0c7422183390bde1774259854310da21e436a870711c236cc42e8869253221cc9c88dd291c3011c74248799bc6011c766486d8cde00b4108830125b61f243e687d110e621b440988791c1e378c295804516a2309447084be90f31b5438386fd10ba1a64acf486ba5561f923f4c7e900aa01246e247e99b9e011c75f46fb889a110c054833506720c7401c802d0fd250bc37d867125b61f243e688730fce21ac1b4870b0e0e3d5470786a90a9e3cdc030949b09ce3d2441f8f1c90d71134221831d0296383c94c86d50e0e1bf434c8e008fd3113422180a9066a0ce418e803908760c5c2f782150bba085c95a85430fd2052c7078e0d25321b543838e010d32018437e84d3103a21e23f4c051042e085495a831d005a084c6388dbb0e0e377c706830306d21f943f4886b0f2621740488e5103b607740f18e711de638d61e393529c1b37fc273959e9bbf1c1c10b8215256a02543c7878d0f224a2c96f87e706d20c0c6ff8df10cde4fcc7028e132b4a382416786a90a264d726ddce0f1e3a0c0c2958c2504d20a2c1658c8319220fa47804c71842e085495a80612b3e31c42a78f3698e31c1c18183690fca21ac42e89778a9e3c3237dc02d0bde17942ee85eb285e37dc766814b0e0e0da43f287e910d6)))) (q (q (ReplayFast.packedGroup 6 0x103414e4f33895a3bf41b48f19126e3c962808e929e33145474f4f019d463bf61b480390bde11342f284430cf2145c36686a30d521a9c772c33512b6155a768d27f09753b2e02395b29cff382417f8ec69bff39fc6ff4ec59d0a0adc7464ebb8bde17942ee85eb1c020bfc7614a919c620c847704a4f9d720c8470f4a179522285c06f8a4e9483283452080df146939fe17f8ebe9ccb11342218217042605042aa83349cc30c443774e4588320b7a6f1c67925ad374e35486ca9b9f0c443784db78c2a535a6d9c09525f64dba668c05f27264dba4acc155146d063610a821100a20e640fd818c87a30b0c77e436986d20f4475148df8a0e13021e8c9590072113410a843b0886085c33c88df062209341e88db31bc6373c7228dd30d960994167802b1b8e0cd4191948715aa25d46688db69b9f1f94132944d1bad0f461e889590bde17946e786a70aad373e1e8844d12b210ec46f8311007219e47228dce9c9b37e47738ed915aa3882722c24d042a085c25684fd0056099436643d18876113446f8311007219e41e884e30da209946ddc7e50d9133ee01780351bfd0f462a78217042a10ec22688df06224ad401c867912b23a4c74c8df5006a01840a583d1103e1e5404a82ad05863a2474686a919f50f46754854f1d321a641e848df92b200e46dd85590cf2113422188df2a2e0cd270cce9309ce3a62706c43b0886125a46fc959007236ec2ac867911be373c35386c89b9f17bc2f285569b970b64a264a6794ce37145268345151937161a0834f14a9299e5248a6706b6297263acc7519e20d6c6704dbb8de200e267dc2d30d95334610b82130ac205024bbd23b0509256601c8959013225da5cccf2b09ce3c424c0c033005e37da04cc67901321a8c2ac86c892ef0da4751495986d225647514943889a110c4a149598d4600e436d843b089a0c4434284430d960b3c4a1c5530e8f0ccc38143698072113410a843b042e0da43a3886b256a0c444ac486b8a9a21ac27584e912ed21ae6e984e51b9d1d1e1b484e300721d1c4a184eb09d221ac4378dfe90d725f4435886f1e3921ae2a782c710de1c2475f8e2705fe51fc435896292fb21bc78649438e8e0da427180391b66378c6e2870905fe0aeca3f87cd0fce258c6db854f1ba613946e7886f8d0621ba3a3c369089a08542218217256a1d1c6d98de31b9e1c242728dd30a9e36dc19c8147064e250c15082af2892371a4a1c217042a0934256802b042230dc5338b6704ca31ec06f855d19f5226606f8a488e8f085c10a92b5049a0b1c27584e91bfe3c747868709095a00ac2a780511ca2052c0178f1d089a084422183391c4e031402d8327130230dc5b3897d04d233440b681710ef61e3c04843699b820b1c5cc8369005e052c44c89432b621d1a4a1c8991b822e641b48217042a4ad412684ad005601440a582c7089a110c2a7929912861e343c992390f52218c61584fb1b7638dc02d88671dce1ad48d092a90b0a32c26ddc709278a33c41938e26996338dc7308e7f10ce05640ee8ee7035e0ebc94e4c2b9e924f147884c1d80b6017471692a91c31250e0179491279e02540ed8e2d00ba21b470c4747829600bc10b8215256a0b1c1098f371e1a4f144318793292202540ed805f00ba250c76c8e751ca6073c0f18746913337045cc8369029600bc10b8215256a00e4342824d058e084436d8c1d12ee128c33585530a9a38a4062805b279e1e3c3c6928b0f3648e43cf84bd0976219c08d85271db20c7437786af05360bec132826301c200ac0ca8e5302de05e444c877a983b37045cc8369029632c21b4c217042a4ad47028dff183a0da47074c1d842e085495a8dff006a19ac16387090d1e4f146dd885f1c024b7c1e84369806a0da25cccdc117321c246158df71c1e00cc1b4c54d1c0230741b44d859bfe25663418958983b154c60e4c2b97321c246e082c7005e052c722854d1d512e666e082c700723934017814b1cca38345cc8dcb1d892e6621d844d062208442a684fb18562e6465580df0aba3612732c69300c231c404a8ec50f26218c36193630cca3afc283886e9c9b0b1c7028df70cda00cc6dd8e010d2601849b84dbb858e15347078c2b0d1e050c36193c11b7539264368e709c8b56c4706c2c70d7217bc2f285dd0bd63b0ca4a946f00be016c02e8f371db238a473a92b9281a0f1c1744ddf9e1a31c475f4dcb858e5254a37805b1e9215547164dbbab4202540ed805d10da37ca658c02f06d131c603094769857153c27d844d0876110c2248339183a28fc52f92fd0d6a4a748d092a90b320f64165840f06222a141a08a4e983b05240a58dee969f01b44414ad5818a051c9d04a51857651fa4bbc54d1e19256629b8098928708541088051031d21e636d92fe90e30854108818e90df14dc260486d842a084c2cd81d090d309b41884865842a085c32f9332907f1a0c28388138a6e13123f2c215042e4e62386c6790a261b2237dd3850fba207426b46e5842a110c224821303a207640fa83d68dbf1f2c04843ad949e2d3c06b8ca686d30b1cad8403980723a9a0b5c05d03ba024201cc0391d3d02a6062814701c500e621d844d062e00e4054816b1b820da40248e930bba17bc0248543008a011c181852b075a14ac2ee85ef0a8610ec22485150a9a329c72984e51cb61a8ca2983ab0dca) (ReplayFast.packedGroup 6 0x205c32142918a4e0a3633584ba831b00e402c800f04ce024c7538e091c6200bc43380950f1a48e40c68e7b00fa3b840d4c6a110b506367538e311c1200e4007886715aa3d5413380a1010a066404186af031a0c7499f418d9d4e003c4338059012600bc04a878d0f3e4f7208cc0a10072016413380931d4e11342218213260626044ac80950f1e1e3495592df052212940c6831d06660a4c19c807d051a04647638e091c6239ec122949b05fe03143bd863d176a06a426a4119894a099c01c80590126260404a878d0f3e4b7c981869309aa212470f8df71cd6031408c81a9035624bc3bb484984ce00e402c80930d263a9ca4a945d1b090a467978ebb10863b020c6c18d04ce024c4c08ea701422564ad88039010a0b8c148807d04ce016404989811d4e02844ac80950f1a4b7c3c792ab003a3b1c7048e311cf652a4a4d8ad510923c5433a8f551eb621547ac49598072003c43384e31e5e13ac4be486789d2139c7a1883f1e291c7670f938f1d9906360428267012625649818267010a055451a834514890286042803901020284171844300f611341998059001e024c753854d0f4206347708eb91bf21c7476a47a189e6543a0c6c03900b206347aa8ecd1c1e3c7438ec4eb292906364c0930300720164133936f0fba1e4c04a871d0656306c6ff84eb1cfd028601c807b010201fc02c8267010a3a9c05082e70a9a069c049818d0f4238dc7188e2127e2389a3d0c6430f1a1e4c91c88630f22219ca2a8f548f233b8477393c51da9069e27983d0831b024c75384e307a233ec38e81a709d624e476a8e71031a219c72887dd0f2605aa0d3c71d19f6382473d8ee1152203140d3471d9c6213ac71341a7834e3d0c3c6818d02d6396a321d3cf1be90f4629b92ac814300e403d8081012602842a692fc8143110c01c807b089a02041998267010a2562049cea70542028478088651dfa3a3401c8081054202847808efd1d1a00e443280791e0217bc2f285570db6028415084490bd6219435783d129060b1c15c8f2f1c6239ec76384a500c205243428e8d0072382400f800f005e031497f827904ee0e641cd82fb1cb61c740ee815927aa0c7408d87a10f461e6c3bd881b0f2202a43218dcf0126149c78a84e325590f4616383d081433cac15086790ca20284368876b0aca1baa050c0a11b823cac354895a9e570a849fe4e8d809a3a3278cc44d08864f54a7f938a90e3014c4384f018142370277ece8505823a8a765c68309813b160e082029d1b1a14187827681433a34744807301420a8401c8ecb1d893a3605082ab1d19028605081fd1d3d3bbe29f93169dcb053401c4ecb861e3b2a050c0a11da3003c021803881433b440a98039014201cc15086d111413b4615080bf016e145428b80731dba0abc7a1417d8cea0e140be4a719496037c53848df8d0e237a730c04f0a724c5a72fc44d0876084410b8107021601341894dcf89ce134a63ac153008602ea616c215042e093c040802a984719dc02092f525b5272e15380948c83014c0ca41a7848e1e7c91c82850502046432081a70eed25d630a823492c7199c15a86c292b70ab47774957a462124249cc4eb1e2122be040944891433a8c1578e8890cb0ab41638ee08fcb1854a85922d25a51f5619193bb26dd14061ea82ab076a30b21b4c6790d99099e01c8df5028e052c70e806f1b8100e61b48f1900720da440988a1089a10ec22187d50a020c44133826504c61b9c12682db05ae1f944328663095a24e424b8f25042a085c457898d13663a3405783f7119924e601c83691026228421d844d0a020c4413287e504ce093443287d50dce198c25682d705b6110c24b8f2513960d944d9450180720da440988a1042a110c10b8501049a1a1402382cd05b609ec01584ad1272489479289b306b2255a49cc4ad1026085410b89391e4a22ba49cc44d0886054470e8333244a3c94744832118e9140601c836910263a4c1b480391026228415087d51bea24e4293844d088600ec74282ff29521f343ce80a90a0124e62938e851d26010433b8ed12951140670e895b0aa6153c19a82d50a01238624b8a668fab00e421d844d06d21f540238dce91bb3c447a184e51e551f5610a82170faa1934327802a8fab00e41b488131142113410a843b042e2374015865b0faa0b6c73047d5842e085446e802b0cb600e43778df5042e085446e802b095a00e41b4881311420a842f7844d0876179422182fb06220b3416b88e10faa3c3476a869300da3b944098ed50aa64b4471348e1895a3b8479786a100da23842a992d11c61238625685ef089a17942218ee48fab12b4226844311c20cd44ad92fd12ea139476c8e291e6e4dac38487d512c52386256844d0886154c19988e109ca3b6471486952885238621d8443139625d41a784971365237601c844d0876093432e8e6090271a0c024850b1025228677e8369089a10ec22188e1049a093c1888e5f124e228417f88dd12b6154c19a48dd849e37e422195951bde0c8449548a1842223741268df701be035449c855d114123867a4843b089a0da4799804706223c0477e88e11bea3a4c17f8a510f9a1f9c74f8515184614042a6854f1d52387438489629e930da479980471e020aec7424f339e02085c10a802b1e6619341b48f19055e0aec16280bd0fca3a147448e8d04f2)) (q (ReplayFast.packedGroup 6 0x78c75f410d9d4e063419780350422085c187833102190cbe030818d0002024c7538211042e0cbc28482850a7e3bbc0a7810d02860bec18780950f1a4b7c38e8c231c4e4e3c78e4509865e3a9c00086790db614fc37544fd803e4c32197cea7000200e4284832f0db61a8c27e8079128513f635186db089a110c3a393ff059e4c0c2ac93ae865f01840498267012a1e3496f92391d4e000433c832f09fa1aa4977863d0d32383ca4d871d059e1b2a284cea70002378c030809304ce02543c692390cf20cbca8b84fd8996393497e949c865f018413380950f1a48e401c80791d524dbc74442858a12543a0c6ce9f1d4e00040c686a90e19063614280b31d4e00040498541001e00e40278ed51db2139c0168ee7031a1a641978e20850b02cc0078039009e00040498ea704fa017c27e8b990a82063497e85e50f1a48e49b782850d423cda2f2c02d012a052471645418db61a8c4a144fd84fa02cc753839d00010f4635092c0873b003c2f785e50e1a1a8c2ab818d889a110c19a8039042e084c0a781408167000435380b31d4d05ae33b943e823304644fe8173142104660bc817513ed02ce33c80a189fa1b22000c08501263a9c22682110886028400084e3072e3a8c27484eb127214fc78680b3001e00b4025804d10d6394475f8f1d0a9e0ce433687091c4e016c0a4832716ce04640488cd10f1e1e3476a92ab0f521ad48d0929304be4aa42c283af02da06bc738411983b6077472440b3895a024c7538211042e30b4777810d1daa053c17d830f0d2a389c75f885b006648ec4214097849a0134015400180023a8a001c683009e078a000c0a1010a3a9c00184ad000200b401a8033006230b41ce81188003000c2a680a1000600042568093012e30b4027804b009a3c74384816b0292153c71340978142000c00080b301263a9c1ce8ed5012e017c7138149031a02521cec68328c5063697e818c81673a9c29f8093001e0164040807b262e050c3d080951daa52347134001800602840498ea70422085c25980010166003c02c807b0a7e1534777810d02860bec18780951846293c0c640b380061534000866b0966000c0508093012e4bf4059805b031a052404a418d8f1a1e4c91c886328261e42059ce21031a017c4414097829e3992000c003095a0284616804b0002052404b854f1c2d025e2a684ad185a013435a80810cd6024c0a4818d073a1a3c384886110c64e0495587930166025c2a78c1c8003024c00184ad185a0284025804d0cd600041e8878d24721ea42a684ad185a01340258085089a110c2a08339115e4a4c17483c70d6a307404084b3278a30ac65884fb0b0a46822a0c11107390f462568c2d0096013433580010d6a025402d8c1d0aaa0e769e2818d8bde17942ee85eb0a9e4ac2000c00f10c2218c94592ab0f2612f404a800100ba076c0598e3f10da395a059c18d016505ae1098ebf1ca219b478e868f0d86218443192ab0f264b54000816b1de6076c71a8e70831b05d412f41199d7e39443428e8d061e09ec1cc82e6800702847538003023200b401a8033031a0cc62a08e92831b084410b810d061e4fe475f41199d4e063408c81431ddd04660c6811901263a9c10882170a7e3bbc0a7810d1c520bec187805b1d8202543e5884283c71504264418d9d4e1b6c0f1853f0319078e026800f01260bec07981e32556210c74241e383c620649e68e9883c7085c109806100be016c76c8e29066205020c6c04d0096013c04982110426042c0a1818d0f1e0254000806100be01740ed8f0d1ca63b0476c8e750cd6528471a8ef6831b024c75392ab031a394475f866d04be1bbc1c286811e4106369458ea70232394c9f98f3b0d021bba001c0a10006050c0498ea704220634030869303c614fc777810b005a013417d8ecd10864b8426941e38d26024c75382110e12078c29f9317021600b4027804d05f63afc336942a83c71a4c03080930ef24f120c6c0931d4e084479b853f1dde3984085802d009a3c3417d8ec1278a4abc42140038142024c10a821104260634127800302323cdc3478709073a4f144318793012a000402c805d03b639d40e783c71dee078c9bd8e52873b024c7538215042e3c34255804f00560e7402c94748233024cad84003849e024c75382150422085c0168003006a00cc31f8709073a4e841e88079005612ac6ef830f02310e762f782110bca17742f582171d860e74786463f8422085c78e839d1d990f4610882171c4e387c1cec541061e04320c6c18d1d521a5402f809306461c2431f936e831b02840498ea70422085c76c8ee70e1231c475c830f009a046629f810c8143024c753803904ce003c02c80a1023201e41e88959031a37e401780950f26218c3c8883f1db906360498039023201e41e88ea701422564321807700b2099c34a881719f600bc0188e011be606347078df1169e0ac43348dfd073a384a40bc03900b2099c04980950f1a48e4a09832301261a5413392ef1e6d190e01c805904ce38247708f55005e36ca1e8c553023106367048df31bf2385427488528233028401c805904ce024c7538119031a3cbc7148e01018a0f449e7878d24721e7c9b58ed902360c741938f371d4e1a1401c801f0db64dcc97f43d189c613ac1e88f0c831b00e402c826701260634274869328e61a4c27480931bde) (q (ReplayFast.packedGroup 6 0x16ca947cd85087e555a57cc2e105d201cc94e4ac395f24a3c561536d822a36da9b5c8950f8a1e829aad22b12851fd603b81ce880f101c04481e8865311dc91587f506521fea2c5c6110b154d4e2439232a69b1ac43a053418c4248fa99dc48724c9495692a8490a6671ce40cbc5710c26065a986d4b903d14bee2fe92fa9e4b4cbc00793189bf337e462b83631afd02de05b80431e494c0e0db9396a5fb17f422c92fb82e60872947c115251d4bd6380829d06654bbe0de95309db311dc76c52e188ce09b479b4e998e62066474c4f518d4a3d443a052d581ae086a2f0c5e125a303ac0674bdd9ca64e5a571c7351b6d1dfe66d8bdd0fca2b8a177c2ef0efd4b063b580c09d13120430a8e892a9d357e39a8d5e9e1b120478652bd9fa60abc7fc52b986e20f5295ac23f00ee48ca958c467031603f411152afa45624ba05bc043016d37366e682c51bb94aa62ea85d90aad4a8e2908556a51f1cdc6db527f888e0c42924c04301713b9e7738fd2a34f224449751a58d4a1d028d0c06f0176004600881409ecb145c3684f61a6a601c405b4f5b8af217c27acc613090224bc0d58e889eab11fca7e4f518c961b2a7a4c1b91e921a02763c621047e3b1c9194f4987b21acc14d807904753cee39b913c9e2b11f478a4f2b9e3a3604795841518da0d8c6d84f3780860c42786c2f1066649c408886f71e1a25d231fc26f0c7d3cce63683491a113cbe039829c9e571dac78e80c11b013c9600c81069e430ba4170807326553c761b28db09e2b1be47028f0da45a553a780c1a107813bf630a92d29def4f54a819293052e5554779c07d27ad3bbeab09293052e01f42d74ee79f920aa47fc43ab888e0eaa772c76f1d6d173e2e787649dc31cc44a14edd8ee6441276cc7372a753b56068925286530ca43b14ecd881a3b12763c1b11ca53b0e39895329d8309a41d14ebf83120e8a75dc4590bc925de03489769d7301bc03b82009beb37d444b4ea9a51216ba74cc9431d1348b41194e7f928652c41194e7b84a6385273ad54f254625d2738c1bb072539ae75a8eb7249539962f992469cc31d7c17a84529c0b18547024e5b91c237d218dc1b70635395e03780ba9ca704ec99d443184c60b82194c43106520efa728c47d0469393609e93ca827308541b99248826704e40994e49a65e003c9964e3f8e4a0e9271bc725074d38d60c1818b005538c639283a89c5b06e41c94e298d121c92713d591047d388636d83129c3f44e48978705226938762238439074904ce099802a9c2f06040154e1586e600aa709c1830055383e19a8e0f067138261138e090451383e03c829c9c13012c0844e078452089c025932c9c0b045411a47458c96191c3a2431986320eaa6ffc4671bfd0be60398296819b033417c4e0184da0c526ffc3131bfb0e342294df986be0d946354df7880a44126fac809092137ce0d5861304650c6622383189be311a41134def84c60ba23aac47b0ea9378e42a94f892c71a544b14ddf8bea15fa158c05f05611bd600886f49b9f11fca8a4dc58c16493a198c675066136ee1a68dc4851f028c1474db38c2656726c2c46929e133ee22e94d299a3119ca77420f80ca4fba063c20f018d0dbe125836e85df0924177497d88be25f24a1c615128524be23d892e8a3301d428c4cb180da5272653c03f27e531c623594ba985b0abc9b54c2b890e4bc2611c6d50df9220e8d3874b0e9e4692405c21110150e4e310888282bf0e4c0af4c1d895a30b25ccc05528412d3e16d94a695ab14449f54a9181024682527c05526812606240922f245626024fbc4872b01260630a894304661cc40cc85ac92fb17fcacc495b8bf2256622e8629250e564a1cbd2ad072e0c424a1c4810ec924e61459338925f1844a6248e18c2a48bc915823307721d922f2c5ff0bc9220e246813f048521b6358859f09c121ae306862890cf11aca84485581ee551a424c60b0bf218a2421ce071c0a17c240bc1cd278d065e0cb82328f53110421a83128f43184c0d182328f23183c315929f10961bdc9179327022208d23bcc6210e8f04bc919471d8c524b2c3b246e5891252ba341c4a10c551a060dc848b07a9190e223843704c60c4a31fc46729a20e9231ec6050451179606b821e8a8317dc315453f8d0221e214fc29f047d057e0af94848a6f017ca09451989fe31d204bc215042e025a284c5990e850f46340936c873b18e43b5432f80fe4ef41974331870a097a197c59b0dc9078e29b86ea831b2e5406a8ca6821b106c16f40a180de3b92000ce9f031a000403a8ed10072078c753409f81f61baa049c0b9017607f4170400180023704768832f0142024c753844d0886204c0f1810d007201cc0378333013e01bc70e409f80e63c9474494310642027c52f432f81263a8a142c06d07a1028628a818c8127000404985191b81024e75386792a2e3a9c6f18093089a110c19a80a1031a01bc97e8285065e0cc404f86d08663099c226843b149228dc16d8310865f099c21d844305f61b4404f82dd11c10a1675380a1001e06340f1c1531ddd06360008dc08167010433b92da81433a9c1ce8ea70cf236ea000cea7031a02840598001050a3862086c1431dde099a050cea7000219e408686a70141043674c8001065e00bc018810d19f637c49c18e04821b3a9c000818d065e00cc01a8679021a) (ReplayFast.packedGroup 6 0x4626193832123112926aec8a48abe3194caf7c6470e4957b612695eb84a657a2722c2631c89288651095eb069a0d7c5db4a21944a28ac1a38a20abd72f5c1a48bba8c7b03e431e55e98cc2193c71f43bf88de0efaaf3c9570469579623e894887e32eec1f88bf0abc70fbc5e355e1867e0d0c51e55df8bee57762fa8d9aaaf3183c2399578abb7179c2ab440188020fb451d55d3900218b2524d5d314920d4c51b55d986b20d341af8c1a89df022c2774e37a6f638daaebc60b0b1157561f98a78aba70d041a38a34aba30d2419f8a4c9ceb48ac91782f1091239d2a85c12f2b0553d600d800f0329535e0979584a873122c3bc5335862e0144a7a4a059b62281499a94ed0696342299aca051b620d5c6624a05940a31b2990c8911db13c0620880c09dfb120c24e4aa3a5ca1a8c99a4a9f8e4650e2502c0c107c2103c20d8a050e8e106c54f8c172a1622543e28efd16392a7e2078d648e8f18842438746940b1dfc53a8aa314fe281423d836d0e6e535c54f861d2ba228c44a193211e01574639b847b090e08fc94a819914ca0f049908ed8ab9f0a2ca9347c386da1f0aae6d3472966088aae5c3f303cd57263448726ab8f1ca489d959fab3e34eaae2c40f082a0dea27ed5b709fa198a008c06f002202e2ab9c0fd29d3061411143cf879e058a991c0210036050227ec4fd004a05020b1c1630e320dea799c3e923653c7614b82f900fa07fa713c605030a55ca6fcc1b326450f961f2847f29d1221630f8e26845f2214117477f9e3a1dfc6fc4f1d9e3a1dfca768f32ab87117417547cf890e1f3a3b4c47b0ed12e9e0b88ba6a733095c8704f1da7321dfe1508f1d0efd55ce07f82248b9f07341c94329a456173c194548da7e64922981ce53260600aa974c57502ce112c2f84e058d624ba23bfc77f1b01336e394913a958705d4ab9477fa91a1194a64877f29191f0e176845b08651dfe7958465293a5004060841b0efe2b0cae18cdb182e38143e187f71aca1cdc78055c397d61f946884f0186da0f9c7804af98d122be2ae0c45b05d54dae240936b29f9504e30e9412ab7f0f9c1c343df82220f7a74cc4890516120430a89391d320f5aa00c465280136866d08cc50dc636c2a9dc2652a7556f60bc9092ab771a14375543988ba50e4a2a55b7804600740a055b38e721d5a38ac7150e4d56c693d8cfaab3f1c8c6d4553b82020c4238dc71b0aea0deaa68c3e328915236636948529a254ecacf8f2b182e56aca468d3aab5f487ca85548d9e56351c60b84811b02115424888032456250c39b8d649a8f351ca468d1e9a8f0fe41f48d46a463120491855ab8516122478655a98516122493853c788ea4f1aad3c4ff017156960a58fbaab47417cad0c1491f75567e94a94d0ab3b00840098106ab371daca6455998d7612d42765557a45e48ac73a553ba9a2543ca42553383320e4aa8ac6f70ec1543e3b594ecaa131154a5c55078906548a3b4c6110ed15346a688d092a0e3cac69d5507976211fc60b8e050f821edca2a8da8a9a35344684834d1b012e9e0ba8ba6a9ff093412782e0a9f31cd489e543982f250e2a78c043020d53be3238702a9a31daca685267890e499aa6bc1a50f09534e1ba83d8a9a35214a62c4872977118c24e54b988ea51daa58c803295f48aca7e42eb8e6e0baa3c1c4a50f05529e917922b12ea553c08894a687bf066439886f707bd529e37b833c85d711ec1f4836d041a18544a18db72a82224c08882eb0fee541c19954a1822236daa4ec483081e1262a4dc6a70cc552562b8857ca91b0fbc688548b8c4210d49194cdb88fe11ec66d5485998a0d746d8548385160f7a3c1c06d0f0632c29f0c4890516103ca4187c5112a250caa787310dee4f82a41c40f090218544ba823302220664a3fc6e5088e24e2a2ec48928b9384e70987b8a8ef0fe4248532386ea24e2914c28b090e48a23c2c47b0e764c8c497417782da05dc3c2546b86221a14a35547585260ccaa39c2f124ba0c4c026946f8cfe09e2a35c04704f15176917922b1cfe111c73a545b8cfe0c52a2ac45d0bfa05e410e544988de124273ac4811ce937ce23c8df2a8871edc10e542780aa509aa1fc67b0e4d50e693d8386a8630134a1c410f80a2043aa15c04d00960e8aa10c10b2051357e39b8d5ea6ab4d5440154138aae13642b6540d801e063a9fcc3a700a20e929f9c019001e042275fc2691d7d238623d88e10f694fc630a848104654fbe24088e092eb12044ba538188d24e029ddd3bb008e0e8a9f5ce7f10054e060c393812a8d4f7633d87250ca61b2a918c49124623bf2987c461261d4f3e3789134a7971bdc0888336910b1ec43e147f98ff222129e3cdf50ecd4f0617b9548a7770e8c9bd8276a76b1a1437647698e761da237fc6ff0e02198a1ddd22b07761bdcaa743bb88f20834917922b12ea0eec08887fb05d60ce29d7c13f07264e9697a807d06650eee23d861512860eec11953a1809601341d45399a732309c1ae8c6aa7330d541b18cc2a5eb4bd419c53939f663ea41548fa68e231c449368724a2071cdc8815391907616229c7c5750be13b06234818b1d814a8e30e92a2a7171f0c709c7b103c91bd623482110c0a506440586f51c2637c29c1c6110e7624bc2b881a52a494e069bd948b074539fe30a8481245e48ac73f537b87461a241d353718e62))))) (q (q (q (ReplayFast.packedGroup 6 0x389435887498b4e1d22712d2df054248e49b78287075e1d7471287490d564c2c79c4e258b0a167426a8f2c90fb0a84b52923926de0b5c43e8e251e0615549fa8ef890fb0a84b52923926de4b7c04d8e3d1ed615549858f3e89a7140c16696a525be21f42698eda90fb0b3416b8ed310fa3dba444c2cd095a011c3af875d049a5a843318ed70d1209ac7758ca71c9607ac998487d89fe4ef2281c2a1059a5a9491c875d0a0621f435893db0b4e1d241d78edf185a0a0c1918e2f0aa63aaa43ec2cd1111140e16682d70a0621f47b7806d0e9e3cfa444ce9b00da3a2a43ecef900da3b4a281c2cd05ae5a74b53844508960f5c281887d0a065aa44448f06ad53140c1db8f4ead4f5a7416682d72d4a48e47458c2d1c7a0edc712569d859a0b5cb5292392d4e5a746168e3d0e9e3892b53c2cd05425a9491c96a705063a2ab53c2cd2d4e3bb419185551ed55a9e2258445059a0b5c1eb850311131d3c77d45038a06166c0f98888ad4b217c16b82cd05b60a843348ea4ad431d7c3ae824d09561a2c3314f058642155471946698ebe17b422885e30bb6093433484ad10fe1a2c7028f0490ff1d7c227844510fe3bd49e28f030d5a4a64381487f895a1d7c2f6875d08a2178c2ed824d10fe381433186ad2d421d3c79356a1a78a1d3c7b553599ec64f1478d487f8d0a1a2443f86950ea23baa43fc87f0ea23d9a334c44f088a19a49ac855306654d66b508ef91da6154c9ac8e24ad471a4c34a8edaad431d7cb4f86ab0e055a7e3a78f4f073a3dd2b4eced31edf1d3c7764f059ede3bec78393670e963c127b7c7511ede3dc63a78f4e9edf4d9c3a78f708cd319a477c8f39278a1d447878f3d26ce3cb2334c6691e960e747b746698d261c249e286c30cd25a74a078ed6ad3b503c77593671dbd5a6e7988f1709ce3772b4cc66b0cd23c8ab4bc6a10546083c91d80b2a5b70c0496d502b860240aab4ac073008e0b3405d56938c6a1652b48caa70dc62a5ab47c46504455a3635186af05c55a2e035858709ad43469c982c1056a4342b44c1731c264beab43c5f510d55a1637c929ea8930fbca2456838c36121c11f538b83424b4c1f3938a84c300f433a8260a8630e6ca184449ad06477a221c44908860f52b41cff309ce4712b40c06f01714f0e01782ad2785272e01989caa613017c156809490bb1a8498447e98a5600ec3f4885cacff0104130567da9ea556a14dc0730535503600d940cacf74f4c3134885890e2212b3cc1a108f2580ab3bc603045559d620b92c0ace7118ca055671894218b2b37c48129f951de22a94768fff0bb43ff8dceacdb117410e48a580f2229214ec47f2c3d09d61398275001e191c14e5229881e48a296ac5ff25a94a3e20b928eacc71164b314df9882637e2198c03d0661564e22e9592a78304dc9e0566b889a0004370843b062d1e462408790aaef1854abb551d8c225472aa0c47b2a81554e03f9552a99711d4a65565f88f63352b29c4592cbd18fe33d863ea0f7166cb295069a31241a4191907aacd3562c5c456678bf223f2b32c45f043d0f6621a83d8acc7117c652560b84da582a9efc24f27bd59864be8c8eacbf495410f4ce183023382b2ec1152bc9596e30784810e39596630e85569ca30454728565789ea1712b2ac6230b8d576e30e85aa8bbf177caed565380fe1382b1fc019001e0412b1ec6b50cc5402e307957a9eff21343154f779eee3dfc0a5900a9fd74fcc11449f9947a10144fc43d387a616a218cc31909853f66b1e8fd92c7e3faab28c64709c1593e21f843507494e569ca8556804300840098108ac9b05840c75645849a5912b25c475253d4e869d093189b9b373416182c71dfd5926258865f0caa1d042d9564788b2087ab1ed63d237a139c8ea564584a20c4ab21c7b7100a590623a8490ac7f13947ef563d89d213ac8db563b8bee17d467a56398d0a1bca9b1c6e1000149de9b19277051958de23a891099c315d46705635ac6a2d341a68b46ac6b0d641a18b5eac671edcb18c84d0c594ae60e092b8ac5f4ab426092cf0d0e0ea2b16c5f52b1558ae3068682ac3b587426156298bea35e2865c7392195589e20a876e8633015418c56258f121d62b11c5f70bea2752b10c5f72b1524d649383591269587e306871cac3b11a40c5804f0445586e2fc85f5143558662348e7b074e0e941268e34a65312044a4429f8d664ca414f5611849a5842b0bc0d716455856a5288a70682228aa52c359069a25025e4cbc912fa2ca207ac0f5005550ce34294a499c30dcca1942318c1e1e2c1184c518bf217dc5d14a858bee2a5a52fcc5114be0d7c1a48ce094bf2a141a38a5e98a328fc618834d18a1584e2fc85f51755385e0258e16ac23093c16f560f8f6e25f2b06c0451c2e02f21f8c3f108060fbc5dc560b8312015a7bbc149028e3ddab04ce5f0071581e22c845716b1581603a80470175580e307878b0465580606c80d5165537f60238e56872b0e546fe55ff8c1618a2afec2010732081aafdc1890302394a18cc467009e014c18c55f989c2194c2bc43ab8cfe19ec98f83150626012c1d555f786e606040b355f580ee01e495c55f381ae2d32af0c5f7181d574622b896494932924ae855d98bee35ca70ac4690422497c70a84528863106421850ef864e0c8487755d1abb25744af08c20abb331cc617835514b9) (ReplayFast.packedGroup 6 0xebc1e588771b7d078e3ae850924d63754a148de4834f074c14280c7034e37446ec8ded0c72589c0f141a783a60a140638853034e379c6ec875d0e9637a46f6826b09ca3754143c6b10b321cfa135c2a10eba4f146f2876d081e49aa0d3c6b70509031e42980c7034e13a402f85b0834f031c91c885f10a60a8413581a71e2613ac9e28f4b0a9a3cb20d3c287034e3cb2143d46709c613cc4b18f3484d7214c142824d0d6e09ac25580550d165a8441f8287063e15343558f3d0e963cfa18fc70b089e111419a839b0646342a143c75f0bda11442f185db1ece3cd4702874b226509ae14286b7018e48e442f87dd0f261f5c945805f10a61d7c13584e309f63c3c9e18963006a0a347018f350a4e1a1418786f284d70a841358e1b03b6171c31c8eb684d73c3c791874b1e523c9c31c8509033b103c3b740c780be214c14282a1018e13ac274819d0d6e0c7c13584771e1e4dbc14344778956017c1268c2d26de0e6c2a68af487371d7c2f684510bc6176c7b48f391c0a1d2c7b5431fa6de078c78782878a9a3c7a0f1ca4f00aa113c21e84d2833b4dbc74140c7850a1d741cd8eaf050a214c0f1805f0db2218c3c993c310c24a2c42f96990a6e0c7c150936f185a1a5414383af08ee091c1f0874b133e128c01a828d2712329c70d872110b2147406388950ec5031e3d980c703ca06743bd46d9ad320a8402f936f185a1a5414383af12c61b0c41e874b133e00d4251853706a20c7c150805f26de1a54143824726121e3c3c9928b051a1b649c4499f8eba3c9c9358f1e907b3da42a98e3a8db31c8441e851d0db24c8235bc75d0735078e150805f26de214c61696a103c6217c431879327861adc356899f15eb154c715499f90a6017c96681e28d6f1a2c708946327ea3ce20f1c2a100be4dbcb50805510a60a1416c896303c61aac7b1883f1e95078e4b1805f26de30b4b50868b0ebe1adc356899f03c644ca35bd6a10d6e069c7b149638e16258a4cfc74b2d421d7435b85531c760e6e1cd95c890a70a1416c8ea4903b1c1c3ea44d3a91e20fc18b44998eba1cfc3a08585075e3dba142cf05050a3a921dcc4e309a50a1674783b903a610f42f18445089617a4126867f1e0e0a1435286c507ae207457a85a91c4a1264429899f0eba10f422581ef1c6d2bd67128af51a9a1cd47ba4af58e6e3dd24cfc88115ea0fbc57e48539a1e34fc1f48d16903b093433f8f0728ce38944298f40850b093433f8f07103a3a3c1dc875f0eba5a843318285290e1d744cf873f0b3a3cb24cfcedb088a112c1eb8f3f076e267c2898f2c850b3d742738f71050a0a849d38e251de10a161508eed050a503c7b54f719eba139c150875d0e7e1d042c2859d075e3b7c7b7d35b10b93d767128f28903b3c1474783b903a609346ee867f1e0e375440e96a11eb920766e486a100da0a84227844508961a9435183d71bd20cd46f2809b076e0c8c3ee8e6f103a50f27aecf071baa37243ae8f5d1bd23dbc281859d0e7d3dbe350806d05421d7439f92450e813d766ea8dc905420edca43937c9e0f1d7c3ae84ad29353c160e986b905cd3c0e3af85ed08a2178c2ed8f271e1e12b47024eeb8eba1c92769ce251e150a163af8703063a0a12741cf2d1e263d2c35696a09d03138ca334e1b89d651c2423c4e909d63c3a269d4672d350ee6225844507aa074c15085e30bd20b9c26988470d1a1a8c35385b3077238947ba43b99f46111422583d51c360ee42278445066a3b6c79c83b71d050ee62278445066a3a047368ee90772161c73786f91ac13a0604d83b70fba2074b458e811d070c8c737c73519b1386e2278445066a112c1ea8ed31cde3be478183bd0b0e386a429cf2909ce37b2423c24d089611141ea81d305ce19fc269875f0eba5a8433185e30bd212b42d9844b088a0f5442988471d063bac6f48f3f09ce3c9a775c9a7076e0ef47374e839b923b6c2738ed690a712b4225844507aa0a8427188531c4a3bc42f185e9095a16cc7ba83b7134f1cd44d34e25887a111424b876c90a73b4c7378ef910a63c1a423c5e30bd212b42d9844b088a0f544cf89c90e763c1c77683b51d05140e6ec8f2d09ce3c4a269c75d2349074e3ae844508960b3416b84d30a06074c1ea8847269a3894225844507aa178c2f48e3d8b561d0a712c4e327b6519c225844507aa38942728ef50eba1d443a095ef1e453896225844507aa1d7477c87510e8257bc79e4e1b86463362423c50305ae5a7c74747499e161d3c7ba41d389a6138c16b82cd008e11142258e1b277a0f5c3a481f30b36511442381d28e930b5c26984e31c364ef43a485029c37134c28184e328ce222674a887d89ca3a6a423c5e3088a054491947499ee23bea334cf2d09ca3c4a281c2db1d49134e16d84d30cd2140c798466989a60b6cb5282cd27ea3b8a281c4d305b60a84b52923905ae3bfc1668ee30a0639f43ae854f1c660c84032820f0502026c34683af0e923d72281c069108e0ed49b78f3105023c147ab44d3ad4a4b7c91c82d70542134c28186950cd239e4a1d8efa8cd330b434a86691cde386c43e8e83076e4e141418e7706461554740487da7b64c2c73b46698d2a50ec9b28f0727b64c2c77c4503859a3a2a269c2a1059a0b5c33488612516134c346869511125a8a269c2a12d4a48e43ae850309a630b414383af10fa)) (q (ReplayFast.packedGroup 6 0x5cc0878e5482af031c7468e030d0a02f43af81570a4e4ed417d82911baa0b3c76d855925890b3e0a582ad00be4c243c7878d0f3648e4054936f1c56154c79c4291818e3d92135c0bd018e1d7c3ae824d095a0e6c1358f171ea63a343428e0b059e198c01d8ee30d1a1ab47ab832305223774023807509fe58141e5827885230ab40a5805f289e4c22135c54d018e113c222826b05660a261578e8a84d709ac1444285817a031caa28285005a0a42144c1a7049a3c6c342833d1e0509ae25680bd0ebe17b422885e30bb609341359359278a1a141678e0510fe3dac35b828884d7217c91c824d04d63d8c34282cf1dd230b42a78e3884d72184945866b017a031c3848c5f09f613fc7a38685048e09ac293803509750ace94c88ae850b1d7cb1c42478ebe56ea0d3c1a7048e0acc14287511df50a161598247034e0a140d3831e850b1d447854247850a3aba0d3c3b90d6e069c1ce8f72834f091c0d38eb083c71d7435983c90e81069e1dc81e3017a1d741ce849909661a4c26a873f0e8216142ce83c9034e3b5c7258e6d194e01ac9bc44d587720e743598ef1077202f40f1839d093212cc0d3c3b90d6e0e7403680bd279a206494581a689673c5c72e8ca7101a4b7c25986b326163b8a259c75d0e7e1d042c283c910ba3b8a24cc1e3017a031c139839903f652cc323868508420f2426a84b31bba3b8c156849889ab145413880be896737b477882b509310ee612384cb017a031c3ae85e30bd23c4c7a786b71e9a0ee472c82730c8e1cfc98d87408773132c3ae85e90bc6222c76f880f194d0ace0f18ea4848f091c143c39d1d41091e0f18f5f0e62091c35b8748834f3dcc79481a71ccd09ce0289456848f3d7c3a58f7283c7091c28981e30cfe02f41398eeb1e263d341438e5928b21d3477d42878d3a0184653880d25be1cd426a42738cfe031c98882470a263d3a0f1c67f03c6055c2ac8247818e1b420f1c1e30cfe132c06385ed0bc6145c5a7824704e237f42ab4271889e10f414341e3818e1b442898dd882af1d7c37540bd89c6519c0638157017a078ca268502848f1a8c366415782ae02f40f183b882af02f40f184e328ce211c6ea84e51ba102f60f184e3018e113c21e8047017a055ca378273284e09e434282471e6219a413880bf050f054c18b427180e601c473b8edb088a112c0fe82b31df1091e0638157284e011ca3780bd00de01c403984e30966054c05f8e95088a113c19984e51c663b8c7a2832103fa091a0abc1e309c6031c227843d02ae02fc0a98e9b04e2139474a8b9910260c5a138c1e3017a01bc00f85e30ebe17b43ae824d04e23a920abc0bd00de178c00f81e30ebe17b43ae824d02ae0a1c79882718cfe09c43314287817a01c40f18e7700e63b6c063844508960acc77c81fd050d0ace1f082b3076a0f5435d8c4c82af02f4222807100e6031c225815709ca13cc1f083d50a12140421e844b1cf2137c7394509887a112c76f8ed709bf07e426f4501876a0acc62744f3887a112c14381fd03f23bd426fd367074d0a1e0f184e328ce19a20abc0bd00de178c0f185ed02ae3a94138c6a30aad091e73e8ee3088a112c2808efe82af111422780bd00de01cc199809d003e031c3af875d049a198c1379265149102f602381e309c6031c0ab84ab0c9a195413c80bd0cd21b347a240bd89c602f432a843d089609c41ce935d1ebe21f42558e9482af138c06380470176113c2f6815718ea05440674157818e011c27180bd0176078c3af844f0bda1d7421e85e3088a176c22585e9049a00ac0ab828718ea0544259960d02ce07c40d993bb26f64bd418b86631e3a204c3348f2d1e8a210c7898e2f1df63b7c35191890076031415582470f0512ce063844f087a09cc13c8685062d0a1e9b093b902cd078e143839b03c63a0478b428783c6138ca33875d1e260cf41438f26867b1d3c3a58ef50d6e3c8a144c74b1ed1078e256875f0eba09340f1866309be09343ae875f095a078c33186ad0bc6176c2f684511c0a0b3c23b84eb09c6031c2278445051237246f48de509b6153c19e8db906560abc39a8c32851309343ae875f095a198c35682cf018e113c22585e9008e581413b82fb05124d849dc81670056544c092428982863d2c0a88e2f1dbe1c2415780650fa909c69dc81fd074d078e23b84eb09c605de34486850cd6128c2a7817700b201fc04080751b7e37246ec8de11bce36e434a854d1bca1b54195827103c637a2138c2470e1e0ef432287df051105de323854f0d121a1433584a3096617b421e85db09c21534279804700a201341388dd91bc2379c6dc8de51b7a08ac6da854320f6166434786d50af614ac0628dbf1bd22e7469589d100c61c3c0bb864489e7191c270854f0d121a142698dd91bce16643a58de889a712b4063844f0bda10f41268519017a033c18b802b19c209ca23bc39b1d490f2e22785ed089617a40a88153019e00acb06816726c23d121cdc24d0cfe3c1a0f0c05d03c2386a167c75f0eba12b4b1e426b8ebe4ed4375830f0a4e36d401d828c818f09ac06382cf1d490c7e21e84450c72125c3b7426b84d6031c16582851c4a3dca142c75d1c5109ae06382cb0ea23b4a0f1c75d050d031e0638e8a83a71d749a641a789ca329a063c1a710be48e40e98285018e214c15086b71bce1d2c6f48dd903c6) (q (ReplayFast.packedGroup 6 0x7cb39929c86570cac44588b18caa197c4fb873e9117091c13b88890656195432d865f0c9a13f412384ad095e596439f4889890a49c2195c1e313de091c32d86550c9a197c4448485090e13f442090f3226e4174195965b1211222613b8463048e125c938841b10fb21f44c18363125921f61a88349127521deac58970907f03dc188480facce562c4d747e9aa3e26ba359c169043909de0f189ef04ee20fc2ae86b28ef7117c97d46b38e8e078c4f782772cce203c344887d10962134917922b0f6e183443b877b0fd212044a182330e6206643d385610d651e9e20487a68ef71dec23d8481121d1dee00f8029039e195432f87410c1a12b4258877b0ec921de0f189ef0c1a203c32a84ad0052007c32f84b108da120c3b28741039e1dee25583c38c3a16ca13bc1e30cb6193437684650caa007c00b88772a6e1dec3b594c9078619ac060929d082a465413b893f054645a243fc76b280121de43b896890fb18acb43860f123121de45e835d13e90f0e326865f0e4a196c3768247002e09ec1cd921322da0f0c908486389021e82430cee7054e0b048c8485fa27e0adc15d82a322e1214e965849e908f10440dc83da908711fc6e7891f09e625223ffc47f0ffd21062fc961b11ca23dc78a88da907f25a445e881111f9203e41f880f297d20fe4078f01107e195432f87411e7520fe4d4894f06ae24ca41ec1fd03e216ba40ec46528152046306957c901f078c3b547e99226236c4be8904851b113c14647df93de078e0f184fa8fab10449f1466b88c219aa3dec4ad0962232c468861f039a16ca3d9c47b253d1e76b1995928f1b3f743c68fe8859f04b4167479b8f361e74906874d23591e763a5875123691e6e8d992170e9e482a3c6c4e51ff11dee4fa89690dc627722a8c0010e163a8a280c11112e912ae39b89a6851b001c1894247851a1544123877b0abe156c31a89cf0a0222c432a864d0d9212b425588891d491e0e0b992d48ef7195432d8703252a27bc37b877b0c59091e32d86550aa21c0c37b856313de157494a82472c4618b442584ad095e4a7cabb9636848f196c32a87030ac6091c21d959a848f195432d87030aa215742b1959b087a1194123477b909648acaa789248ec3001c227843d06250a3637b865b0caa1c0c146929509f627bc2ac860d0ec22254400854109f627bc306849f13a91d8627d89ef096218343b0954f0e624d3c420891c851b0a344e7476388ca125a279c4f3116d1d2648e95e512f51c8697d817326191bce41588508d13138c34446d98b7a0a32361d60f10991ade2e091288d672334476895913191ab6472959312d91aae0ba938a8d2712b430f81bb2b0e5922346d64304391a2e39190928aff51543de857e8d13171c1464671882a0302322c4750c8919ae20494088cd31814ab24667a20e161c889464588aa52c4a5c45ed8ee61dfa2edd147055a3f1a2d8c417018116663218cd08acb0dc4204848307a914de23a961e8a3b4494284d0f907024362281c1990e6216ba280c01f002e4c5c01c44fb851a157c4e744f3923e04544c144dfa53a0b8a26ac4872911134e23194ce897b110418844bb890a4bb2259c61b0c0618ea24cc67125b511de18080b288a30c04b4b44338baa089a146c433051a447a219c43309ca12ac8844433895a445a1e5d11f09ca44221e2c2ff20750f0e180892887731a74b45439b93ca1c8c4cd433da212445c2738fb0863f154c7f742cf891a48ca159c6190be105de0bb82cf0566078c74f42cf895a3a6c272828d1d490ace15984af096218cc31b85f08567078c894429182e64232146c4e30caa19343644285881a4ae2139c249049610ca138c0d7297905de0bb84ab0c6618dc74a8e93116109ae230849c848f181c45841e38c723ad40d3c6390c6218d475b88b082ef12ac88a41578af612fa0a2c3c50785043e1db8323050503860ba8171167d031e61e8b3702e62b2205ec145012102a67d8814920a5025636d94ef0dd5015602a8c6b0d76317202ac6bd0d823642003c00700aa1a2c959405d8c461daa01dc05f055a2072003c03b08ee001c01d854d1d55001e00386e1018e00ec02e804700ea13fcb02815104e2134cb28827680bb00ec34780070e0a199c05e80c7089e111402e8dd1058e1b0c42f9239012a0acc76b4095864614da02ec03b000e199c05e80c70fd2017404a8db52862379c054928b10c24f14144874b03c637a2054c0bd018e329c6de82731bb213ec0bb4095858e02f40638c6109f63a8202ec007017a199c3f4803b0d72031c6e693c510be21cc02e8095063a0c8c4578dfa812b1a3c00387051845017605e86b91b9a4f1442f887300761a3c00387050daa031c02e86fd063a0c8c4578dc880bb031c05e80070e0a4f1401a86f70076218c3c98095148a052442f88730d1e1b5422784450dfa153c94c832300b9025622784450286053c98480950672016c02ec8af1c4500ee0d38e9a800f069c1358f0f1e6a031c0038dd528660bec7468e030076055c79880bd048e149c14688110f3a02a471581511bfa15943b58f40800f031c7468e030076055c7988685017a1d74163814b000e4f1479c824700ba149c76d828d25e64c2202ec8790ab224da003c66b018e3a34701803b017a2184431928b0f361e4c14284bd2922025417d81db000e01740708e770432) (ReplayFast.packedGroup 6 0xc96178832492d30bc494b832586664974192831092c71014b4449598c2617dc315894f909648acb37468d88b21a3249fc0d1243922f6003828d1d0e22f415d8ea49277186c9788017047d24de22c84051267495497d457f8bfa05e42bf41978346065a184c309061a114a496c0ad014a00aa494c2ad26dd2496064804b002d247e91980bd886a08a2017c05b005e02f21d8c15b07620dbc3d581ae821f1a5c155810e802f005c91a4885802e221248ec0172c31246600b8e7a9227005cafd4911802e3852487c0171c2d242600b8e34920f005c981431b802e0c6a482c01717b91bfe00b86fe8deb005c37a4901802e3b1a47fc0171c9923f600b8e528267005c099453f802e14fa433c01710cd23de00b959091db005ca8948e5802e378a46dc0172629234e00b92fe8cc7005c331402b802e00aa468c76b0efd05460a88e5683a7178c2f481d31c79232674783811d5d23066988c8d0dc634f245ec75f0cf21baa1f6c3ed24610e0e00388bd1d7a3b3c1c18e46917b398c1c083851c9d22de33c86ec91631aa416a8f2e9117017c4e5487d8172011411548798a724cb2143c2871d6d21de20a8728908f0aec1518ee2908723fc483833f120520a60038e868df71a8403686fa901f054c92447e9808a01c40f580b88fbf191c39f47bda9c634a2349c16124a210d4113464d88b217e4805821e896305cc10d44af802e12241788371249604e410b966b285600acafa9474895b136c9eb40f5888e10e41d140e9802e03a407a43c3802e03c498e40e181c22b2c1fc8ac881c30ffc2028c3a818f03840634325802e1a1443c4097802e025c01c41e380264d420d3c1a71f660ab487541a7858e0abc7d44177830e546200bc6930e62069c0bb801703c627bc25684af0e6e269430e96872aee212a0d3c017064a12b425883c282ef005c0bb847503c627bc0d38325095a12c448c85f52c3e1cc432683c383820f0a36cc40d286d005e00b869383c627bc0bb860d2a56197eae98894802f1cd40f180170db2272232ac3e128b9005e00b855903c6588c4f7464d834e1cdc487401783c6193400b80248c9b078c4f7860d0c56212c91583250b7227ac0bb81e313de13ee306952c8957161c88b439b88b251220d3c213073627bc0d384fa87371884192923f0d260e6cb33860d02ee18ac425922b095654aa1cdc32503c61a4c00b83250caa193432f873f0ede1c9489e913b09560e6c1b8840d1b091e8639a94ca8e9304b4ac24247906220a20bbc017136e1e84488848102ee27bc2fa8017048e12b44a496032c3e04440cc87310e6a1d223d0c017064a1a4c4dc817713de17d4435884b24561e820bbc325002e13ec2dd817713651e86497934113391d269eb89b8864b0c943ef46ad90062572192c017138a0c94356968713c91ab6425922b048e1fa41ac834d06be25a43568988864b0c9445e46adab5224fa344c4050cb717e443584a104ed18269fd884c8a0311542804503a45e48ac90c85032a5514061fb849089fb55e4193929e89e756246e7432b8c3e0b3a192c7df0c461a242b089ce84ef1164b2040258ee644a200bc32b04ee118c0f189ef048e0094192860d0c56212c917922b002e222ca05888909e625d4877951f12e113ce6e78908802f0cac0f189ef004a1834315884b24560c9400b8277048e13cc6e794db121113ce19581e313de1834315884b24560c9427e8dcf09e513f619581e313de1e4413b44f3a45e12b425788c9090255dc3d0861d12f50cae00b827703c627bc2f985f918e223f2192c325002e09dc0f189ef0be617e463888f6864b009448f848103c627bc3078277048e18ac94f884b245e08d40889327064e260a00bc017117900a624087bf0f41007e425862c802f078c00f888b002e13cc458876b2279005e0f189ef002e007c12382771116222408196230cb6195432684af0cbe13f4a09881d10ee12ac192401f802e007c0f189ef04ee040cb11401f803e00960f18277090e211a00fc27703c627bc123801f0c1a00a4425922f004a247cac5890f2b520d8c480402983c618ac4f74025848e09dc2809326803f078c4f782470cb6195432684ad095e197c27e85570c121874012886b109648bc915801f005204549b5897a805336cc3a4401f83c627bc4218908802f078c4f78017003e599cb2d8924803f078c4f78017048e12b425786210aae04fcb33829d1311005e32a865b10fa197c326801709fa1cc41958247095a00a400f84af004a1ab42ab861d095607443d3c4830f4d009646988c11e2a232200bc32b002e1cdc3de40178656078c4f7887d002e1cc424386ad101e102495b4017890e09dc23186550052007c00b8025253a548c9ef46ad83c627bc45b862d1096213491587b70d5a23363068dce8f7b1cc439a87bc916f078c4f788d311ee1e744ca487d84ee12140f1884788c621063b5849c865709dc123832b11162222279c73113ee211c255432b90fa0cac13b846303c627bc123865b0caa193425684af0cbe499c27e884109e61cd4b2c897a89e7078c4f788b709e6232e23f9684916f078c4f783512bca247a195c88b06550c960f189ef0c1a195432d865f0c9a13f412384ad095e155c30e862b0e7e212c91583251b9e13ca192c24721020c943b2488b84ee118c123865511161214178955d0faa383a445c2770caa)))) (q (q (ReplayFast.packedGroup 6 0x73c47c842d081a0e9420c83e108b217f424888050f6e08740b4825311590e962369581074910b61f089e108b2265ca2a8a9f0f6e10b4a3c41cf839e23e44cb83f908ea116424888050f6e230a0e7d5ed086a119c24781ce84a7094c12693b2918f15c42bf48c3a8aa278245bc40b13a1073e1278251039e549c11b48ad92ca0d4c49e484791f2211c23a86610cae1cfc1278253115a0f841fc83db07ae066421a848b2bda242c4c994fd245a4fc2456c4751159211e47c8475108e22b613b8803245653f44f3484787de26aa421c803245e48ac36542ff85fe408c1818301202921060d593328e4f116449946cb92ea4f2caa74683918a25343f289028bb71a0c24843a588e611bc486414d849e0944246814c867f115422b894684ff5844a7f851712a908de11b83a511460d6c45a4237915a26ec1ae8952839f073c4a0897306b625fa0e7c1cf12a60d3c4b041cf86820d144dd41058cc2041424186570e821b2c2ed8485090e11b4127801d004e1c9c20a8417039e210c30a827f1256230c39b81a1218e0c84191823684ff093c126873704fe231c0d090c30546431a13fc24f067e09fc46281a1218d1c9e1268105086a57ac2ed46cb8bb60414241843504a609344a686cb12621054af446cb8906121419f896e8bb704142438921020a12144c2820d020a120c23685db135625943e189968bb7093c0828615112211b43e0823508da1d9c37b90ee85130c9c191906a821b0bb4aa04105820a10f44208965021a193c082865d0dda0a242ad88b68513193c330872713de3d9a086d22505120432284c73713550a2632b864f0d950436144810d02090a2620a94fe821b24f4127824d0512211c76441058a12239c232846112ca04344f7864f0cc21c9c00a824d0046176c0a9810491cf2594086825104a6114c12683011d0922de4f886e313b1176e1818301205914260868509049a259418090e08a13043412882530a12114c1268e8506022592284c49508c2093c330824d0bb6217ca1f824d049e27bc28445db892a584449e45098a12176a0a6c12d06650436000925f021a0a8432b864f049e093436592dc821b04340a6893c8d2b4274858838121310536232846111ce1974127801504a21984126802329fe1a54a1f88b7020a053487e90dd21da44c4199905707020c844b548e788ca118400a8027092a4c4c4cb864f0cc21c9c1269348821b1194230864f049e00540138661049a24f416f810d092a4c4c3938915049a4d24473491591aa265c32e864f02e21bb4848410d849e093408646958cba22dc330824d204643f486e82ff287e251c1c091308d03094412984632c8a4d8c229450985720a8c7e84505a1a24e4c87582a721b50e961ac836512c10e0e2a5939486ff02bcb084221811607a20e8c1430cba193c1278015003a094c12680230a0a2754110871f13ba0dfc1ea81d1074a24741d48461020a07ac80a90190dda408c1808ac883a307444cb437f83a2088438f89d5049a120cb27898a83a32774110871f13aa1a542828143049a0df428480b50d02074428e824f002a009c129819306fe10d41eb859d07a907460a1824d0a0a2754110868113ba1a54284871f016a00541be80270326008c00a81090a4204143028211049e0074013866104a60e0c1bf843507aa07443108f5a8d0340541c090188a13050c4ea89dd002a08843409445049a1422340c9dd0286005400e80b9049a2754110824f04a61a040a193392b6e27943918979022a24524f2d04f0702412a4eec69513aa5842356c74d22090dfe00a8023020a505c08442218442193c3308724844327542828143002a094400e8253049a008c8138ead22023abc86f81050d5a24744ee84530442424c1bf898b928e0d644c549dd849e43c4245848913b9275634a864f0cc2102c39389d5081e1db489d49ddab6e416cb0a832112e5275634a840b13dd1a5634a89d5124d1ab610889e48d2b0d5449e4505949e2b2c4ee89270a0a102c207894712a6115434a8af5252a240c356824f04a2529a57ac9dd124e141420794a512a51a560a184892c29141628295b9128114161268acb21a6093c87189dd124e19743278253075e0c74244893907ae14143eb92ab04ba1bb487e4505a70a0a0c87b869502964ef487d85051f552b2e52783e10286093c1298acb07ae120c244961512a52b2e52783e11596195c330873f0e62093c12986811206070499c936d12812b2e52788c507c2193c3308253049a2b241ff894708c238fa564c8c5080a254a527ca4f049a0bfe18182ff21b9293e32e864f0dd927d60ca81fe93df265c39189e093d710d41ea49e58906119492f49dd86aa27561b18960864b12241788339042211ac229837506ee0c9407580fd0055274614592b6939f468c3a691f893975a4452b49c9a51222224e2cf2b15250a361b884af0eba001c146853f074926e600c800f020d26de0d583e90e7211e4921495792ae08ca4d9c3712a611eee2ff80d72ca517462ff8173096212d43dd87b9105620c429885d10af926be193954e8347068cb0149a9825e4e5a4d3c48d025a08ea4d2c48d1275267e3b6863a933b12d488a499b896a44224cac7232a3926362e3912892f7119430194ab12f6089a4c4c60b093d260e23a840529fa487c13b497bad06249461549718c1e39424b6c4750a01) (ReplayFast.packedGroup 6 0x2400284a9094e23bc22c89310c2a1e5c3f08781112a1ed43e08dcf06ca0d6c10f82350f32038a498c5fd13a524b6301846b243a2404113492b88ea24922bfc7230afd24a60b481751be2266231ec7430c79249625484a51249249e9c894fc924b1cd4a7e8611272124862eb95da923b17f44f142718946129c75d85ff04e1163625484a50e6a163248ac4a3094e1c1c29747eb880a09da3e3c7eb0a61174e10684a9094e174c3e382328b13162494288932cdd000e0019114922702241fd81e88b07118498245818b02172c2c14307860e0e52488cf2b1549243e1998a488653122414583350652111c1f08e98921b24348e584e723c5243627584e923752316917922b11890bbe12482fd05dd242e24494ea8b13172c2e487350b110a961f783f307d22ba204dc2a501351446024851127351a4e24189392ada0a2c22387312a2a0cd200bc6210a4218142848693088a10f411f8017044d1a4e10886930be124262fb886a920f2714692490588d608a2481c43f24c50dde1bb8903156605e4583490382e205d45cb437796de2bac0b98d22859b054c021806f2632093c407428186420194140428d859a0dda00ac0150519240600a892491ff005449648fd802a269247bc015127523b600a897a895f005425743c3802a0f0a074c01501d1005e00a8016910b005444248d3802a3c1a464c0151225219e00a890e90c3005448447cb802a241a18dc01506351bfe00a89048deb005437f4663802a1bd2330c0151201193e00a88fe8a13005447e4133802a04ca1bfc01511ed0aee00a88ec849f00544334237802a198a015c0150055073e0349386820b088c1128435004f175411f4015820a00540138353138105363e58330802b00540e78105029a009c4e083411309073e082802705f608da00ac93d039e093c1bf801508161422127c105049e2704490899708aa0fe4a8486150652200c9e38985245e1bdc8778974839f073c082c2bb0209073e0e789c08c7b1ce442042bb85f6009a0c7c4690c7903e607c86050c4204bc48f40238576438200ec8611dce452415a9166802b193c00a801d0cc2008c392891d031d22b6915922f0c2a22b411946578e6e2102284c6570cc21d04284884091731cd442048b583324dc21bfc46906fd22b6a868942914f3eec15690f487a74a241e9468385e21a0a451c2e7008e0b82421c063018a4efa219c433047d2106893839d22790dd61ba955e907f153c19b45c588221d0a05ec23d0476175405e453f8026003c0ea4377808e511a192c6390a261712146c21511da59aa07dc4892b2a0bc419982930a7e0c9494b83770dee1b9407d966b08a6118c14694c1102e561441f8acf18b6260c634483f96722d0423a827f253d1d7eac9928710910a3617886e50ebe2f0c244959505e20ccc1498377252e0a343728c4327d654223afc4892b2a0bc4199829306ee14fc07d966b08a6118c3728c5a81f71224aca82f106660a4c1bb853f11da0854229846301f603441929297051a1bdc3728c5b0ebe2f0ca608c63168a31b42ff964a8ebf316c6318c43168a11cc396c3f911f114fe3b0875f09124a5c17883330eba234c374843d117a12243ae8761252e0bc4199853f2b2a0a34372872d18850dde244843706ea0ddc4768968851b119c146482987f2176a184c00706111e1623c8840896317f4258472d919220a20abc03f02ad078616481e08cef017c49443858cee59fa130c38504c10c6676583188d0712349d7463f8cf218fa1cac00707291a0620c8ebe8cbb253c316427f8bea3192128c37503664ce20e8c3e904fd027e21a8778804f074432e809f004d093614490830642465a04fc9850d0622e41a889f0804f19740e889c1004e027c4bf88ad114d027e1a6834f1169009e1268251067e027c23380268cbb19744e081d1050e1a02341c463013d19760e8865d049a094419f81ce8cbb22e41b289f086ff1064af6433f88d620fa0e8c10512a60744493872d068e228c4a0810512a6249c0a695d11206093c20183299086257213fc36d0f09074632e864f049e0054128801d03a253fcb0890e306fe09fc27180b925ae43fc1918941029a0cd4244868283a30944194894d03a2228c19f84718912573a19fc329129a102c4a3810512a60cfc32e894108e21244401922f245619144af9587120623164d7897486530ca408283af083e231408289532c2a25041d78657049e198434187410e6e43cc190812f20b923161d7810512a6195c00a8251003a198401186830e821cdc2468eb11222073a194c10512a6104c20c894d067e251c462810512a65124401922b245e0db4237865d12160ca44a0490b849e053448548c5820a08da1bfc6570cc20dfc45181d10e82440c4a6465d820a254c1f083ef0cba253446281d106fe228a32ec405020a254a04fc65d0c9e09441268311013e5912461d0ef1185242e365890291f317fcb2942bb85460aec8c843298e6e0ca2473d52110051e2e3c5897091ab1834abd4681890a1a02461d04d06464162456c36506a225ca423c45d0bc91cb649a835f06aa254a393c08b1f7510b60fa8422874b07c40fe85ac84a71be47444027932e009c00a819511f227bc32786610e5a56f44f0418f8c9e00540138661049a063c71841cf839e2354202847511f21c9c4f041cf93c2193c3308725108e)) (q (ReplayFast.packedGroup 6 0x51543db884d093d16061b8840b1d3114c63a1865689eb1b0c2a044ef8bfe120447c88e12c8d13563e0889112864fc439881990f4d12a61e194e889431284a2444a78d0e1302002c5810c1a00142fc84a9094e563c7bf44a588b206ac30989568947121c30f853109a910ae0558df9014600aa121c61f06fe090a07fc0ed01fe00aa123c4dd2bb5032606482011d72010c01540e3830e3384aa383c3037e02741004017826a005a04fc18b0a11001604f89e9048e00142c0860d01c6248c2c684ee81c7128c252861f090e174c26a823f02d2278c48080e325063a4474e84f51d2d001600285810c1a091c4e188d70c7a276c2fb842a8c7b18344f18605125218f2215c4050855001604f8581000a27a44f185f509de248c4fb89c2800b1604247860d000a12a425389e30bea501c3b78eb28c7b128c25487968bfb13749eb45d38c3e128c25284d5090e5a3c064823f110a013c884859b220d16362fa89e289eb13d49674531920208fa277c4a9094e08343079406885f15d40e281832295091e00288f509de001447a860d0952129c217809f11e6001447a88d92b0e562c474409f813e14c446c82470b1a4d044744531813e14c4116863c8a63027c00288f509df17d4478409f89de027c298458d8c2212a4252858c8a63001425184a91176276c4f6860b0bee14c40b4875313c514c600289ed0bee182c25184a70ba6189c42688270a6203644b3846b0445174e00289ed0bee182c25184a701a217f22bec1b3037a0f0a04fc24709de174c002809f2bbe27b204fc005094612a4252809f02d206140bf892313da278c410857d135a20b441b873b2bad02f63f080bc813f248c04f80f101ca1f1a04fc09f04451f1e18d89a88ba713bc2c085d30bea17dc4e944ef89de54dc3e347e1824e1f82410d5850de61f86090802a8f8f24ac4e144ef848e13bc49188bb0206259c3e3835913851f1e71384870cc11e6624681330475038e25184a9094e17d407147978bea1d4eb3d857c8de7049c0e4442f841a501a215c4a9094e18a4217884b08561f82217c4a9094e176c21794068bfb18943798530848f278c1238581800a27b2123c2470b0a1602123c5f5048d160600284a3094a3a7474b96571d2113b6243802727cd00260ba8824800b13b400280090ea617f447d89e911da16023a9c00913d2091c21789248c7b23642e9c20d048d163623d873b124d001600489df000a13bc48b4581924613be2408924800b13bc002858100125a0c476819911e616349428893252a3d544714005800a26d22c0c0090c22185447988ed123513be00289b50b0213ba2c4c6bb0ea513be277820b094a248c2c482468b0313bc10c820b2d0606642c0855b1151160625484a70c2220e42c644ef8012277a123c4a9094a129c30887352791002627680090e8e13ba004c247001216dc31e87990c7a13b412385810bfe00242db88cf122e05c44c886150902174c0d09223134518f64f182470b0217fc25184a90afa20b449182470b0217fc10584a9094e18f2277c2470b0217fc10584ef001216dc25184a9094e22cc44d879702e6227c2be863d10591606277858111751e5e00484ef1166091c2db889b02e6086427684a3094a5a0cac3859b0b3a0714455873723724c0485345818b02156c4e94581848e13b448e820b0952129c3e3882d0fc218543a38922848f13bc2c082470ac62272123c4ef09da128c25484a70c0652b49f380d102d2158c45985fb0a62091c2be458191f613b427789db2a6e22ea277c58113b6278c27684a3095217ec27788330afa05a4a6387c711f513be47584ed001216dc25184a7104620ac277853101a2035ca5688be8b03278c2c087970f8f17f400485b7094612a42be879982e6235a2c0c8fb09da18049f3816911da00242db855f094612a43cb857d0b02172449189cd11ae1c8c2778999104248bc91192d313591e5e00485b70abe20cc41189cd09de235a276c005138500262768005137a13b4002855f001226c2276c4ed08ca157c3cc852709461e5c88444ed8ac6157c3cc852711d622a447d88bb0f8e13b430a88de91d7157c4e647c7894612a4253820b01ae1f1a3ccc8eb0f3113b625184a503b613b2475c55b0abe271c004c6bb0946129400448df91ae27dc49148a991f617fc4ed4005800a156c4ed48258e461602409c37f27591ff614385f08f33156c4eb4797a59e5204b3b478188d64874075822701fa23f2002c00513e513b60458fb1221213b488b47058e464492277c4a3094a13ba31ec6150fc114be1d7863c89ef1d0c420427189861304007965081c71ff42be4009a212447c27b9116800b002429380050a4e123c3b686190abe27342b188bb01c6235c045827089db012403a80b884e3128c252911d222a3eec2a6881315aa387a071c6030abe128cab491150c76266495688df259e4d22005c17f0f95002600488fb01c6002c2fd89e281c7248c00488fb104a48ac0718967252a0d044c340e38c0611ac90e80eb044e03f447e88f7130e122c76c89ac8017128c253852f0a621b8c068921d12cd002613880090ac6227a004c2710ac64a541a788a8800b001430a820d0abe128c25484a5094e002447588f10bf61e5c3f0889510422094aa7852f0e0a13b2004c5ff041a12a425387970fc2225441289152a9d0016239820d0016) (q (ReplayFast.packedGroup 6 0x164311876f0062040c54286e92b061834314884b245e48ac51989432a9e4fc439886f7033208c404f840d0db20dc41ed8177115e4f5a374c6230ede26321ccc03100b208440818398874b175ca1a43998c461dbc54282311dca0e64925809e87332a1411888170c1a18a4519884b245648bc374873109b24fc4aa78199074908c6ac58a8280b3016408886230ede00c4118809e85635a1c54e40598c461dbc4c684d900b20092118c03102062a1449a80fc80b304440188103150a016448b80fd8c1a18a4425922f12ea28ca02cc0592ca90096311802480b3188c3b7803100b2027e394890480b304440188103150a027c11880fd01d6138c311876f08d61614158822700b2175c2ea9370846300c40cc890d04610166374805912990ac64808861223a430403780791f7643d4350885d0562207c88287950732222c870409f813e1ca4311876f0062241697b913a813f11ac111803102062a1408889050bae175404f894d0e6216cc0cc8231846228ca4a6c60d0c52212ca6a84810a6e28aa04fc183013d1ba629b829d14b91b9e37486e7046d24f649e802a928f17d454e4941a8de509c28d493b88ea11fcb2f490d81d624ea3c6c90d0f1924f646d8522927703f41bf49398bb2033a0eac93903aa177a49cc5b30e6214da494c5df2bb5248e07585029237070436c48f18832098c051957090a71154a6845fd90ae2024a3b4503837e24a20eac6f72c9504ce07588f0806300c408181330bfa0754aef92b10902183c31195790c52587c94f96030222212c39886f703324f5c9b4850283ab040c0ea85f50bee34ac58695090fca0d344018d551cea33d238ed3690b6517f609980310902188c08195d92c3e4a7cb0189490e621bdc0cc811127ae4da401241d58902188c3d2886b2c3e4a7cb01894910961cc437b8199022218749eb9369130104ce01881330206577c240871c8267237c23580310c1e040c09981d50be617d42fb8905044e34ac075817f08aa0fe4a84802b278e200c0df86f7245e48ac4ba894302221cc42fe43a58dee4f5a0eac03102661204311876f0e5244ec30e81d52af2587c94f960302221cc437b819927ae163c39886ad074a56820eac8df03aa140e30e860f1302140c2eb857509ba248a0eac84b10d504ce08195d911be1204311876f026625c44ba93f119da04440cc82f103aa44a4b0f929f0e621bdc9eb84dd0b1e00ac0bf8167087e4a5a3d2c46b0bae15d4482822701fa064a0d6c0752b4d04ce917884b121235ca018c031180a0d9460c4031826600c40d6891b2b0e188c20f876f1bee2bc20d6c1332b0e00c4311837d083e1dbc88283f707c62bea099c0312b0e246c311876f083e04ca0bdd58b1a9504ce394885280b3187c2469233047e07140994031922e237c0ed81030432188c2c2893917de061c67095470ede4254075802b00b206fc8608159035a1eac3d2817b006200f401f8fbb21c2445405292ac9273040c6029509100e2004b438909181524d608195df2b0211b4ac181bb0c3e237c21792472a8e175c075802b00f64dc4b0f4933837e53ca498c5b90ad924ae26e85ae925306d401549278e46547c39b83e92999249646d8452924700ac07589048e3b187430688df248e3384aa385d701d600ac0df84dd0e3a16ca48ec311062a19e4a5a491b885e4ac437f850903960dfc46d81d4922f237c48ad581087e560c0dd81350f96002caaf48539a96183448a951f10a6346a48ad3431e6505de235817691fb120ca5d465f8cbe233247dc4850ec523de00d800f032523d6964891291e71c8c3ad48f181fa00aa44dd29519cd1eb624f8da4801b06bc3d6800c910b05d40f241398e4605d46ef407d80fa04e23e0caa10f8233041ae8dae8f831f0444284632816226a1cdd355073523be39b8d4491d71cdc6b0479986da0fa454f45e18e6e3122219c48d05e211ac46f84330f3204cc18d85e1246510ce0d8817f0865235646a957e843f117410f48e98c1e15023c5c60f0bee1e2a471c5f71195238603881d8904b1d0c412884091bf11acab9471d8e621c7246cc0ff2505235e07585d70f960c6c0b348cf8e2e17c245fc76b252122ee39b8c948c2718847138605002e4e5c309891e904b1cdc7374821830a03f4b4747c18e0a156c58c8aa1104235f44128c1506b20d341af8cc11a0a31a4ad587c0904b2c6455088211afa367c3828359069a3304682877711762eba410cb19154222fc60a88251b5e0d8c41087c0917f2a842438daf06ba33042318363092e31a4207889a8a6314c457b47818eba4aea3bbc6030f010bbe3bb87c8800b00141774843800a210a006c00500191dde002877690b3001442c48bb9d761fae3db88050fd50406080864e8ba3035c2e848b3a9024b3c97348aba22a20e631c91088e0b2a8438288391af9075629292d0827304e492581d4915310546f7489fa446562c6ab489d9a6e564c5d64705913a34e43948da70b821c1244ed223113714c46b148859afa2a8441cc3651b5d193632681472af120ce232959a905b562c5fb482baaae212c4844825982a341478a8dae90434f8463447c7a8ba212a3e0c7e51ac51e5eaaa829700fa4f923a9c6bd2a960ff4aa646c3a4563b82013d2b1248e551c0c385d701d60c6c013843f02ce1f2a31ec483081e1d8a309c0ed0635174e20285da8b1b) (ReplayFast.packedGroup 6 0x76012805d01820754a5f801d2272118c24e8483090e11b477b90f506460c1c088963b10d62524425952117a90c1e82f8147029240a47dd851903e207f449441d5804a0174231849d090e120caef853b2cba075217ac9310b5d0a26528868f064625da0f0cfbb056a43d200ec553003902de35084d6803b017401280c1016e009400e841b154502de012846300ba0074862801d00ba00949b9926b016e153441e80c0816f4cdc00e86230a9a15b42dc851b0992013c7bb401d80ba009423181e101820bd477e8421003a4ffc1d592e4803b078417a801d016e02fc28a854d00ba00940608289008e50744b2428980ba0094231896e803b017401288fd1eee0bd402e802503c203044cb86f708420074183846d18a24a7a00ec2f500ba07842e68f7701a2314400e862d130a212c426922b0f6e25fc258828916690bd602e802508c603041ba86a305b21c0c17a8e2086eb02540f0899913720344012805d08c619c4a4e80c1132e1d8444588f5009a4dcc1bd8c5106e9222e021888a9333009402e80c11eee118c16b896fa64a0c420f0c02500ba5004231933712de0784972496f804a017447e899926e6009402e940124d617344b780bf1ec2136428a85ae92df50040d3896e9333009402e940108c60786a4e86f72bbe0784b2e853a932f000413389938dc2397a4c8c72318210e265628bef18220ffc0ba872307110e561ca8310931743a488b940f2245144e28a8513034d261e59f879d18792616ac58c46930719e4a2d4981888e059c46d497f959a2334563497b8c9649b24b7c27f12cd25a662f83511861259e61c965d178525969ba85ae926b1ca436949318ae61d02495c26301ea494a1bac62d1096213491787b7121a562c10f8968838f071c1ba47db85ce1f6c16f492582924142486d58b1a2923d6171968d253922b682d81491f71222e16b931e9063001c2f8481f8c3a08fc0e285088a7714ec57247b3a23e0abc8744795a98a0092373c75d0dce1d82341c5cf0d051e0e178846329ee49f20ebc1d71f611c6e323940486f7118c243823b038a0dec49242318bd608c22aac55513910e1613f932907090f2e1e591168dd308549534685a5264cac2d7466d93724922313c5f716210a2623f82888b9b4a4caaa9503052e5584779453b8c5a212c9178bdf0c1e4b4c66f428985124a7a283cff3029241f2267c5470be110061558fd2870b2edc4658bc080ef4cbc03b892a84c30c5c342831083c3577c0f042318bd21c6c22941e18f662fea067c02b0266033a0ead5df01fb232c60c406b86da05c4adf405982ea23d43134031911644ba012c0fd00b20094018961b282209843118ee51d6a562c9258a7880b303f41789411004a098401892950c1a0164b0991290c52212c91785211d6a188c772861d180a15644ba95770b8e0444a3284dd19c214ec035893480b3098407e862300624a5477294111d6a492c012858518a2243443584e309b2212c426911d245e1edc2678819103e4aac3ca91290b721454289850704b601647dd912f222a108c0f093f081fb009401896131b06232c676405997fe2ca455f878317f90096a088261004a3adc75a924b00b101ae233924c80070bec8708311070a000a012c02500621734b0d826108ce1874290805906e2561c30680fd0c52044442585590dd233842068a3308e655dc45684dd115e1a0449a405980621734b0d8230804b00943118931006209842e680252c36188ca08890d09c618749b4911d00d62064955825b00b2561c51084732af2580c088819903a9096e1be82fb0542098c870825b016619b488a850d225d01662119105080201644fc431989821a1c18c464d86ca0d341af8c368b9b188c4b28ee50b9a259c2fc864d08b209843b98eb524963044418836528922fe2418c80710025a1a2e6c96512ce17e4326845904c2119c4b7834d17b251241af8bd5176e0dc4205826319a20e8c38f816924361ee43db8831109a377c2e6849e92f30dfcaaf4973aa3e35724b7c9670bf258aa4b2d29512ce1164ac3847512ca215c404849106ca0d341f78cdc92d71a9c2d749678062259442582610c463b9491589670ee63ad492596132cd1259e4b38bb283c307848824969964e25c45ae4967919a2da24b2c0312c2621aa4b0cbff17c25154594495f8bf217d45c6488b89ca44723edc67f0d911ab61a68d0089a3064408c9094899f134498584cf00ce43d434c905f292e44e2130c261006258c43db8a1f153a515453b453d942a5154536426184c200c4012888b2822584c394913b073214dc394913b0b7214f488e86ad03ea07ec0fe8365218242547dd896109d2023489787db0da20b4c87a453d8e5244ec75a8521050e1654356853d12be40a24b0cd270e46362a4afc1fd2b49222e13086230ee6222a4aac4e923ed254e21a9422929b08549c7490d8c4615b2130c6e90ab2188c37480250ee600c417d84e30322425426c911d00d620641308cda80d7161426784d10d3a01ac4864261a5164aac6538261222a51f4870493d883e0a9476e4935927a03bc01541198232286c501817114e5245e20295d487d711ac11342a5854a0faa42ec39924050a96152885c921b21042ce90c0911724c4894485d880a0fe457343eb854a2bcc1ff8d0c87334d0c690409f88ea212c72d885680b30fac4ff40318732)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67e178833e800724240cf884d0fde046c00181d50bee08ac306847511fa2f4a115c489042211ac17880f7067e497412a80070612492c1b58388833f046c1c58c048247048c094802a823717dc30786290006046c307884b245e4b4c6b3838b03aa067c1ad825b080a0d8460f922b245e188caa788b50d9608ac3b9870926d20b4c8fb425b8c1e212c91792d31ace17dc42b880903aa0bc407b84730a02252c1b09253189d08ae31188b50ee64da48d4419f8716046c307884b245e4b4c6a5411b91d207541c580031096188c91589430e62553c37b922f27e206644ba81110d961224a2e82930516555cac68425087221840e383c30456175c2ea871d0749000e1c58003023619c4248411b80060e2c24881d500060e2c31181430ee623a4425922f2456046c42b8809109a1edc18e87c707c2102c0cf825b12ba115c5ab83611665096e5a68b3906ae2e420cfc97d04ee25443ca8c9e82370fec07040038716075423880030c461dcc49e91290b8e046c21183f12209046e0a1831d04b61f243cf811d0262417a001c2f10c46050c2fb831d0ee624f423388e91096213491788270006108c14691048007119c1be82fb0bee0a8413192530626034437080030f921f343cf87e706ce4864abc8533033e147c08d428d909648ac91782f112ea2514365811101a20c440aa91290a2a0a32238c1d50716188c77287731d6a492c07082f108e112462fb860d092255ec2028bc88ce3183c2fb862b109a1edc3f28671080a1cba4a2c84b109a48bc9f787b727e2077c10d840516f91cbe30785f72cf218a442688570f6e202433882772c82115c5a544918c1a17dc314884d10ae1edc4048bc908ea124432d845716450fee14586ca81c3109488280e107f61cba1c5c1d5090a0e2c02e92908f870bc43e146ab81ee0e5225cc60f0d550e2e0ea838b166212e4415c5f70eb7562c5fd44b98c1a26d44ad8bee8717251430781d5090a20ac474884b109a2144427922f10461ec43c492d30716359c45a856109962e0cacc8b7e871748ac4a18731245e4fc40cf8199105e1fbc178814327c251743d383e107161d6c25c8357166d12e641783570ac2261c25c8b3a8eb72ccc5a486bd0eb61c8c5a9438b85e22d5c5bc838b175125164a281d4929759e468a49458c1e12140a185f7063a23a4425884d245e48acaab87b725a64fc44a182f119f625f40cc8731128a1e9c4a58795192525160a189450f2a32124dac409261d20f63718bb28f87119407b833f266a5a3a32fc47f0f8507560ea8cfd136a197c41e49b583aa11fcb428da293632f944ad8b2a83ab26c44da81d506ba342a0eac9b103aa29a24dac9b103aa007463e49b183aa00742fb88cb154e26be1a18cc6935b562c64d49abab162f1a4d2c0d92c2d07562b081d489b3136445a49a393262da24ccd58b17a9265e5918bc50f3a2aea4c9cae50f3a334a4c6c08305752616562897f97de1e7459849778dc62b6a4b7c6e317a522d6915922f0c3a55dc9f889430bce22d24b3cbd112fa2cba44cc89901ae03645a348999132283a4b2c457196918260ef8608819f236c0674555842a4ba2252c479094912a600984a8859b0b349af400b830a002a012c0250aa914ee1a6853a804b050c012406b88ba01aa0bbc41902ed160e241858292af19e4937452f8b0a14ba45bc01d0f811b9617886e48ce7122445b41578ce6055a49cc143132d0e569f182f1090a59ac2318394870718741c1493188e6255a0bec7611bfd00f601e817c818f076c06344af88ce12ba48fc689165523f622b85d291eb11645d1488b8bf211642ed483d8bee17d46cc47b38bf217dc5b044b9896a00221c5c45b07fe1c8c0ba80090eae1d6c1c581e92a96010425c84b50d2251a23d2caff25a635023cac60f0bee18ac42687b7109648bc25892fb01ba109c4a482330336210a381ca690dcf0d6463e468f81be2932338d66116f910be22b944886ff05cc68d418b8576494a05ec61f085e02f407880e50fc20dfc11e40bd8c3e10bc0c580bd06fe1f84289418b88d2062c11145558a7633ac1ae8c728a770d441a18ca28a3335c41ae8c9c8a2748cc2208939123d00961b28dbb06b231ea00ec025003a134602e94ec848f121417882472bb6155497a44c98002264cb35449b94121f9454144018d4e16a207ac04701e90f1e44191f281eb011407a92e0803b007429d84c9004a118c1e3805d218a007452384010b7244a2200c6d1225e1af428c42c3858645cc1568fd685870b0c20043c780ba132400e802508c6144c2e6848309360f1c20487a509a10f1e2e6861d115e4f541e385b28a77586c0818a848a27132400e86230a7619c428985c68ce343a43d982ad0da2145c7d8453b948617d452288cb146d132602e8025297e009402e84c9003a19c42684519ab162a02264c02508c60174a4e9401003a251c30686292b1628cc42588c514b50eae2319506872f2a9caa88a32870b4ab41cb8312803b009402e94ed00390dee16382ad23210a5617882950dce05121bad3771961007600e855906f61b441ba802508c6017405f90c505f2007408194c521ea44bc15783aa86eb00742ac837b0a320094231805d06ea4314aaa811109921b440d383848a330174ad144c980ba1e521d5d61312cd0dee012805d297e0dd600e83078ab2075602e86231319) (ReplayFast.packedGroup 6 0xf342e5961e8387577c0e143cd925e06941e641c3838601f408d82cf1b3d079e4499285249d070e30481c300fa046c0f38d730236488c21241e7913e35ba0e1c07d1a62046c03e8d9f2bfe212c915892f1ab601f408d8d9f0346303caff884f0f62212c91583ff1eaa35cc0f38cfd038618f454b808918c51826628860900fa046c33882cf173d19c6344860998a201f430486710d2635ca17bc2f700551a4eaff884b245624bc7aa8d5b136a33f2338d5ff109a1edc5d18cfb1a61182608d807d1b3d178e0b88e128ba71f1444a87688b7f1bdc4854533869e0d34553451f97a20d4c5e04515804a299a276c11b080f188c35b43fb85ee0a321d3c44708720e9a03ec07d0236123c11d42cf8e6a14da0c9c455032501f608d807d0477188c238407d80fa0b3c11d43cd8e765492167c11b0f820b3c1e683fb252a101a0f3c1e703d1101e2fb860d0c52212c915892f080e31f41aa8c390c7a337a203c5f707110fee1e6811b0f8217dc0d186230de230644b7876b0b8247ea1e6c3cd252a0f34167811b0f821094243876307c217dc30687c10c52213c3d8884b245618f47aa8c390112101c0f3c1e702d2066427643cd82361f042fb860d0c52212c91581a30c461dac7aa94ed17bd0b3e08d87c10bee183431481a314664a54425922b079908ee03e82cf0236109411d82cf24464a5430685f70c4a212c91583fb1eaa264a1fdc60d0c4a212c9158f5516d10f367aa8a68859f046c3e0423b82361f042fb860d0c52212c915892f109a1edc0d1823b07f628a406b84b117e908ee911898480fb17dc08d860d00fa08ec1e685150a3e1894425922b119a24bc167451f91c6226a28acd671af624bc39d81a511264a149278d76879b18342fb83cd034618945f892af10950f3660096791a8908ee03e811b287217dc11d83cd034630121e6c60d0bee3004240965b0a82232c4a4929f0e62212c67381110dee48bc73a93f119420664a41835718a908ee60181a31af501f603e87470475070e09681c28477183408d823b079a1504425922f084a17dc465860d0236188c4198cd925a62f6a1e6c5f71ace11ec1e684f58e76587a1e6c5f72cf2304a11dc623090622fa03ec07d04761d1c30585f70c52212c915892f2872352446682cfa52a335203ec23b042617dc08d860d079a35ec5c784f50c56232c650884d19ce1edc246812d059e269c1788cfb0bc60ccc03e8d1c879b1d1c11dc11b0c1a17dc1e681a3047630121e6c60d0bee14541e68d7b180213d42a088cb1942212c673922f1cea4b4c6a245158c1a14542fb882d0bee18a4425922b090259e44a4954f1ac22e1408886f7119613d466c93271929145630685f70c52212c42687b7182a48ac91784830c464fc44a181990e621e9c44e88cd1346555c21c959a847717dc312884b245624bc0d18bfb244625fa0e1c48b246608ec2ea81c28a0304b49d289a683871bcc0e183c3110e05540228224892316fc89444718ede1ada212c74311710fee0d1892f164d0f365c78b29034712040d143898e6a0a7208dc00302362c420cfc5f50bb5046e1fd811b0006067a0eac45708aa320a0cfc01d033d046e0ea832b023508ae47394488237000c08d8d5b0fca303a08dc3fb0712000c08d819f92ca57740c9411b8336188c3ba81d509120844178846b01ee067c115811b062e001c73086db24961c5493895a9079a05146e9879a87f7066c0018d72871310941c4800307f6286400e835916a10fee0018389084a07541fd9295003a28b41ac8bca884b066c1c4801d000607545438c9d171617e4aba87b7109a4a542128bfc87f711642fc860f08e618a42ed86092c050e26628838903aa04b440b800303360fec3448ba287f7562c6a043898336000c1c484810336188c3b9860d03aa000c62884251096215c1fd922f2456202411a823312861d9c08881990e621bdca4180e1286e0f846b9827717451096307862887f7215c404884b245e066c001860f0f4a23d4202895c8713247c5fe419b8336000c588419b83aa4a540018c0f0336188c1c4862c833707542428623117e0754001860d03362cac4d885f9244610920cdc143063a12041fd87e50c5a2e044d0884d0bf21edc3c89603129211c4b32819b0a290fee0a1831d27c218b4425884d245e51741fd87b727e225d4204819b092214045b8898f190617e4b32851581b6210a280c79d16a20d5c59e449197421e746974471ab163242212d58b17e50fee30689b51cea26c21f3c3e71109000e0ea929500050e2e20786928327183423a85d28007064c0018ac4832723a442581930c461dcc31188b526d244a20c9c00303250e261c4884a832723a442581d5090a555c178860f0c4622fc56d85f70c562134b078ab8800724241fd838b000600740c943fb87f612441ae849103aa000c00e884d0f6e0e2c1fd847108ca17dc31189ab084a103c3b593f689230754001801d109a1edc1c583fb08e217dc5e8958b06aa2fe431e8bc088e3259c238942d06ba265a238c42512fa0d54590442586c62ed21fdc38b000628ca1c5c0031096188c1c4c4d90ad90c26915922f27e21b2c0cc8ea8832728cc602835917a500860108192851b12249824261a6d222d212dca0b01be288a08dc46b01ee497411586ea8007000c08d882a84ab359c1ad8bc6845711ac17880f704c1)) (q (ReplayFast.packedGroup 6 0xa769a0882483734cec676412183721d1c09041b9804e048466981b90393070c57241b98c4606e43828ae5079a337c0e48b690bf2212441d884d084e1edc97d8d028393072433141b988c200742518a6916d2204463e4121804e059c676402782421d1c01381671a41048609088b709da00749a08424824304840138a76824313b4013812113ee0a743e081b916f50a76311887e824f035c06a8c82824313b401381670c1a18840908d190bee48fcac58d0c8243184c63f957d16d902f65bd957d1919005e31084651016005c9a9402782ce02f401387470242542c13b860d08fe1d9444a8801024e257c31242778e6a23ba013c0bd02ce009c14e89f704ed0a7601385f908fe0a7400e8860853b183401385f90a7633840dd95810dfe10fc21a829c804f4cec5c98027030e37c42ea923f0d021b9e21287c08d0311a4ac08915087e0a763408a48817b059c14e84ed0e8e02f40e1818f172513b614e816709d914ee37387c089db13b454786f3003a14ea379c7c12c520e22373d5891ea9066e251819a8393121c20495f5039113b6311876b280212f6316884b245623345d944a38c0a4f9c2518228853b0a740b384bd03861d1c58244bd8aba0a7625e85f908fe13b494f829d0df21cd445b8cbe89db11fc30685f90c5255f494f884d0df21edc54d877b140d12f600e85f90952232c4088cc6895311fcb428aa684ef1f040dcc5f90711059e0b382770dce06e425486e7037209dc0b385f92a16535c6668cc90e7614da254c1b716b509de37381b902ce09da0dcc1670dce15740dc41b7825e18843bc89a9086a06c40db83c30952144c3e54277869e0d041a38c8b04ee31020dccd3100fa2bc20b3c6e702ce15740dc84bd024e1ecc09381212b162d7225ec55d0236070c5708adf0c161cd444684fa837315740dc81212a1620920dcc11b038620b4570416782ce1b9a0c4c97d15b1059e27681210aba059c0938341024a2d44b108b4a82cf059c3a188410e6a0d0409288ba82cf12f40b3412189160dc4ac2840d03723d24379812082cf059cac081bb031210fc21a81af07c2196a44dc73511d5223644992852a6a26a2276c48f0c461dbc2ae84ec90570d041a78cc68e3b23346b3892f175912f623381672b0203cc13684bc85e70bcc29140bd957202f458a8b19287226a457d871d033220aa093d2472a8e03c407281268dcf1b9c299c53314d120b641688488dcf14cc37388b708ea1cd4b0f88858bea340a416c82d1095219e1ac8cba90c31f0441dd5ff295e212a416d22b09f520ae497883b1b89209e4978a7c902f17d458a47f9936e1fe4ad9480588ca5732164c76b14090afe3b8913a836706cca6942b5891239fa153c2a71f8e459415a91468553004c00781d8854f0a9c15482c11fa10a9e8c782a71fed0af61648805057a0afc7fa48059faa0b048d542c9a29a458c1648fc28fe7088c30347e1ab3e46ca3d5c0f31c011da63d587691a0e0d1c63547ab99d235fc1a58c568deb04c437a83368e67519445a436f8882111c20983d48637187428185b2847b1fcc4794167ab0633843f041278636175c2ea823f047a10fc09387e110ce059a0d7c1ff015e4eea0adc15b09021854b378765035e1ccc1b787aa832f120439a81968fdf10dc4f547a78ac21b423cfc65f112105be391817928aa49ecaa5400d82de0032121c52504850a3e14782f303011e7639a94cd1ea91e563a18d5f1081048609080af030207fa1d8c20d24561fec4a1873307611d26206879e824b049409780f3014e0552096c2f1025909de05782768d1b05fc34646c381ee11ac111817f11be2394346c1550afe04ac01541258ef226a422081b1036e0c6c15d812481bb083406e4277935204bc0d881b704e70aec0aa40dd88b211d413b880504e60372184c6c30611037630a84590bfe11d413b965312621a3440180dd02b248bc4218234831733840c5450185d21e7416f412d934e1d24246812d036206dc28082bb0f291e9604e802a8f3f0dc49c0418b85e2062a3cec6a92b691e560578154830306040c4802a831723c40c5476986c20d3c61a457f85e60492252c3ef0949092e2b8857e8493092412587fa8ecf53f444694948b1359bc39a88930f121622397c5fb13291c7657d873b16311c5655583f5155d174e2e98df28d6f3d5435b4701ab5e542236dcdf52a551b2e31d85490b2d1ade9f889751286056408b873700190e6e39b839a8d274b1c19e46898e021ad441f467195622c040bc8ae889df2c742778b1f0ce22b6c344835d14111a2658f8689068a2b92344c48529822b141ab8acf27c2489457d95c115e119c658f8563141219c4562929506a22b92338cb111412118c78a8ae5090a0bc478695570f6a4f8c3388af12a7e211c55c94ad298e04cc3748b150e521c8c7574671a85a0d8c56745e3a8aa2c52277c4ef163e2c742f18b1129f61bc44bb86098eda44d2277c4ef163e2c1458e836514120d6c56d86090d262b12304c34f15ca56ac30444ef8ce213bc3448b05163a1a4ea60834f15c91a262b18b1a89df13bc5884671963e178e5828365141113be56285e315f62c7c5828ab909de0d3c06880df15ca2b6c17892530c130d8456745e395f62c1455c8af10bfe0f8c34681791629172e2f18cfa88f711ec5b88175173911ee0b881731a550f36306847b0e76) (q (ReplayFast.packedGroup 6 0x542c0138255196e33fc1a08d7484ab082c12a842719260d0466b4427925e487c42943dfa52a009c1d9943917060f7ca858ba487bf24bc44b880910a60f7a1d9d295004e0ecc1f8d4550f6e2134b4343b38e8e4a542fa950b28720ecc5c78b6506822d5212ad295287233946a18255234d0f7e3a38b8c8767182c9508585245624bc38e8b5c87634d0453e879f104d0bf639183e90f39095664f865f1a8508de098815482cf212c915892f15f503963b594be801b4a54013400586fa003401380030c16039428080050c51039607880e51cca584a090c11515c50016425922b1eaa0012072c37d001a000c002847d1075038e234841905fa001c196405d88de2fea006c0f1001a0ec409081870cd208dc247805d252a188c3ba86f1226a59c40718c1501ca0fc40b383610a3d03960908419220a578c217825481c7038c07285b908321b44897870b0a3d0ec694a805d046e2f4c1b8c35914650bf620c846906e237e41ef92ef1d8200aa11bc05d252a03c4aa18c0482431034090405d801a03c402e860f01e20ad431489ad046e212a02ec05d05fa399404fc47308ae183c31485db013e195442542fd8c1e03c4b148629109648bc240961f27e21cc40cc86d902f5027e22b860f0c52027c1ad8d66856b17d465e423786e2103415a400da52a00345e9800d2c2603c45ac9543194a598c239860f0c52176c4258063813e0f84a2e8c9a801b4a540068b3108be082c0069613252a03c4aa18c0510d614dc32d84751096213439883530f6e2f0cb32867305fa2fec1d987fa801b584c006860f0c52215c404884b245e03c4aa18b9308ae55e490c8353022206645a2823728922e22006d61301e2550c031800d1af1018e3078629109a1edcb32845f109648bc1be80f103b611ccabc888b24320bf4031922b29fa0ec2006c0f12a86183c314884d0f6e212c915922f03b626fc240958b27e225d4a7e800c87f74fc4421897483572694b008bca82cf182c0b381ab188a1e1462941ab8c1609fc23996030bb606ac1fd416797762ef45da8bb908de059a1fdc457183d0f7e10b83fa878724bc6ae439786b60d5c51e4307a53e587c4a483df2c0508ee3f28d5c81e30c1c08d80f104750e2617a85308313046c2ea8189156903c61be80f100bb1214230805d09390deea21884c86d70d6461442f786f64af217ac58508490bb617b92f4843b117c2fc821c846f102ca3f41c98d8a1b1c11b41b9aad62e0a0d7c2f50b55063e178846710d1056e0d590ca81e303c40018235004e2b142be80fd93122c52078c003046a009c9b585010711034e2fb883a80fb070c58c4003831e000c31180d32cea03c4293807c81e317542ae88b681a708d400180d311c636ba069c027046a063c00180f101fa367c08b80d3197e128c5aa40d3822e11f4307815b175a17e40d780d30f5906be2fc965d1541056e20b846102b617e4b2e8aa108be17e4307820d0df223343ff8e8911220dac0cc87b70d6606ba0adc117084d03f60138235031e000c07e80f0822f54dc3e040fd8baa03f42fc860f09462c5c3149679109606e46b040fd8f8254dc5d6834516a903c660980f111c63032078cc130f8254dc2518b2c8007063c07885270006105c31192c081e3063c0e4823501fa15746d1841701ca148a069c84d0f6e212c917845f2cca087406880d281cb33840c3954701ca03c41e18503013a07fa07ec18f01fa07240138235072e076c08b85f90bea586c78a8ba8822f198c00e847d0c1e083446585d92cba295424f82ed08be562c4a4960310961fec08b922b02b51766b2e8a1c872f0074311924728321764aa38e4928264dcc99b876b0e4a4a3a0e4c0fd039208d401383970a763c544a343978c1e5974314884b24560e5a331c01d0cc62a6c1a28a528cc7183c3df8e508c27029c3d245f39202081a07ec235004e140407e407d80fa2c622eac1c3161d15f6462884a8a7717d46d545018bea3042276d5f128a511c620c80af04c637bc31f8500884f2e942fa88ca831f08d42388427031e13b4291847d176617e427e45238aba314446544ed9b0608d45c984a38bf2232a238c027046a128c602418f89da11c40c7885503862c5c1a78b0289db13b46be834f1b5d13b641586230eea072467081872a8e038c07880e5078616e4281809d03fe3eec20c8c5b0da20b1c89744a3869e3062238c855031e046a213c7c1003a145211ac00519a50036031800c8467253caff40d382d2034a090c37108d2061caa3857d035d00160908027000a2f7c307947b19be547c44a8801093e340a069c41708c208cc11a8199022207fc0d7809d014e111c2918918800b0484013800501a633b46828473107617cc2fc924716d1034e5eb8bdb08ea20ec2fa8bd8800b04840ed80270b0a2f7c3078ced08e6034c5b485f908b2222c31495792c06212c42680630f6e486cb238159006e031494f80050761034e239860f19c2061c069954710aa221407280f1078631f4281809d08ae07fc1f085da81a70074381400d88be5994069821d006e00321e6c94f1091067e20681c10e7a0f6c35a85ae800b1b5c002416788ae067a090ccd3004e059c09041c98aba046a0dcc48306e2102473f416797be2b943f28cdf09060dc42048e7f003d0486090855d0391048628a8623003a11c2013c02702ce04840dc8ccb13ee) (ReplayFast.packedGroup 6 0x235c11342298c4206140bf800b0a12144a07fc0ff0451087eaf98c9c843b0d441ae83631835082e9a394b30449063e6a58d7909722c120c5c43707b105ee338837f02db05c40ba8b8c825b1ca42e0885c81f7182c24f85f50e464f4c56140f98aba00da062d43905e902f607c803680fb2ae41f88b14806f000c01b811b00f900de01b8003038611bc11940378006070c56280030236070ca1c83888007018c00186232a1e18340318003025a03ec2fc958b0c4a212c42b922b101205ec01b8e752cde250c4868d630e62063c0c58ce1061222d42c780e7063600aa01bc5f909e1000e00180632ce603ec2fc81db02861d1c01b80bd183100de30685f90902580c4a4958b0c5220ec425884d05e61edc01b82351196344a001c60d01f617e403186291096031410e8235118a000a062c5f90c1a18a442b88092a12360c2798cec806f48ac91785f90416117410f966d0492031401b816d09e9000e306862910ae2024425922b09fa542427d8003076113f660188cb17ad13d635b884289e3301427d8537182a1cc45f7891b0eb505ee031812d01f617e4a84817b1cea30120bdd50902f50f9620684ae81f703ec031846307ca239407b822310421a321f2c06301f659cc5c484f509e203ec03186230ed65314a5f83e489eb13d45b443e596622d1430783e489eb018c26880fb81f61b0c03140fb97262ecc27884f52c2603ec1a78b6881f7018c30784552af218ac088836110ae20244ae885307c203ec5c444f580c6049459844f1976613c427a85f709fa232c11a44fd8c1e150442585f700c639d4b3444f58aba2e8a278c063043a2cc2251c3ff11e5038e0c380e2833711940cd44a18c2255aa23ec6ab0f85063e079818e88df189c277442f846a333a1bdc1db01e10bce1be800281df03bc17940e781ce15fa0e1c1db038501662fa805885d710f445e421d825a009a106c8ff246e00aa086c9cf226502f630684f31331018e05e8cbd017a018c2fa810d103a26b2086c005191a0fc45ac40bd800a018c05e821d06f634d4307820d05d6207422d8d03021a3572175c45b090a20741758d5c86f702f40068c10843b02f40068c11043a183cabe8baa843b087405e8a9c856318740d740bd817a0014394862306f61c8c158437b800a0d7469e40bd843a018c05e85f52b162074541431b89ba0c6a158c76b227502f61bd85f500c62354158860f2cba189442580bd16d210bc208945c817b001405e437b843a00340028a1f08be28cc53b85f502f20dea22bcb251022289a1e2c08d0d7e13c2181c3c5060640aa1e2c3c522bd109e2f9820886f7183c1bd8628843b018c0028623043a54dc23295df0ed652fc8628805084e188c3b593992b16313a213c6230ed61bc400288c12269087603186230ed63c040028427043a183cb09842f0c520fc4425922b12e510be5d589271711109e03186230ed60034780800506e22fba1fdd58b16d50dc6608892717f50ac60068b30843b050c5bd821d1a7908f668a8f591a7108ae547835d1b05018e31180630561075639183fd0d8208f4aa541d18e460fa43fc406383a208ac031800503aa0dc42fb84730c1e00149a5882886e3001464641d583aa320c65785f506e10746115800d00c62f2c2fb800503a22f1215ac1c1248108ae1fd82b5000a08ac21385f708ae0dc2213c5f708e6183c22b83531886109cabc85db02220d041f083ef046a51fc68a44278332070449883ef1a2908ae006800517de115c1fc842718221ca43919101082608ac5fd442786a62f0a1fdc005001a018c60784572bbe34c41b8c4730c1e20a215ac005001a018c15a860d2bc218a442b8809059e54245f442b5abbe11cc1ad84fd013e342a031c0630c460ac63b980050732336a031c2b1001a018c1b8860f056a18aa1b8d6871799018e1b882b1001a212c9178bd312e2215c404884b000a4d2c63e806312b90dc6158855d001a288c529860f08e6127c00285fd14950ac61ac837108ae15741588857094220244ae83e11506251c1fd42ef807e0914177816a87f711cc27e886b0f8e29a21b8c55d001a0dc21f1c60d08ea176a1efd4551af10ec65f688cd04690ca6aa786f706510bf632287c0843b183c2fc86291196036e425922f27e221343db85f908be0874b3280db02b248bc106848104920fea0e8c4550c1a06e623a8828836f2ca4a2a8bfe820b2dbc537957f190101365478427150500360db800d252a009c026848713ee1f043109341047e06640e88d5c809b00340db8a9d001a4a54681804d069a327a026c3591af100360db800d000a188c94a802703721f044fb81bb0e521dbc48a8185020a01349a441b9a68206e212accfd05fa356a0dcc60d0bea1894425922b125e3d5466f41b7836e003600681b9076227dc12a860d07be55f464f43df86ca219a12ad295076227dc006825514c6294c1a08a88876306e4006825507621f049a088110a5e324a1d8d295004e06e4105800d04aa298c55083b114a506e6006825514362d4c94a834316c500360dc860d0b1a00320dcd34107be06e44fb962d16f906e631083df252a17d412a860d07c6121c11f86290332212c91588370f8224bc0dc43e38bea2df43e0893b09e90f7e310923f252a009c12a84750bea183422a848f0bb658d41f18a12876724bc5b54255a8720f7c94a83b30e8e)))) (q (q (ReplayFast.packedGroup 6 0x2abc3068b730bea18ac425922f16ea218c0138b24803f00240018b730016000c004860d0bea18ac425922b001a0ecc71682331649002607c80032c26002430686291096213491587b7003e021ca2a83c2803f000cb0996690013000cb09860d0c5221343db80092b26034c00196130c1a18a442687b70012515422e800b00c600a400f847507c64a7c1fa86f72b52319200fc0032c261834314884d0f6e0f7c004c0031756016445b80032c26027c03e860d0c52213c3c487b1109a20bc3db884b2456007c29380d3143e00245c940598006584c04f807d1756161404f80032c261834314884f0f6221343db884b106e48ac917800b0ae2034c50f8b9310c605d4254891300b20e2c7619228813f000cb09800b00c6027c22a847507c64a7c1fa86f72b52016204fc0630006002c3ea8b92810f22dc00680030bf218a442687b72b2659b4a2a81192afa2b5a004c17512261834001800b07fe128c3918009044207940f487570d220664043927707160d74599407d88ea1154001800b0a6e0f8c94f873107c20fdc2df871480b3000c5a2401f800631443068629109a1edc02c8645000631443068629109a1edc00f80598386000c00688b70311007e00f811b0849007e00f8029000631443068629109648ac01381c3000659bc184402980161f54031401f800631443068629109a1edc425922b0386002c25c84f11c5a59bc0db40179a2a18f46214003804e005c00181c306f6002c00f810317de34d464685f5013d007e00b800306f634845f78029003e34e200bc0030386157402c801708aa000c1fb81c30c0a0844005860d12da4f1c40386f71002127c03e8c11072604fc95180bd850e152a03ec2fd002d0166001860f002e0fdc22a895d100648ac23995e7022224c40cc848f06f6002c3118773278e54ac37b873103b603848829483083d005e0059295017a0dc403e80bd002e119430680030c46304402c8bc30ed6527205ec0170006070c0148117003f007c30e80030386148430288b5050e13744a688d880fb002c94a80170636251c00181c30c0a08442908287002e0c6c03e81170c3a17c42b7860d0c5221344178139153901f607d936b145d005e01380170286183400181c30c0a084431187712c52301475b862b0346212c89487330f81005e05e807d0006002c06280fd0c1a002c53c8a89002e127a062c0bd0006076c0c78c04817b01f4001837b001602f40ed80c481fb0cac6be40c58c461dcc062832b025903162e78aa0817b000c3118773017a000c2ae81c2817b076c1bd800b14562a2424085f501c20a2c183407d951e000c2c281c303b6188c3b885670921005e42787b12a660f9a001c01701fe01f41f88017018a000c005860d00fa2c14242814315b62bec22d80fd0f8202f456288170c560eec42540fd818a005c0b380fc818b005c06280ff963e0d9400140c5802e2c7c00b807d160a188c3b58465293a0ec203ec1030006050c08d80170c461dac203404da52a2af2013d2950015005e01384f3002d00de1088036802f005c23a800b00c610ccaf0883b001900de0c3840d065a001c14640178016018c21980171809009e279800d004e17dc2fa8f591aaa000c013800b00c656ac13f835f103a5764013c2330019005e26880628007005c00180f115e20c6c001860d102e2c1422a81b8802f28240058063086600345198481128e20ea006c063000622da005c0ff004e0034306895b001600dc5b4400d806e03fc00b804d0e8e22dc0068ae4809b00dc07f804d028622dc03e404d81f2013200bc0c5001703fc00581c3002e00dc0138885032633b2005c03701fe002c57240c5806e03fc2c2829d006e03fc0138aad04962b7a03ec00d15a20d6456e404d806e0e244fd40378c5a03fc01b81c3009a005c013884d0f6e564c25e404d8c5a212c91580ff004e00dc42b880912da23346c14037806e013407f807d004d00de07f80c500c64d0401b8143116e27dc21240c5806e0d3406240d38bc62ae2062cb05009a00dc0a18063116e03fc01386450286018c45b80ff004e2e4c1258d78806f013406280370aba282201bc47f006e046c0698aa0818b11fc001823500c50136026814301fe031405e87c108fe002c00b846f1075031607f804d069a002c58240bd93ee066a026c0ff0c4202f4026848726a608fc95a8135141206c4015882100c5013607f80bd009a22dc0068a08809b03fc01380c5009a4d0450444a996621d7c60a40ff81f203fa11ac4fd116d034e0e180d3140103fe07f8c1901fe14044658bde81ff147c685851f095213ec32e88b70f82183c442862b109a1edc11a8b69090222141b28ced08ca181494f86f712920444290861d06760a1c4a680fe846b018c11a95932afa2b4228fc4a91e2a14ecb2e84a88a27085c0a044a9895229a227ed61b107512a64a384a889f713ec27e811b0a26197467b4513823625643e044fd823604543c58f151b6e1cd46ce44fb8236197455044f588d604cc92e400b8016018a279c10300c513c6558884715fd046e08d801d00c512e629e8a8880bb11cc02e43f180c6001457843d9a4b221021d8cadb06ae2b3a1c4c8b700c50dfe3918d5c863754dc01b430995520fc456042f3a54a32ca124c0f113f908a635483da801709240bf800b04520064099424991be198421f846b0446) (ReplayFast.packedGroup 6 0x93e0018c5c8493000c67c42478006305a11ec0031b2508d60018d908467000c549422b800633ba111c003195108864bd926e8417000c5c3856314260d946b341ff87b244920f2c6e50aa656a20e8cfbb03ba42520e1c76d298e1daa0dec33d03470ddc846419b800636040cd855f1ad9066e602819b172606c454781a31ae6035c3b684e3205235e4a0a899c837326e463a419b800606c45478d81037211ac6c184e31e2a33b4178855b1ae606f40cd86391af20e144cd419b800635cc2718d811af212d40cd41bd800624fc6c041b9994a06c411541b78ab64b3a0d8c0030ac636020d1c0030ab636020cdc8ab282a40a20c9c34b068e2a320c7c18f1666036459e418f81aa035c61241898fb61b420c2c26308ce494c147832c82ef01d427041678836006c05181bf13e903ae0a18037001a10640bb81870f820dccaa388df01d604cc28180a303fd04f6090800a827302bc0a9946a825b12ac42041218ac6045c0018dad000618443d08da88237000c5d84117800634ea082c99117dd040e1e3871f108a220c8fa40ff8006571a07ec0030a0a317207cc0031a4a301c3808d4e81b7000c39487e0806f00dc410800d0f8211ac06d82f1090a557440e82310f0603ac2818247006e036ca76800d0f8216dc3b540db806e2084081800d0f82036c2db824f037e53cc2af84c30da21374a7080f91dde4dd4494806f01f73f640d38c6081f3207401b40f198ca1c8c62140db8006036c394959f2249038e23588db02660c42070c0030591036e00180db0e6200dc410800d0f8227dc2dc80e3103a1ca4acf956112f609e49f480e107c207f41538bbf09021854a9e40e1800620743b1885f08da2efc6258c3f0c2a0382071c0e5006d036e01b8821001a1f0423580e301b605fc07280f10266236c94083a503da53dca1240f181c60034a6f87c081c7000c01b87292b3e00343e085b90ed652fc00180550da244b206dc8df08d6089c11189230749033e0018aa480b306140bf80ce806f009c014c603001a1f0430b85b7133d009e00187292b3e0afa006c00d252a000c01495691e5600a4ab48037001a009c0718748806f000c014956908d200341788433006e3cac013c37d004e0162014c0290ab6003401480f108ca531c0bf8185295a557406d860301f2381c10593f30de22304621855f090a1b4405d82bd08220bb207cc00d005203c4a63817f030a036c2c2881d27c61d0c0fd81f701f2193c05440f98e524bdc07d920081e3036c07880fd01fe040c07c40ff81b629da07ec0db1a4103e61ac8c8c81e3036c07886f111821822078c0f901b600a4301800d0eee11ac113816901fa03fc2c2828701e208f207fcbe517ce2f8c23a84b50bf61d9a07ecd1917c2345c68d84b50bf612043b340fb8e7229aa07cc55f005103c630c84890c06084423582f1049e1e04229801b052604f42bc84cf1205036e06d800d00521194aae88ed103a03c460c8c1117862fec30887230d7a0ff43aa40f1acde224c3fb8789136e359c6278d5d0d7a0ff447940e187d254f206dc6451af21c8c3b68cda8053000c0148a7501a7000c468402980521614062c0030f2900a640e8028813f11d436d4029800619146c0400d801a00a4ab48cd3013e161401494d90849027e04f80292ad200340908bee813f00a4ab4800d14ed021e00189108053000c0068029085e018c5324029810e000c0144087801a000c488800314ea04845f5407d800636a2031c0031e5501660018a98809b000c6994027804e000c7958a310f0a29fa013c0031a221e145f5400d801a009c001800d005316149a08794804f536417a401f800617b200ec0031abd0036322800d003a181494181031c4e4f9c076816902fe00ac00f80271a16340c5ef8c7d0e4607443a9858919be30e467981bd0b7653ca013c02714660d4460c4027803a040c013801d02063c544d74027954e0d1452b401f80060074081948515490076006801d298e05a400f8d0317be546c67e401f801a0074a63816908fe007c607872f1821007e00f800d003a531c0b480271e2a36aa013c47f0e4654743ce85fb07fa095431e8c62803f003400e94c702d22a74519951b152d00760018aa51b620d44684400d801a040c28a400d86fa002c6b98d790abe35b445984b50eda1ca41cc91d08017000c6c0400980062812002d3411505000e0059295001203c40059543001a000c2fc801d000a0b3c2978bf0800b002400280f10016550c3118ee507c9007600480f1079a0032001c0031662002400280f10016550c0018623001a3d643b88e6b1711002607c801f0012000c014804d00b2009c0c8862308ae2f9c5e28291003a170202cc04d000600a40c8801f0bf21834314884b0012068c45b80592afa321464382910c46098202cc00900160c7406d8a4a809b00a400f85f90c1a00240058aef049255f41b28ad315d21e440264029803e17e43068629109648ac0048063001a24bc014846328163452014c009003e17e43068629109648ac006892f005221343db8003001638b41e68a2717da0d944b040299a1a29ac1b28d12803f00240018b7316f2007c5578029000600242fa800b00b22c942e783fa80b3000c00485f5142200745a4835916da18343158851104621343db884b001659e426c88b516d6041426593e1078a2cda014c0090006)) (q (ReplayFast.packedGroup 6 0xd3c06e413da17e3ed40ee909082731cd42f041318b2a57e2095d08d1f62077485d4129883a081a092c7eb25f9048e2b183cc824315a41fd411f80160d3c1ec41118ed609aa080c34b068a0a7207fc563047903e622c896281e732ec6558a550ba232ca074c61103ce54aa073c70d225d028642087350f81025e109851280f30a8c180825d0f9248e465880db06a252b4179405585aa229201cc96f181d008e5ab883d1741000624282150046015404b864f00021b8422682150426003c76880e70072154c025804f1cbe153ca9c855b0fea01e46e08e19060d025e02a8023042a10ec10981230252028401c9507009603a43fa807907f5015602a8129029e00e203cce411b8207747344055842a015426481012cd5015600086e1042a085c03c802b0072039c72f855b00a901e62268211090a01e4037963f066a370413380010dc217bc2ee89cb0a8614b44328a4680f756b4079800f012d008e07c807b0836008c02ac6d100aa3a8a07cc07b0836104420b80230422084c24286d10aa234f407c949711422d0c5e095c3189903e603d841b00461b442a88411089a121419a8f1901f2210439b8d5081f301ec20d802308761b442088215042e121403c9289005600e424e804f0c72237203dc4850876125a011c43b090a125c098841b082e00043708215042e23fc226843b04220444073802b00f201ec079802306264cf4133942f1469008e20d8411082e0f8410a821711fe084c4a085b90b76091c01187c081e756b4a3788651bb60abc6e340e780021b8400780390ab2397a003c44b000e0e8a06dc35106860b3a053c0a7280102be02280432d1d029e476876a813b00741844059810e009a00ec40507fe0c7400e8063078d007620281b08013007402c813d013a00242b080a71bde391431f9516814f15842338125013a016400e80090aba02bc1788131070a1dc414384af01b6029c11e40db866e0b0c37b8293057a174c14840a79522029c3c640af803a0ff2053c63f2895027600e80b1015e020e3ba808280b3039c30e80590c26338409c4059803a1dd407f800900b2081c00e877508e2027202cc0e70012140c05380f3038200742ae80f90eea0f8c06d401da582002602c801d0ed6002409081b081fb0bc409884bb0666122420e4023854e5414148401d824a016442a8419081a105c3ba80fd003a008c3d382f68047007402c8419082e2154206812501fa1dd407380b10c2607c436895f7004615dc13786f507f9007620b840d083201640739289003a184c0f882f91e5e57dc09886af0bbd007642a812501fa1e9c3ba801d0e864834163900881fb0af412a82930522129414740598aba039c02c81bf038207c40fa8503036a0aec2b0815504e604c407e92ad04ca17343688fd9034e093a07ec1f1036a06fc0f681c681f3119c3d5826d296e582a04ec5b901071b4402a912e80b3027430e855d0106080407c84dd0a8a153c13980590c0e0a1c4a640f9813a020c10080f90ac218742ae85ab0b5e15d4967811f01fa0c540a7898c81fb1c6c09583691fb203f2095c95705c5047e30e85ab0aea16bc1e4811f057608dc995411f8b5e0f2430e85ab0bae31c42f585e90bce080409594f50676119c20c9257023e540a041c0f90ac2027407381fb02a609cc0e3812b0106055407b855d0ac208d415f872902ce1ca4a268424857f1064206922105e2173211ac71b0e1a0f4411a8167801e10640b383f1057d071e15d802b062a21bc02b41538ac218742ae8013003633842ba955f038e054c3948981087e101c38d870d067e053c30385550a8e109419c84de81f3027430e855d000e0b2c00d80f9061e0c340aa85490efa25340fd87f28597027413982cb040257f4aed8051032a175c638427389ba153c13942cb9b9615742b0809d01ce0b2c07c802b07a209b4132842485971584095808302aa0b2ca18823580aa109420b8775225d03e62ae8561255a027407380f9057600ac0aa87ab00a20994098854f04025134394823481f300543b0861d0aba15d407c81fb02fe181caed85450be103e62ba8ce1002600542ae8561255a1d8404e950b0c3a557c0e38981040210dc21f8379062e372c0a780f72b92181c2aa94650a8e4a5c11a841b0eea1e3407c800a846b0fc402a91c923c23fdc2738234855b3fdc156918e82a715d4aaf8981086e0c4a04ec0b1015e039c309809d276e071c2ba861d03fa16b4aaf83792bb6136c3a0413991ca157430380e70c2615d4053850302a607e4aed8545129a10f422781390ec1054e0a98575014e0274aaf8981086e04e418b4235845608d41a5824e884b01541f8876b2415101e21b927e8007000c5d343fd80061da21fdc00309dd0fde001890680ab000c02a43f580061dfa1f8c0032b3d0f9e0018da087c7000c6a343df800631e21ecc0031a110f360018db0878f000c54543c5800635621e1c0031ac90eee0018d888767000c6cb43b180062c4a1c5c0031b1d0e260018dac86f7000c6034373800635a21b8c00319110d1e0018d2c8657000c576431d8006347a18dc003156d0c260018b1c860f000c58442fd8006325a17ac00319890bb60018bce859f000c66142c9800632e215ec00318cd0a9e0018c3e853b000c613429380062efa148c00318950a3e0018c5684ff000c636426180062dda12ac0031681) (q (ReplayFast.packedGroup 6 0x14c02880c70b5e1a1407982211fb103ce2d780c907f6088444090f905c6108a063c0ef00aa10d405c804b00a201142af812f0916121c2468445088203242ad861f0426152431a85f10b22059c31c80c70622299a063c72707f502e602a843f01e602e406340f381de187c2ab8525102502e630f8055047214242ba85b3091603bcaed813b091a157c2ad92cf019204bc05c84870c7225ec937878d0379015602a881f00aa187c1218556818f04d44bc850880f3036410f80d51715015e0bd816d16d9015607780cd0abe1de4064855b00aa015c077855f0ef24a540de4057814e1184231819106ee1bc40858057201a08140c640578216272c50b901080ab561c007929500aa4a7410980ef019a10f430f823f25e215240e3855f0ef203242ad83fb01e6029c23084630322015c95692c7009214140be82e3018e3e4a02bc10b0de206441fd872903761b44364867f12f6015c16e807881e7003c94a821301de033421e861f047e4bc42a481c70332157c3bc80c90ab603cc3f4924900924b9c07c40f3842603bc066843d0c3e08fc9788549038e157c2ad876d08924b1c0798fba80ab084c07780cd087a187c11f92f10a92071c0cc855f0ef24a5406495f1038a17c40f385a300a9068e6c386e3195901562ad864709824a541fd871b0eda029c2308463092a064408581d7008e068c0dd805500f301e40868303118205c45ac40798216403c08690972146426c03c89ca834706440d141c58abe156c32384c10bae180c31b85a90d4a03e42308463032206ec1bb90948377042c0c883fb038a407c0dd80d908f503e61fd80f9037907160e290a2840b036450b41c5840a42a20deca95043a49d46b6417d8116046484584e9215103ce4aa91de819b03bca4980f3089e084c9788549038e033407dc76d2251033610980ef01e6113c97885492926071c40f855b0ac604d40be9295019a157c0e581cd088e032407d81bd038a1fa402381a3082a0e8a0e2c1c510ee1ca4af8929d05c907160e28191082a4fe20e2c3fb03ae10540d141bd87f607149638235082a06440de423583ae064427693f881f703bc2ad821301e6113c97885492926071c066855f01f61a4c0e2c2dd092d03ee077855b042603cc227949325e215240e3881f019a157c07d8049079506ee08c92f7215903ee94a81cb039a113c06483fb1fb24ab402981d703760b8a066c0ef0abe158ca4981c5039a03cc22780c90ab6084c05f86d1046e108c2108c2b252a1e5c2848549038e033413680fb06323f6207dc6d10469033636880cd0c92130407d423781de158c11b9295092e292211bc0ef2926072c0e280f3089e156c17888db01de157c3688563019202fc1fd821325e215240e381d700a63f6424b8a5e843b35ac1a68cf082ab05541a88da30ba22e420afc35106ca3392079c28701de156c2af815f01e603bc978881f0c3e08fc3bc9587252a084c0648549038e08742f88231070a489413680bf0b9a1b447ec92250a0a25a451f42358a0a3182079c0ef02be03cc10ec637093903ce077855b25e2187c11f815f038a4a541098453092e1bc40798da30a9208d42f885732b8a0872079c0ef0ab6057c24b86f101e608d6077877913964bc430f823f03ce085631c912083cf03bc30f82130d9503ce077877925e2187c11f813502fa0364378810b0abe561c94a821308a603241fd81e7204a408c38385490be208c4079838d05fd079e5ac834306ba2d9a0bec603125a38220afc0ef25e2187c11f82130a92071c0f3821301de187c11f92f10a92071c0be881f0abe4ad43bc9587252a114c064855b07f60f3c14f8215017e1b440eb815f0da5085613482150e220ea210ad3a905bd081627290a082fb084c0be845283cf1db40da41c78c6a165a0ddc0ef0c3e084c94e92c305a2191c2608fd90a9218d42c9417d8eda03bc978881f0c3e4ad411f9587252a156c06482130b0a05f442081b5085a107c1508269071e0e4489c911d21c2425489d8697048a19d4198870f0f92216496f86d509ae44d4036871b253a43d20dad3d90c7505f6077861f047e1de4ac392950ab6084c1e787190e821c6c0be851482cf2104ab38737038d03e607c8aa71b46059c0d7cb67069a2e420b3c0d7067a0b3480f40f981f20d941a8815596be33942e88ce281f3055452e8a0f01f2298a0aac6f9224503be0aa80ef014e007a077c11b035e059c07783472b0e0f143cc83b281df06d40dd846303ce0e4c09f82f10d0607140e580ef2a7600aa0f3c15507b20d441e641bb82aa4a54005834d07b106d617a815506ba0f32026c1730099036606b80d916b106be0b381172b0e0554064852707f6046c22e85e50f721fc40b383c307e201aa0aac155019d059e0438155829e0f32094c2630626190ca1588da819327dc06485b7004e04a406485b700c504a6a8580c90b6e033a064c155037604a406481b50156059c02895831ce2536409d86850c3e153c2d781af0d4a0b8a0dad5830376187c0da416782520324ac0843f2b0606ec100955f02cd04a62af815481930554ac194d92a1639c40dd89f70c3e1df428481290192079a094c8c9008a04a20f3c9f72b0656042208435037608046fe83111491071e6a8836514f506d63be850882cf02ac2844155aa1627dc02c4153a59e130c0248204829f4a543a3811e81bb) (ReplayFast.packedGroup 6 0x5941a88c2e816331640b28aa68107020c208840d004d020e0fe827f01de033c058808302aa105ca0d872907e206f48f988b122c20a8c8c5408381de033c058808281df0554077402b8d7e00aa0f3c4eb00550236046802a83bb12dc01541d789d200aa0eac4e70055071e272802a838b133401541bd8d8200aa0ddc6bb0055061620c818480af015c33841938a1a4b1a03dc2a100f501961a4819280ab019402a41b5828600a20d1c1b1151d001e21e800682ff180c9738045110d02e605c827e82fb05c40d0817d0b924e2a0bec3ff0b9505ee69e8599194505be1fa80ce82cf145c090412d825a42ea095c2f108c61214229408b811600aa01cc6f10256408c01c8c18824f049c0bd416586be0d8c1a48cea823b05840b2804d8402013207fc2db0da100c60158031222903b61ae83630539015e0ed805681cf05c40b98c8481c71cd455040cd99f605c498640678a7e4b62031cfd90055014625a802b838a0334033848700a2018c0158b9b161636343bd84b1195a03441ca92251b2a33cc1a58c60819b038c11e406780a200ac5cd806728aa3632033cd2900c62c2c604805100562e6c3f28d53090610249348d8d0ef632b2028c05101fe03b43db8d2901ce3022028c23d0f6a5a0c0cc8c2b0c36084c41b856300ce18dc14385490aa6153c2f880510ade1f0439a858a80cf019c11e968300c6170cac3859d0cae354a033c23d0ac61ed40769683033220dc03381670f8212843358d2280cf08f430d8c2b00ce153c0da4067847a561c2ad85632d06121c9de806708c653b49ba80cc80cf00ac033942081ff018c58540ed847a0df4071c063005605f40c887290f7a424a031c0631aa6038c4fb80ed047a5a0c0cc892f11264a142508d8c81db03fc3e040e381c608f42ad8d8681c7018c6a9823d1812365439b894311221edc07185631529038e0158b9b1e2a211c67995431a51018e0de8d8700c659cc656406385f636540d1802b02de0d1400a8cf28057038c2ad811d014e0dec0158307038e038c08e953704660f34053837b1e2a08ac9f081ba80570474015881d1aa500ae08e80e30c0a4f9c0bf8e27250203b401581692a6e029c1fb83bb0e4608cc03180370446116c006838b06f60fa41b6838709ba22d43f641c78fca354a0ddc23306c6093a08ec1bb06e6156c071cd9501c608f2073c7e509aa354a071c0e301ce071c54a94fb0de20852071c1d5295a531c02580a708ca071c143814303ae1214604811d0e521ef489886f106160c3c9f180370dd23c34a9f80e2823b07540eb81430c06491ca1683fb18c21b4408e80bf01123eca0ebc35119e507563b680e6838f1b840d194fb038a531c053846b050e084454a8c091e2a33cc24282f127c61ba478684f5071e00dca9f40e7837635b430181c7086a089c22094dd090a0304073913503460c4ca2c870b225d039e38d809522721c2407341c7a52207166b681bb837636520dec55b047906ee1b280ff152906ae2478774834b480c8fb874b240906361b280d71b4505f60b494c706ed05ee50880d916e1049e0938a70825706ac12d8a2c809b04ac1fd400380060c6c19581790761000e001804d04c1019e03383ac82df042c3788205204505b62ad83fa82cf13dc39a94e682ab00240aa413588c651cc9ff86790269055606980ce828b180c9738227249201bc12040fd81fa34f2077c27f06aa0bd2074c06524720152062c0ef018901f60a282470786002c0778389034a1cec074807c80d756c403541458fca0f0a09dc3ff1a7904d66e9888882430b7436840f385d2545c16f40c78e462eaa047c64b0fbd0056079840f011e09fc1e68015023611f41ab82f4802b023c079840f04fe488c09082f508c60bc40638014824309fc08b816f00f9023e079840f244653040478c6f02422ecc69e8c192a6e119423e95cd298e12046d18cc702d21ca46d581d504ae1c8c2fd8d9522c254742da8dae8243488c0798411011e08643948191024234f40b8909301fb1c8c6d5408f8ad6023a00ac01501fa0bc414a82eb0289023e079840f0822488c0908135023a1b44394813b18862dec694808f2a6e11f4a6386f1118223dc9db8ff48277047409d8723225904ee5d58c6508fa0d5c65e4135843203cc207811d0da210449118191211e05c40b98d34825f1ca40ff411d8d76556207cc6010a420aca079c5632581031e24488348173002c1b083cc80cf0bec1028a1701aa2e5202ac69b27a100b6077805500a24aa4243802d0eda5372016c0ef0ab6015405c80510ac64e5c2af800f0916121c06483fb045a16142ce8639018e2104016808b20be3eec9248147205100b60168917154e417c89c911d220a1a5c033842d083e135c150837d04d2206440d90e125561e8c12c83450239031e24684870379014605c80550916121c246846d088a10d4077855b0472157c02880c701de04bc064861f0426152431a85f10b22059c31c8635001e0fec42080f3122e430488e9105212a07741dc841f08463eec40c82a104d2492402492ab21c240a4a54911481e7089c1fd80f9080a03ca07cc15502be35da079c3651b461cdc3dd820a818f014407780550abe08e409780b9001e122c24680c90ab60fec342812b017e0a844c583fb025601242d782210795014607780550abe08e405c800f0916121c246855b008a))))) (q (q (q (ReplayFast.packedGroup 6 0x174b2940b9829e0f9c08b8247130603dc004811b07f605f41e1840f0172066a111c2dd0cfa19e43638563038a1dd420d85c702bf057c7f64221a2b207547e3421f8c7203ba10ec1d523c508561ee821483fb16dc15a40c7818e2dea0f7d1f123ae075c7f641ed9f7644540e9c1d5223907167fe91e703aa47320d7d1bf03ce47c20c4cfed237e057e0ea91d682970574320405780ae06441cc909e82731d0c42085050271008e0118b590dc62e8a0a3c1bb225d05065d58171026f34d40b98b7a81cf039c5ac4135a58e4282098c08701720bd4123813106820f62098c58106a609fa043d439010d0166a1c8058817304c41ec81e5017104c61a783cc81db06ec3ac40eb829e091c0d083c281b754dc07b891c80071ca400181912159032e0b68308811b05b41e64077a08e41140ea8f7c807310d49cf401fa07240d40e390368003007c06180770002106c11c808d007204c442040398072157c110403988361d0c499932b12f61cc40a18f2105ce228c05a93a301de4ef435882030e82156c32c87190dd6032cab4926519a20604220803902165284aa440cb8836050c13d80eb043a5092046c08d0e222102046c0770002030c39880cb011a106c079408d883624cc39495f109da4a7405a862f07420b7a03bc001018603b4420808d00ee03cc9ee813080ef030c11c8143082e020c39480db1f7222b40a58077204d023607688b9011903b6061897b1ea24a3407686d3082e124c06d913a81db030c93280ec8263496c89240f3908243e43a7911e8003007c242800127c603cc93280c3028604c409b901e82631ca4098835d01fa4492098d3e301b2156c65a400181e6007c24292650186106c041813108c60bc409a82230c2e08c4394800104020f4c0d380f12249000623182f1090a08c420d81ed29ea16b497a949903a6000409541318836020c079848524ca1ca4098801f02863ee40a59027026f156c08541318836499406d40f3890a499406184650e525574076d12501b703c41b180fc803f007c0aa8239079a036c1ae80ed090a0bb49f0815508361d8c932837102aa0bf45ac87990591030e0a180c30b7200342dd815502860f343e0835d05922d64043824b06e1030e00380c302aa050c04380f3079a036c1ae80ed090a0dc4164841b0ec62d643cc82fd026207049ce4131879a036c14580ec81e716f4061c007018618e406040cb8e6a0232061c5b7000e02342e288b8811b050c3e0400d801a1f02034c21f0119001e0038069019610640618131004a098c6f7863f01e5032e0348007003e06d40a185b70f82032c111813188260a2cacb81890d4a1a8c48540cb82620d9406541319a7a06bc12581138d5a35da065c35102be332c12582368187007c2db8222811b3eb47d981c71f5d001e0348143000e007c2db80c3011a032c7dc81131f5604c4524874d0ea221047d9863f27d104c66e18dc10446492c11341138b6e044a065c0c3003e16dc08980c3003e001c31c8149029606d40a1905f2052156c9d0408d80d2007c2db80c3011a032c7d58113881a088a07ac1bd1f65032e16282ab056e3ecc7d486cf1f4d030e00f81b50b6e001c0348097018602347dc40c39886025c0a187c118ca231c5a240078286001c0438728800f08ac39482350b6e57c406181f503de001c1f28222818716dc11183e50db21d7439f4069828607e40f981fd00d2007c2db81b50186001c06595f1022603d405d81310ab626e2098c267046a492c11141138286292411193b10db1032e0a183a9074e37f4b4a80cb086a119c48740cbaa22088a061c01f00d21ca404b86392275025e078835f0731024e888911b038e44b2034c01f0156028c0fe81f303f2050c2db81b50f82025c31a86390c6204c42ad8939022601a40a3905e80d30a840499145111e0b6c873908b217243dc80e90d700d2056408380c305dd024e81481072b3a032c88e8a912bf220c404941139272050c0e38137028e044c81090bd1d4a041cace85870196233c4204113828e0a840a1914505b6044c80990b52166042c17d9696822707142c3884112ae044c87e90e308a2434a089c14721c2044c8488451210d044e0ac814305de05ac06181130f9253c491c8cb1202d04de0e382a1208641048279055228a0b6c826904b280648ec0b541318146025c3188635028616dc3e081b5015607cc2ad81431272507c74a9051216e051c80d81072b3a032c2f881310e2e199a04bc5b7014607f411c8097026e10ac111409782864c8c04b81410a4a0a1c30c86350c7217c42bc87170e26192c32986c90f3509169ed82148487292472b8dfd1e6d090620c8082847b1d0c4128841069a09da11cc14301921f0406994d90b0a088a11bcb9106a22d7a11ac1430c9a019206dc3cd01b60d741ef423381fa0d941cc422b844e0d7c1b183551945089e113835d06ca3082113c36b18b1088e0a186e6843f087c88581d52231087e0eb81e7220d0876ace8194842b2a441ed420b8c060034a7287c081630f9c9e74083816200ae0fe86d10416020c015911e8107082c0f8808301f6105cb41841107c203c40dd8bc30c2a1d54627420b81f6105c368872901fa31bc0de912c840b06ec5534165874a539201cc10b007103be077911e81f707f407d40efa22e071c88440b18abe020a032c0b101de28f40328a5c81df) (ReplayFast.packedGroup 6 0xc043838c7b0b3234f202ec09101521a6c02a805d05064ef41db90848153484c841874d050248541da93bd219d02463eb87d9255621d423b814f22d501de8bf906f239e053c43d805480c3191c325938526fe02da02fd1e903aa400a02ec69b00aa50ec824403b8d8e0a1c01e80070cfe19f433c919b235e3c248a782a108ee1f24439803b05aa3f5c0ea919f235215342a28a9123625a4c38383cc807745cc0a791b10a9a154c01d403f875202e201ec76b0eda19ec33c803d000e18e401f84652a0e01da01fc6390eda19e401e8ea7050e001c33f867b007e017403b403f8c721db401e80070cf219ec01f848300ed00fe3b68007092e158c2ad86390eda19ec33c803d000e19fc21b846300be018401f807792f60432030c0070cf219ec323864b0e7e043202fc10b07f60bfc0c8810b2076039c34a8126807f07f40e082d507a900f61ce876b0ab6001c33f86790cf600f401f867f0cf6147202ece1d0b05012e2958305196900fe3b684d3118100f6b2792250ed900ee8cf9173229e1144836403380661b7ca284035a00e47440ea91ec804307548ef40078cf20b7401f8035000e05247da4007806a00fc00382d30cf2153401083270642464a010c0070a9e0b4c2a6833700421b1c01d805d00a2298a01dc03b0ab6158c530403b819e15741244035807e008400382d305ba19fc150803b006a3e9c7d484772476012a01ac03b0cfe00d41ce90e0806b00fc0a4805b004200ec1508477006a1f240ed9239007e001c16982a1009643d431c803c8097191c325820f05021a7c1d787d3108100ee01f800705a619fc025814921b243a4180803b0a9a448a025c007007e008416982dd0cfe0a847d38fa908ee1f2491c80550a9a3eda01fc00700be012c01f854f05a619fc825904d060200ec95f405f8a9e19e482b404b8042001c2a782d305ba19fc33c82a11f063e047c484770f9221cc2a6814f1f1500fe003854f05ba02a4061803d0c72417a010c0070a9e19f401089250042001c169867f0cfa19e488690d521ca0c0401d854d221d00d601986df0931008616e867d1f59001e010867d000e20e43b58021800e0b7433e8fdd237619e433e8007239a001c33f867d22a2192c33c867d0cfe001c01082a1006612643e492390cee06a48378553239d008616982dd054245e47e59141006612643e487d125be1e4c8bf82d322ea0b747e5917700c20a8431c83cd0e0e45ec03b855322fa419434e94a309ae076c2c28324800f0b4c33f86790d8e0a8401081d5006a00fc0039143230611dc3e88793009646148c38639007a154c0ed94a320cd012e38383cd0c72461a003c03f0d8e00840ea867f0cf20a8402580070c7247a433b87d7255602ca003c02100be00fc01a86c7054203dc3c7803d03b6106c003809081ef0f3401f80210d8e075433f86790cf60a8495580f723ca455401e833103f6429207bc4770e0e455a025c03f004200d436381d50cfe0a842a9804b0fae1f74955879301ee18e40ab8477024641820abc03f004200d436381d50cf20a848398123807a076ca5140f780421b1c0ea867f0cf20a84059d15d08ee479a025c5530d8e00840ea82a1009602cc8f7907705020ebc4bd40b38d3e216c83b404b807e008436381d50cfe19e432582a10c7201dc02581cf0d3e216c82381f5007901de0ce926a8097456c8999075060211dc19081490f9a1f9c0d58366807f1b1c01081d505a60b7433f86790c960a840af918122a611dc3e492390cee47642a990710502083c1d7869f24d64772010c2d305ba19fc33c864b054200847df8fcd1fc2077423b403d8d8e171a010c03d05a60b743638021007e3f3c0fd85c705ba0b4c31c8fd2804300f416e867f0d8e1f240108fc103f6048c2e3402185ba19e4363866505420104059847704be510417d8fed06fa3de40fd85c70096158c2ad8020807f0a8436382dd0cfa48e49c283af0d42083c036936f25be01dc05b85850b860c7c7c3403d85a60b7433f86790cf61b1c15080f7007e00f41108fe51fa23fec24c8451260e1f247c6923926de154c7ff40f79f323e5c7ca8f9d00da010424c84510f923dec91c936f0aa63e7a01ec2d305ba19fc33e86c7054215ec11180f703b6104c0ab80771f9e3ef40fa803d02b23e820abc419083620340ab805d017101de350806d24724b7c9c2936f041e02dc2c2874500ee154c7f7900103ea0ef47d240779f0e3e3c0fa83bd00ed088e16982dd0cfe19e432582a11f7e3f347f0833103bb1f2491c8873029e3f8c2a98f850502083c1d7869f24d63f9a0a7c7070daa0c8c34d86fc81ef15ec01f82d305ba19fc33282a101ee12fc406881524721e1c1988fbd00da1a84107936f1f02154c7e240f78d8e149c02e856d01ee0b7433f8fc1024718e47e440f78a4e1b1c02e856d05a60b7433f867905420cc43e4923925be048c0af8fcf060201b49b7831f01ed048e16982dd0d8e18e42e185851fa602de03680b681ef3e1c7e78fc12d2e3f7a074d4650b8502e611992f680bb158c36380b9082a102c33c837d0246077416982dd07c219fc33e866505421dd402e9169038a465412f854f0a9a1f2483f80e9241d01760a785270a5214ac1f3898301ee017408d40b98172158c11142278c6e1ff2111c54f05a6153419b88c307b102e609185270446158c05c405d8336)) (q (ReplayFast.packedGroup 6 0x1c6c9fe80b5013105962d3810282bf0aa42614003844e000a0acc21f000500a6014800282af05fc00140f981f2000a0a2c14500050556a72800282a706dc0014151836a000a0a7c8b3000505263bb8002826722ac0014131859a000a093c4b30005048ea638002823f5a4c001411ba956000a08bd4ad0005044ea6e800282234b9c0014101a68a000a07bc617000503ae318800281cf16dc00140e58b6a000a070c6190005037e2dd800281b7186c00140d38c76000a067c6370005031631a8002816718cc00140b18c06000a054c601000502762ad8002807f038c01f40918ac6000a031d501000500ee2a6883e804f157c001400b8a36018a004c83900070024070800b0006044491192c10926009c1e680d30076033a001c199000600242428110804f002401380d3019e54dc1fd8091030e070c2d8409181a6009c067953707f6055439483f10121009e18480092cea055417a80090236027401383cd01a6033c1ab827f015255ba04ec00901a6033c04e801502aa009c058827f04ea506c0d340b181ca002204ec00901ca0f640aa8101079900ee07590c0804f009c354803b01331b4400386c88077034c2b080ce804f009c04c82dd007502667b2802680fb120c913940a80070f34001824704a60f62013c0d3019e009c01d807d013202c4232827f05b2036c04e40b18132009c01d811b015309fc0018247081e105420d83c3022e05f4184409d879a0bd41a283d8813301f408f83cc80fb00ec06980cf013201f416c809d0f5254a204ec3cd01a6033c17a809d06b606c204ec00301a6091c03e803b019e50b400a841b022e0f0c184817d1066046a04cc679013a026437686dd2ac6002204ed50f001101f6013827e80774b0400440278ed6229a004c00301a6033c0d882470016045c01d8027079a0f0c1f6830900120d6c17a400b8016034c06781b10006091c1e1807d0736046a03ec77101a6033c03e830910aa506405840038006031204bc0d3013a05b40a18085041618e404b8000813b157c0454097801a10449c640918de20f9c89840618a660d341b28d0a806f02442db81c1006e104c0fe8ec5015601840608637050e502c40e92230316065404e87e280c3025c01b809103fa02ac20981c1010e0a1c054809d0c6e018489740a9812207042db855b006e104c0a980ee813b15142d28c1d0885025e04885b703821db40b24061812201840e085b70ab600dc2098153221101860e08037082601843f7836f088602440fe80ab0b6e3b142ad8097281600a4143809d1bf20a340ca4061806e02442db855b012e0a2c0dd8061013b06ec5538da300a2044a030c55b075620749118aa701fa368c085872901b240f201bc0910b6e156c04b81c1006e1034ab4819f1d9a081c022955b0372054426e8073136624a42b28285267e254c5244037812216dc2ad8097038201841038ec52cfa556c3018029006e11947f540618122025c20885b700c1026e1158a57072e2a9a030c7290eda018490140978ac60246013876b1e01009e013800b8262002a043c6d10826001c040c07704521b2203bc6d100db001c9374061812e4bda02fc0c900b5017600386d080b71d0c071884080b32a5c50f80df14ad01560d095ca806f55a401b404ba49221f2001c08700964d04ac380028097029c02c400387e21704001403f93961bc4899403d814e28cc067956907f600f455394c7030652b40538461032e2a842af961d0376488c01f813309ba010405f86d100c618e48e5821d1ff101062308415244a098cb2783d1299d00fe06786030abe381c37893f313964a6c89586d1000e49bc36486a3095900f6067956907f62a9c0538a2f007a488c53e403d8c2a0fcc39b94c30abe224c0dd962480771154005403580ca00ce1b08aa6803b017c8e74007807a001c060803b0d8e0a1c01e867f0cfa19e433d82a1006647349089169008251443e487d124721e4c00e907f0a9e154c0e291e7241e0b54a149194803b0a8400e81c523ce0b548ca86a1041d007675382a10a9a15149078055232a0b545488ffd294600748fd403380ee00f401d86790cf61b1c33e867f000e00cc01a81d31f7500d601a8077007a00ec02e85630cf219ec363867d0cfe001c01982a105aa43d4870847708a21f248f6923905020ed486487e9007d00d603b803d007601742ad86c70cf619e433e867f000e00cc150804b1b4614ac04087c9247221cc0308553006a0b541669031029e40fa01ac6c7007a19ec33c867d0cfe001c01d803300ba156c03b804b1b4614ac15080810f9248e4030806d0602154c439803500be0e0402d911c80db457481781d500d90206059847703aa418c817806d859a3f22025c03d0cfe01dc150870700961f5c955847720c6154c8b5404b80ee00f401d805d0ab61b1c33d86790cfa19fc00380330e0e01842a9805f22d60b344c1804b207d018601e867f0d8e0a8483b906303aa11dc7c887c905aa4b7c835806d013601848424077807a00ec02e867d115501760b7809d0aba00241f3405b800e19e433d86d50e0e1a641e68d3d02f61bf42b1863f1b7500ce150854f0a9a017416a8a91010215142a6828700ee1c1c909916b2006420c7b6814900b647fc019801dad26007203bc545079a156c2b19609154e5a4c283405d85420cdc126807700ba45248cc91970702) (q (ReplayFast.packedGroup 6 0x9e2023c6d1027100fe3948a4701e222b201cc00101be03e2007c6d1115e0a6414b8647001e4e8c034400d8002003409181fb11f5007e3a18729113603f4904900503ae47aa006c09d01220004006839d29d900360858001073a0164814400ba83e03ba000c0f30122003400080390016502c2318a57154e027454b810b203e0d1444c400b8072002c0488001154e03cc04187c1001a1d0c071809d003e118c24b8487146600fc8fe8095284a5674470815b150500fe384870723ea05b489940398016020c048800127c603cc01f8039013a007a01cc4850016020c24b8439066a00e49f1800101e60244006807d04a2023c939809d0c9e011c086403f80160244000808327c64c3c079800d013a007c145941b021d007e3a1803e8003027400f80f30122003408584632816000200fc07f01e6002c04880830182003405080ab015a011c02286d100060c54101801f01b2063c1b18da2803f03cc00580830002007c241940b086e554a050c00b010603040508003284a407c0798091001a0162050c00b016a028405980010016020c911872920664c446e9807c816703cc00580910106003402c8463284a502c0b683d10e86040a050c00101e6002c041808f0c8e02d424181b300fa08349e0829a80ff002c02480f30106142c262808f15aa012428584c50d0e040a005c00b00fe1044911881d0412052c103407f80fe03cc3a1407f814203cc03f8027012205fc00080e280ff0274005807f0402009c967407f80fe153c930407f80160274079802702bd002e05080f3001604c405980cf013a009c2a2854f03122a4408f87fd24c2081c08e93bd00fe01f40ec4131804e030408fc0a101221044000820501e6171407191f4821f1bc4086c10b0361028608680f30141043601380768143024405040f381e6009c368841b01ce05ec2f585d702de01dc0ca8287013a0e0c0868131084d043607380f3004e1b4420d809d021e0264af88077006e0244a12800113960432079c027023e059401d84cb01e5059604e850b283d020e20d8082823f06040488aa7023e105c20d8165284e291c35e872925ee459415c8ff682cb060408f80e70822106c20b81648303047c208800082cb1ca4048800b25122a9c97b8a470d7a0ab208fc165023e02a40db8154823f039c1048207037e05940c08217050e009cb17811f030d05960738207041202743948027259e059400541b7813a039c1048207037e060410b8287004e047eb17800b019e152a066c5ff0199013e05882110122047c027806307d6089443c948a828b051402287e92d024e5a02cc059036e036406a8ba2836f016406c8cb480af0a9402b41b58d1e28520d8c3150606295a0c7c18f1481030e061805a8357151404e80910026003cafc84e10ffa191c328960909921bba0a0c871023d044647b93aa80a702443e0404f809e014c088404b8162048c23288f7009504de09b837d02ea05020c4cdd71e86079c7884161873a3eea017c02f1f6a06240f7839d240e075c8f3411f818a03ac96780530a7214d4a3687fd0c96047c0b080e70af106260d5802f03120e740e241aba24202740c9411f80a60584443964c805f00bc0ce8fb503ce44aa017c09d005e047c7a98f1b0cfa234a08fc02f1d4e15140d58271023e4b1c8f841ab805e06748e340f9813a1302017c02f01f23f6a09ec09d094d013604e93bd259e013207ccfed029a166c07c92cf027a06ba07cc14d0b1e378475380f8805f06ac890802f0299054e07085450ff900be017859b013a4b3c09e414d813a09c2017c1b128ce457c160946722be505481d854f013a054c83c84a7215600bc0a691f8836302740d7c3fb01ce09c20d5c6b9035e0e748e641a9818a03ac9ab854525f21ff20d3c50f283d067e8e991ef03aa402207bc07327d90076383801c8013002400181890e0e03da0cac6a30131061e7f991f703ce471207bd1d901ee4702010d11d0042071c0eb8fdc80433fe40ea91ca801347140108ff280070e740878ecb0012000c88f81e71f61000e0c3854501663a7c00183d100ea21b40ff41879d9603ba0bfcff123ea075c8ee416b83c64b62097c34f146d043e38d809881ef07547f740bda93a120c91340bba31a462c3a6916e814b0d941a78a248057106c015403b8076029405a80ab01470274261403b8176029405a80a301ce0244087817f017a04bc43685a7040602742a282d1007603dc28a84c902d504be073817f030e0904097418781ce02ac1018503042e168407b854502d502f6073841b0182383410180cf017905fe0bf85730b3e06540fb80b5006e136c0cf81870e4a557457c419f81ce07dc081419581ee05fc2eb80e703071db4069417f83ee028c073817f030224d20bfc0e701ee151410b816b800644a2087c0bb014a02d4079c0e701dd02ee0528007016a039c36486a7236e029405a80070d921a9c03b86a301ce05bc0f582d505ba0b6c1509181233a454c85191d923ba05ac91d810e814b02ec0c180e700e201d4052803702fe03ba05dc0e7010602ec0228203015a06542d380f3033b1a9c04c419581ce445a05dc091004e02ea0c3c39f0e51060e0c380910306020c87b41878a22039c048818300924754285923d0ea2476a0c1c04900ea13e405d417f8b5e1a94158417b81ee026403b840082df026403b896a82db) (ReplayFast.packedGroup 6 0x123c04e8a9706b6295c1a780a5002e0e6c06e8a5b07f2061452c40458122123c0148a1e805b024404e80d1152e00b423a804511f20fbc03c40458122123c0148aa714164d0402d834f1ce2283a016c091091e00a40168061143500b60488473013a123c014810b00be56744dc80d1001a2a9c54b85ff11f2591c1b0834f07c20fbc3da922f245601d451d80450dc24fc4a9781990f82009c016407581220274014810b148e0794534405f812202740688aa7152e01d402f847300f611642ff88f92c8e0d3c1f783f90f6a29ac52c922b065101ee048805f00ea0274247802902162a9c03d8a13069e56ac507407b8122123c014805f0e02284202fc09101a2123c014809d152e11d403d88f914164d0402f407b81220fbc1fc8a27268229aa03ac091091e00a40688aa708ea01d203cc091000a28ca03ac3610122027454b8a0d0e5a28e2030c09108e6123c0198029143e024404e8a97154e0d6c52b836100c2291c17881e515060fbc3cc88f91daa29da019c09100ea28cc0198091093500ce019807b0122291c03c85810e5101ee0488033091e1db452380790b022412019c091006501d603a809d07f64a540488aa708ea24dc1a78a0e80eb024403a8a57029201e6048853280eb02441ad8aa680df02445138a6b2b5628e200fc091003d01b60488a3280d7024400081190122000497b8729032242ba02bc41f00ad019620780bc806305640184063801a0c92005c00b0401013e00080ca809b00040a8404981220004014404588ce04a2021c063293e046a01fc09100f206d454b402d801e05bc0dd800322550086010837d026e1ca400081910d1500861be81370e5200040c88d9b1b562eac1ff85ff06c63194010806b213e103c6ae402186fa04dc000819107fe0df401f9088802f08d40488aa7002e04bc032401f81ca00b200dc375016d003e024800f0122008400f90c103b602fc021801b05a2076c05f82a10062153403a880f225e43d48709139051240a2021c1db001e0244010801f008601140d680308087010c860400f8122007c860800f0092076c05f82dd0085012600f800b0195003e00f800f0196007c048800f017e0b7400382db008a06b4b4080f7004203048829115223a43d482f90e12d2e0204971835d122d010e88281df2129006e00d82d7017d008600f80490145007e021800d009a008400f912e8043010c062800d050e1ae402780211bd603a2027c1e7026501360a080cb03a24302021c043030e47dc0278ff303ae01348ef404f827a0692021c04f012205bc3e0804300ee4812027c19d23bd010e2c390cc8027004c0218156805b00340a2802d014e1db2016c04f050e02c41089465005a0654010405d812205ac3e0812d00ba024403680be80bb00d407740599b46033469e404782ea05e45544035801a170a00bc2a1046a00d200ac01700022bc40c881370e52424c69e809114ee0d4400a40179a7a000457880a717de1f9400b809114ed00560008af119a6011c97b8747002a04143f28d14808f334c02c8d15002e01740238104802f0d8c00b405d828600045788191026e4f8407880270d7a022405f86d11f3501660008af100b21f94082405999a6011e09f9260807f00fc20780f106c60d2c3918046807f000402c8191007e031a02cc0a7020a1c8c11d403f8e4600fc20780f106c60d2c023d2f7002a340a01fc72302e200fc6ae8c1104261f3c3a38e4325ee0d741a88cbd1a061cdc0958163108100fe0be837e807752dc18a403988c62472015d40d2751006e0f8800a801f07ac005400d80021db406f800d0056076c007802b01be07b2006c00d01be039c548832f0351003606f800d033a0274963802b073a07b2006c0df0056003401c803b01ce0e7406281530036210401f8147113500fe06f80e7001a031401580390076054c00d854f152202441ce83db081a104c89781e1007d00ee6e08ea303ce3a4a01cc0df01ce0532006c39d0056037c0068fba805707cc005401b90da006c38b400f813a3eec0c981af001b44bc0eb911c801700043b68027013a00340059129034e00c2005c00f00161a240bb400d801e223c04887c100ee021c061812c8017024401580a9001a003c3e080c500721534096803b004e002a01cc00d007200ac062800101f6080c013955b234201d4954402b8056044a01dc5170d4a0174366402b801a003c06f86d100564f6c04792eb01be00c2015c00d01be1b440fc800101f6003c01d824503160f6c14d96950ca6191c196872b25d600aa01dc00f018500e6000800d01b608fc9cb8435088200e4080824280734e5c037800d2682000407d800f0f820314101955b09fe1d0c096400d801a003e073803b02aa132c490400d816a003c2098215001e02d4043800d0826080c077945f0da5003e00687c1016a20943a1812d152215342a79068801b1f0405a800d07ba22e2006c0b5001a003c018402b800202e4049400d8002021c11e805a8003003400080c0803f026435381ec801f02740d34001873a0002006c001073a037c20d86d10056104420b800d01e600e499b800f00d2007c4378e1e801f00e4323864b012203cc00080eb018a0a1c06f800d082e106c208802b001e153c270803f0a8a006c03d8f5a807303cc00080eb018a037c006841708361044015800f0da200e403480470356)))) (q (q (ReplayFast.packedGroup 5 0x7604d90288017086402d800b003a00fc814401d8016086402d808b2051002e012808f0016116403c803d00ca0e6c91583291931002e10c803f00fe026c2ff800b2cde250c01880530e6e010c00e400b801a224444a87b70f8a086c9f88169001500c6b37894300a61cdc01b8c8e803b00dc6a4400b8332002a001c027013a0244001822d03350026368806d1f65000e001800107f6022411680091f6606ec00e81bd115231ba00ec13b00b10026001803100020fec04482190da206740ca80990d52518438d88891f6a01bc0288525009a099416f83e1082a0164004839d003900c6231803b0062026438d942500720b64368403180d2153c03a40038002118c10c806d0126028401d800304ca020c0184003800208640498463062a0c44001932480774ab401d40a181fe00e204dc3fb01120e7480f80931f610246247876d00f248bc9f88199004e003a03cc7b500f200f46d1402182420302002c021000900ae048802a80cf02440334097812205aa025c0910095025604b800481270244336408f8122026a045c18d000902260458004810f02449d44083812206b2040c351000901fe28c8004804b0094002407d86be001203dc0910fd101e675d800480eb3ddc002401181220042037c0911e4901b604880be80d70354002406586b20012030c1150009017e06b800480b70244085405181c2155a026c091020d0116048810880870d74002403d86ca0012009c0050122013400992d8806b0e7488b402f80060e74890402d81c200d40c14007812202fc0888041291900160138091153a02445538007154206ec01a809d000a00041fd8a97270601440cb802d1506488c0358119032204d2016c005014e01b2003c007073a0244003800500020274007859b0b3a00b40918465007a0574021402d81222a9c0dd8005013a00041fd802d01321b4496386a900ca2a0c1f98737236a0b740cf402d81220014906806b0e6e488c541400781c20244553800701a6175c0bd81bb23ed001e0488a9d012202740018585152e2a9c028802f139606ec02291bd00ee02640ce86d109da065400391c30ca6194435491b705421cdc01686fb01750116002809d029e4b1c18c806a805f024404e8a9700a200bca0f91be800b00140d1403380a204ca00fc01f004e00d2016c09102ce027455381c905b2002426381b0802f1db4093400581222a740198091154e005c23a800507de1cdc0648aa129fa00b444940058122001400b402d8f12009c0764029804e00da00bc091091e00a450f80911466024400b802d154e027454b839b01ba0d6c20183f914ae01bc93c8a46802f0244022802d154e) (ReplayFast.packedGroup 4 0x1aa403b86d1001e3eec04b806700e2048416d848b07ae203c20340078006010c652803d0007360c0928daa8003009c0018049019600040018049045a022400e819d013a001c2c28011001a2b54031805c8023003c04b8fba801b0e747d840078002007404c86a9013a1b4415080890006003400880070025004604486fb0036068423c805500c208ba006c19d223a067401a40078092048c08b8fa9000e43a2001c027001a0004001822d0112009400e86d1032a026404e86a9002200847dd40118112076c017802300820014444813703222d6c46180111f2500760dd801c804b06ec012801d803a44ba012c09d258e0094019803d1715009601e8b8c803b06ec1ce911e801b000401380cb001706ec006809d223e44a40ca802f0e0e448a000c00300160234024801d00a600045b3806115c50006000801d00a601245c88f590c8a359c69e858100fa2d0a00ec01d0052359a00ec04900022e44239800d07de185439b8701004e1d9404f8d3d112610a4b0387f707820efc03e819904fa2d0c0b784308017000c5d9800b004e004e044801d00261db4007401d8eda3eea005c1db012a009c3f28d670c7a31bc03686d101e9002604481e88007000c013809d0432016c005800107f6022400e805f00d61f946d18c91010206ec63b93e10011)) (q (ReplayFast.packedGroup 3 0xac00483e1003a026407f95f107522fba004c001000a001c0ed802b166200040028c1103b601b4042800302e61c84004845f0f5e00545e987b7082a12c4068892a801f00040028c18800f00040ed802b000a3044036800306fa0ffc02387230e5242b484f866f081e42bc0dd8b2f0f322fe2002c0070006029c001809d0009001e0038003090e489400a8002800f076c013806c800700040018007001b00f460c40078336000e0018007001a00f45d9400d80062e4c003c01f002d000e001803d004e00046028007000608640ed80890eda00740078fbb0da20264006807b0396073409095f1101e24ac02b400d8132) (q (ReplayFast.packedGroup 2 0x1e003874329f2014a003c00326820002001c003019500060038027000600140008c0300162afa003c001001900160278003804e02240018161004e02247d88003804e076c0368003000a048c08b80af009648940438415003201cc00382e104c60274022400781fe13b4b27400580020014007800703b6) (ReplayFast.packedGroup 0 0x5000203240014005800a001c06780270059)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33238 : (runProg 6 (evenMask 217) (s33238,get4 s33238 0) p33238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h44 h60 h62 h63 h64 h80 h88 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s33238 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,Z6879,(R u1 Z3 1)⟩,⟨(R Z613 u80 80),Z4742,(R Z7830 u44 44),(R Z613 u80 80)⟩,⟨Z1430,Z5262,Z1430,Z1430⟩,⟨(R u109 Z2357 109),Z6066,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3860,Z7168,(R u65 Z130 65)⟩,⟨Z957,(R Z4845 u120 120),Z957,Z957⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5433,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2553 113),Z6280,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z292,Z4192,(R (R Z7441 u16 16) u80 80),Z292⟩,⟨(R u24 Z1108 24),(R Z5005 u106 106),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1852,(R (R Z5568 u106 106) u120 120),Z1852,Z1852⟩,⟨(R u103 Z2832 103),Z6518,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z488,(R Z4407 u120 120),(R Z7598 u44 44),Z488⟩,⟨Z1322,Z5129,Z1322,Z1322⟩,⟨(R Z2160 u44 44),(R (R Z5745 u62 62) u126 126),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3323,Z6734,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3652,(R (R Z6940 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z714,Z4768,Z714,Z714⟩,⟨(R Z1463 u124 124),Z5316,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6118,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z174,Z3986,(R Z7250 u44 44),Z174⟩,⟨Z989,(R (R Z4892 u62 62) u126 126),Z989,Z989⟩,⟨(R (R Z1658 u80 80) u88 88),Z5458,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z328,(R (R Z4246 u62 62) u126 126),(R (R (R Z7469 u16 16) u44 44) u80 80),Z328⟩,⟨(R u24 Z1154 24),Z5057,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5606 u62 62) u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u60 Z2949 60),Z6558,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z518,Z4477,(R Z7712 u44 44),Z518⟩,⟨Z1353,(R Z5161 u120 120),Z1353,Z1353⟩,⟨Z2230,(R (R Z5809 u62 62) u126 126),Z2230,Z2230⟩,⟨Z3384,Z6766,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R (R Z7038 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z774 u80 80),Z4790,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1490 93),(R Z5348 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2497 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z193,Z4056,(R (R (R Z7306 u16 16) u64 64) u80 80),Z193⟩,⟨Z1005,(R Z4930 u106 106),Z1005,Z1005⟩,⟨(R Z1759 u106 106),(R (R Z5497 u62 62) u126 126),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u60 Z2648 60),Z6366,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z347,Z4314,Z7491,Z347⟩,⟨(R u24 Z1203 24),Z5083,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1969,Z5654,Z1969,Z1969⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6600 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z548,(R (R Z4546 u62 62) u126 126),(R Z7750 u44 44),Z548⟩,⟨Z1383,(R Z5204 u120 120),Z1383,Z1383⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z5970 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3462,(R Z6799 u44 44),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,Z7086,(R u1 Z92 1)⟩,⟨Z908,Z4817,Z908,Z908⟩,⟨(R u93 Z1527 93),(R (R Z5380 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2519 113),Z6218,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z268,Z4132,(R (R (R Z7410 u16 16) u64 64) u80 80),Z268⟩,⟨(R Z1037 u88 88),Z4973,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1815,Z5532,Z1815,Z1815⟩,⟨Z2734,Z6426,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z441 65),(R Z4354 u120 120),(R Z7549 u44 44),(R u65 Z441 65)⟩,⟨(R u24 Z1219 24),Z5106,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u104 (R u103 Z2063 103) 104),(R Z5694 u120 120),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6674,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z573,(R (R (R Z4666 u62 62) u106 106) u126 126),Z7784,Z573⟩,⟨Z1413,Z5236,Z1413,Z1413⟩,⟨(R u109 Z2319 109),Z6012,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3521,Z6851,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3619,(R Z6883 u64 64),(R u1 Z11 1)⟩,⟨(R Z617 u80 80),(R (R Z4749 u62 62) u126 126),Z7840,(R Z617 u80 80)⟩,⟨Z1440,(R (R Z5275 u62 62) u126 126),Z1440,Z1440⟩,⟨Z2382,Z6078,Z2382,Z2382⟩⟩,⟨⟨Z158,Z3868,(R (R Z7191 u16 16) u80 80),Z158⟩,⟨Z962,(R Z4852 u106 106),Z962,Z962⟩,⟨(R u93 Z1590 93),Z5438,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2557 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z296,Z4200,(R (R (R Z7446 u16 16) u44 44) u80 80),Z296⟩,⟨Z1128,Z5016,Z1128,Z1128⟩,⟨(R u104 Z1856 104),(R (R Z5579 u62 62) u126 126),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u24 Z2847 24),(R Z6530 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z499,(R (R Z4416 u62 62) u126 126),(R Z7614 u44 44),Z499⟩,⟨Z1331,(R (R Z5136 u62 62) u126 126),Z1331,Z1331⟩,⟨(R Z2210 u44 44),(R Z5769 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3333,Z6743,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3674,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨(R Z721 u80 80),Z4772,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1469 29),(R Z5323 u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6134,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z179,Z3995,(R Z7272 u44 44),Z179⟩,⟨Z993,Z4904,Z993,Z993⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5468,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2605 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z332,Z4256,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z332⟩,⟨Z1161,Z5062,Z1161,Z1161⟩,⟨Z1941,(R (R Z5615 u62 62) u126 126),Z1941,Z1941⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z6568 u64 64),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z525,(R Z4500 u120 120),(R (R Z7717 u44 44) u64 64),Z525⟩,⟨Z1357,(R (R Z5174 u106 106) u120 120),Z1357,Z1357⟩,⟨Z2236,(R (R (R Z5845 u62 62) u106 106) u126 126),Z2236,Z2236⟩,⟨Z3422,(R (R Z6780 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R Z7067 u64 64),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4799,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1494 93),Z5357,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),Z6182,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4068,(R Z7369 u64 64),(R u65 Z221 65)⟩,⟨Z1009,Z4939,Z1009,Z1009⟩,⟨(R Z1763 u106 106),Z5509,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6380,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u24 Z359 24),Z4319,(R Z7500 u64 64),(R u24 Z359 24)⟩,⟨(R u24 Z1207 24),Z5089,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z5659 u120 120),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R Z3051 u127 127),(R Z6638 u44 44),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z555,Z4568,Z7756,Z555⟩,⟨Z1395,Z5211,Z1395,Z1395⟩,⟨(R u45 Z2297 45),Z5980,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3488,(R Z6805 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3810,(R Z7100 u44 44),(R u1 Z102 1)⟩,⟨Z923,(R (R Z4824 u62 62) u126 126),Z923,Z923⟩,⟨(R u93 Z1532 93),(R (R Z5406 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2524 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z277,Z4143,(R (R (R Z7416 u16 16) u44 44) u80 80),Z277⟩,⟨(R Z1041 u88 88),Z4980,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1828,Z5537,Z1828,Z1828⟩,⟨Z2779,Z6436,Z2779,Z2779⟩⟩,⟨⟨Z459,(R (R Z4364 u62 62) u126 126),(R Z7560 u64 64),Z459⟩,⟨(R u24 Z1224 24),(R (R Z5113 u62 62) u126 126),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R u104 Z2071 104),Z5712,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6692,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4687 u62 62) u126 126),(R Z7793 u64 64),(R (R Z591 u16 16) u44 44)⟩,⟨(R u60 Z1417 60),Z5241,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2323 109),Z6024,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3550,(R Z6855 u64 64),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,Z6912,(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4755,(R Z7847 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1445,(R (R (R Z5296 u62 62) u106 106) u126 126),Z1445,Z1445⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6088,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z162,Z3882,(R (R Z7197 u16 16) u80 80),Z162⟩,⟨Z972,Z4859,Z972,Z972⟩,⟨(R (R Z1629 u16 16) u64 64),Z5445,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2577 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z300,Z4212,(R (R Z7450 u16 16) u80 80),Z300⟩,⟨(R Z1142 u88 88),(R (R Z5027 u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1860,Z5593,Z1860,Z1860⟩,⟨(R u113 Z2921 113),(R Z6542 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4443 u106 106),(R Z7622 u64 64),(R Z508 u106 106)⟩,⟨Z1337,(R Z5144 u120 120),Z1337,Z1337⟩,⟨Z2218,(R Z5779 u120 120),Z2218,Z2218⟩,⟨Z3353,(R Z6747 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,(R Z6970 u64 64),(R u1 Z37 1)⟩,⟨(R Z746 u16 16),Z4779,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1477 29),Z5330,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u104 Z2466 104),Z6146,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z185,Z4012,Z7284,Z185⟩,⟨Z997,Z4910,Z997,Z997⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5475,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4266,(R (R Z7480 u16 16) u80 80),(R u103 Z336 103)⟩,⟨Z1193,(R (R Z5071 u62 62) u126 126),Z1193,Z1193⟩,⟨(R Z1946 u40 40),(R (R Z5623 u62 62) u126 126),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2999,Z6580,Z2999,Z2999⟩⟩,⟨⟨Z539,Z4515,(R Z7729 u64 64),Z539⟩,⟨Z1363,(R (R Z5185 u62 62) u126 126),Z1363,Z1363⟩,⟨Z2240,(R (R (R Z5864 u62 62) u120 120) u126 126),Z2240,Z2240⟩,⟨Z3434,(R (R (R Z6786 u16 16) u44 44) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,(R (R Z7072 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4804,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1498 93),Z5363,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2511 113),Z6194,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z4100,(R (R Z7398 u16 16) u80 80),Z247⟩,⟨Z1023,Z4952,Z1023,Z1023⟩,⟨(R Z1787 u39 39),(R Z5517 u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2679 u120 120) u124 124),Z6394,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u104 Z386 104),Z4325,(R Z7530 u64 64),(R u104 Z386 104)⟩,⟨(R u24 Z1211 24),Z5093,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R Z5668 u120 120),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u60 Z3067 60),Z6654,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z560,(R Z4593 u106 106),(R Z7767 u64 64),Z560⟩,⟨Z1404,(R Z5218 u120 120),Z1404,Z1404⟩,⟨(R u45 Z2306 45),Z5992,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3495,Z6815,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,(R Z7138 u44 44),(R u65 Z116 65)⟩,⟨Z929,Z4829,Z929,Z929⟩,⟨(R u29 Z1555 29),Z5418,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),Z6254,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z284,(R Z4163 u106 106),(R (R Z7420 u16 16) u80 80),Z284⟩,⟨(R u93 Z1070 93),(R (R Z4989 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5547 u120 120),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6448 u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z471,Z4376,Z7582,Z471⟩,⟨(R u93 Z1281 93),Z5118,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),(R Z5721 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),Z6704,(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩,⟨⟨Z599,(R (R (R Z4714 u62 62) u120 120) u126 126),(R Z7818 u44 44),Z599⟩,⟨(R u60 Z1422 60),Z5247,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2328 109),Z6034,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3566,(R Z6867 u44 44),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R (R Z6935 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z671,Z4759,Z671,Z671⟩,⟨Z1453,(R (R (R Z5308 u62 62) u120 120) u126 126),Z1453,Z1453⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6106,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z166,Z3922,Z7210,Z166⟩,⟨Z984,(R Z4884 u106 106),Z984,Z984⟩,⟨(R Z1654 u88 88),(R Z5450 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2587 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z321,(R Z4228 u106 106),(R (R Z7455 u16 16) u80 80),Z321⟩,⟨Z1146,(R (R Z5045 u62 62) u126 126),Z1146,Z1146⟩,⟨Z1864,Z5599,Z1864,Z1864⟩,⟨(R u113 Z2934 113),Z6550,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,(R (R Z4463 u62 62) u126 126),(R Z7631 u64 64),Z512⟩,⟨Z1347,(R Z5153 u120 120),Z1347,Z1347⟩,⟨Z2223,(R (R Z5798 u106 106) u120 120),Z2223,Z2223⟩,⟨Z3372,Z6755,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R Z7016 u44 44),(R u1 Z41 1)⟩,⟨Z767,Z4786,Z767,Z767⟩,⟨(R u93 Z1486 93),(R (R Z5338 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u104 Z2478 104),Z6156,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z189,(R (R Z4042 u62 62) u126 126),(R (R Z7298 u16 16) u80 80),Z189⟩,⟨(R u24 Z1001 24),(R (R Z4919 u62 62) u126 126),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1729,(R Z5489 u106 106),Z1729,Z1729⟩,⟨Z2628,Z6350,Z2628,Z2628⟩⟩,⟨⟨Z343,Z4278,(R (R (R Z7485 u16 16) u64 64) u80 80),Z343⟩,⟨(R Z1198 u88 88),Z5077,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 Z1963 104),(R (R Z5641 u62 62) u126 126),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u60 Z3009 60),Z6588,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z544,Z4532,Z7739,Z544⟩,⟨Z1370,Z5196,Z1370,Z1370⟩,⟨Z2277,Z5960,Z2277,Z2277⟩,⟨Z3454,(R (R Z6790 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3765,(R (R Z7078 u16 16) u80 80),Z88⟩,⟨Z904,Z4813,Z904,Z904⟩,⟨(R u29 Z1503 29),(R Z5369 u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2515 113),(R Z6208 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z263,Z4123,(R (R (R Z7404 u16 16) u44 44) u80 80),Z263⟩,⟨Z1030,Z4960,Z1030,Z1030⟩,⟨(R u103 Z1796 103),Z5526,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2705 u61 61),Z6414,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u1 Z408 1),Z4333,Z7536,(R u1 Z408 1)⟩,⟨(R u24 Z1215 24),(R (R Z5100 u62 62) u126 126),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5675,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6662,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z564,(R (R Z4614 u62 62) u126 126),(R Z7778 u44 44),Z564⟩,⟨Z1409,(R Z5228 u106 106),Z1409,Z1409⟩,⟨(R u109 Z2315 109),(R Z6004 u44 44),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3501,(R Z6841 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3824,(R Z7153 u44 44),(R u65 Z126 65)⟩,⟨Z933,Z4838,Z933,Z933⟩,⟨(R u29 Z1565 29),Z5426,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),(R Z6268 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z288,(R (R Z4182 u62 62) u126 126),(R (R (R Z7437 u16 16) u44 44) u80 80),Z288⟩,⟨Z1091,Z4997,Z1091,Z1091⟩,⟨Z1848,Z5554,Z1848,Z1848⟩,⟨(R u63 Z2796 63),Z6500,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z478,(R Z4394 u106 106),Z7592,Z478⟩,⟨(R u93 Z1299 93),(R Z5123 u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2133 u106 106),(R (R (R Z5736 u62 62) u106 106) u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3318,Z6726,Z3318,Z3318⟩⟩,⟨⟨Z606,Z4735,(R Z7824 u44 44),Z606⟩,⟨(R u60 Z1426 60),(R Z5254 u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2333 45),Z6050,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3579,(R Z6873 u64 64),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R Z6880 u64 64),(R u1 Z4 1)⟩,⟨(R Z614 u80 80),(R Z4744 u106 106),(R (R Z7831 u44 44) u64 64),(R Z614 u80 80)⟩,⟨(R u60 Z1431 60),(R Z5264 u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2359 109),Z6068,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z139,Z3861,(R Z7169 u64 64),Z139⟩,⟨Z958,(R (R Z4847 u62 62) u126 126),Z958,Z958⟩,⟨(R u93 Z1580 93),Z5434,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2554 113),Z6288,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z293,Z4194,(R (R Z7442 u16 16) u80 80),Z293⟩,⟨(R u24 Z1111 24),Z5006,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1853,(R (R (R Z5570 u62 62) u106 106) u126 126),Z1853,Z1853⟩,⟨(R (R Z2835 u120 120) u127 127),Z6520,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z491,(R Z4408 u120 120),Z7600,Z491⟩,⟨Z1323,(R Z5131 u106 106),Z1323,Z1323⟩,⟨(R Z2162 u44 44),(R (R (R Z5748 u62 62) u120 120) u126 126),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3325,Z6735,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3656,(R (R Z6941 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z718 u80 80),Z4769,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1464 u124 124),Z5317,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2435,Z6120,Z2435,Z2435⟩⟩,⟨⟨Z175,Z3990,(R Z7258 u44 44),Z175⟩,⟨(R u24 Z990 24),(R Z4894 u120 120),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5460 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z329,(R (R Z4247 u62 62) u126 126),(R (R (R Z7470 u16 16) u44 44) u80 80),Z329⟩,⟨(R u24 Z1155 24),Z5058,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z1906 109),(R Z5610 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u60 Z2962 60),Z6560,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z519,(R Z4487 u106 106),(R Z7713 u44 44),Z519⟩,⟨Z1354,(R (R Z5163 u62 62) u126 126),Z1354,Z1354⟩,⟨Z2231,(R (R (R Z5812 u62 62) u120 120) u126 126),Z2231,Z2231⟩,⟨Z3385,Z6770,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,(R (R Z7053 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z776,(R Z4792 u106 106),Z776,Z776⟩,⟨(R u93 Z1491 93),(R (R Z5350 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2498 49),(R (R Z6176 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z194,Z4058,Z7318,Z194⟩,⟨(R u24 Z1006 24),Z4932,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1760 u106 106),(R Z5499 u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2651,Z6368,Z2651,Z2651⟩⟩,⟨⟨Z353,Z4316,Z7492,Z353⟩,⟨(R u24 Z1204 24),(R Z5084 u120 120),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1975,(R Z5656 u106 106),Z1975,Z1975⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6630 u44 44),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z550,(R (R Z4547 u62 62) u126 126),(R Z7752 u44 44),Z550⟩,⟨Z1388,(R (R Z5206 u62 62) u126 126),Z1388,Z1388⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z5972 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3463,Z6801,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3799,(R Z7094 u64 64),(R u1 Z99 1)⟩,⟨Z920,(R Z4819 u106 106),Z920,Z920⟩,⟨(R u93 Z1528 93),(R (R Z5388 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2521 113),Z6224,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z270,Z4135,(R (R Z7412 u16 16) u80 80),Z270⟩,⟨(R Z1038 u88 88),Z4974,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1818,Z5533,Z1818,Z1818⟩,⟨Z2750,Z6428,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z446 65),(R Z4356 u120 120),Z7552,(R u65 Z446 65)⟩,⟨(R u24 Z1220 24),(R Z5108 u106 106),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R (R Z5696 u62 62) u126 126),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6676,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z579,(R (R (R Z4667 u62 62) u106 106) u126 126),(R Z7786 u64 64),Z579⟩,⟨Z1414,Z5237,Z1414,Z1414⟩,⟨(R u109 Z2320 109),Z6014,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3545,Z6852,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,(R (R Z6886 u16 16) u80 80),(R u1 Z14 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4751,(R Z7841 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1441,(R Z5278 u106 106),Z1441,Z1441⟩,⟨(R u45 Z2383 45),Z6080,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z159,Z3875,(R (R Z7193 u16 16) u80 80),Z159⟩,⟨Z967,Z4854,Z967,Z967⟩,⟨(R u93 Z1591 93),(R Z5439 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2558 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z297,Z4202,(R (R Z7447 u16 16) u80 80),Z297⟩,⟨Z1131,(R (R Z5019 u62 62) u126 126),Z1131,Z1131⟩,⟨(R u104 Z1857 104),(R (R (R Z5582 u62 62) u120 120) u126 126),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u24 Z2853 24),(R Z6532 u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z502,Z4426,(R Z7615 u44 44),Z502⟩,⟨Z1333,Z5139,Z1333,Z1333⟩,⟨(R Z2212 u44 44),(R (R Z5770 u106 106) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3339,Z6744,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R Z6952 u44 44),(R u65 Z34 65)⟩,⟨Z722,Z4773,Z722,Z722⟩,⟨(R u29 Z1471 29),(R (R Z5325 u62 62) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6136,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z181,Z4003,(R Z7273 u44 44),Z181⟩,⟨(R u24 Z994 24),Z4905,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5469 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4258,(R (R Z7474 u16 16) u80 80),(R u103 Z333 103)⟩,⟨Z1167,Z5064,Z1167,Z1167⟩,⟨Z1943,(R Z5618 u106 106),Z1943,Z1943⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6574 u44 44),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z531,(R (R Z4506 u62 62) u126 126),Z7718,Z531⟩,⟨Z1358,(R (R (R Z5176 u62 62) u106 106) u126 126),Z1358,Z1358⟩,⟨Z2237,(R (R (R (R Z5848 u62 62) u106 106) u120 120) u126 126),Z2237,Z2237⟩,⟨Z3424,(R (R Z6782 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R (R Z7068 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4800,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1495 93),Z5358,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),Z6184,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4076,(R Z7381 u44 44),(R u65 Z227 65)⟩,⟨Z1017,Z4941,Z1017,Z1017⟩,⟨Z1765,Z5510,Z1765,Z1765⟩,⟨(R (R Z2676 u120 120) u124 124),Z6382,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u24 Z365 24),Z4321,Z7516,(R u24 Z365 24)⟩,⟨(R u24 Z1208 24),Z5090,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z5661 u62 62) u126 126),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u60 Z3054 60),(R Z6640 u44 44),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z556,(R Z4576 u120 120),(R Z7758 u64 64),Z556⟩,⟨Z1396,Z5213,Z1396,Z1396⟩,⟨(R u45 Z2298 45),Z5986,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3489,Z6808,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3811,(R Z7106 u64 64),(R u1 Z103 1)⟩,⟨Z924,Z4826,Z924,Z924⟩,⟨(R u93 Z1534 93),(R Z5408 u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2525 49),Z6238,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z281,Z4151,(R (R Z7417 u16 16) u80 80),Z281⟩,⟨Z1042,Z4981,Z1042,Z1042⟩,⟨Z1834,(R Z5538 u120 120),Z1834,Z1834⟩,⟨(R (R Z2781 u120 120) u126 126),Z6440,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z460,Z4370,(R Z7563 u64 64),Z460⟩,⟨Z1254,Z5115,Z1254,Z1254⟩,⟨(R u104 Z2074 104),(R Z5713 u120 120),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127),Z6696,(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127),(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z593,(R (R Z4688 u62 62) u126 126),Z7794,Z593⟩,⟨Z1418,Z5242,Z1418,Z1418⟩,⟨(R u109 Z2324 109),(R Z6026 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3555,(R Z6863 u44 44),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R (R Z6917 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4756,(R Z7850 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1447,(R Z5299 u120 120),Z1447,Z1447⟩,⟨(R u45 Z2395 45),Z6090,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z163,Z3883,(R (R Z7199 u16 16) u80 80),Z163⟩,⟨Z979,Z4863,Z979,Z979⟩,⟨Z1639,(R Z5447 u106 106),Z1639,Z1639⟩,⟨(R u49 Z2578 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z303,Z4220,(R (R Z7451 u16 16) u80 80),Z303⟩,⟨(R Z1143 u88 88),(R Z5037 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1861 104),(R Z5594 u120 120),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2927 113),(R Z6544 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z509 u106 106),Z4446,Z7623,(R Z509 u106 106)⟩,⟨Z1343,(R (R Z5146 u62 62) u126 126),Z1343,Z1343⟩,⟨Z2219,(R (R Z5781 u62 62) u126 126),Z2219,Z2219⟩,⟨Z3357,(R (R Z6749 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3712,(R Z6985 u44 44),(R u1 Z38 1)⟩,⟨(R Z747 u16 16),(R (R Z4782 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5334,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u104 Z2469 104),Z6148,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z186,(R Z4023 u106 106),(R (R Z7293 u16 16) u80 80),Z186⟩,⟨Z998,Z4911,Z998,Z998⟩,⟨Z1712,(R Z5477 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2616 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z340,Z4268,(R (R Z7481 u16 16) u80 80),Z340⟩,⟨(R Z1195 u88 88),Z5073,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1948 u40 40),(R Z5633 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6582,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z541,Z4516,(R Z7731 u64 64),Z541⟩,⟨Z1364,(R (R (R Z5188 u62 62) u120 120) u126 126),Z1364,Z1364⟩,⟨Z2241,Z5954,Z2241,Z2241⟩,⟨Z3437,(R (R Z6787 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R (R (R Z7075 u16 16) u44 44) u80 80),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4806 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1499 93),(R Z5366 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2512 113),Z6198,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z255,(R Z4108 u120 120),(R (R Z7400 u16 16) u80 80),Z255⟩,⟨Z1024,Z4953,Z1024,Z1024⟩,⟨(R Z1788 u39 39),(R (R Z5519 u62 62) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2680 u120 120) u124 124),Z6408,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u104 Z392 104),Z4326,(R Z7532 u44 44),(R u104 Z392 104)⟩,⟨(R u24 Z1212 24),(R Z5095 u106 106),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z5670 u62 62) u126 126),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z6656,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z561,(R Z4595 u106 106),(R Z7768 u64 64),Z561⟩,⟨Z1406,(R (R Z5220 u62 62) u126 126),Z1406,Z1406⟩,⟨(R (R u45 Z2312 45) u61 61),Z5994,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3496,(R Z6817 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3818,Z7140,(R u65 Z117 65)⟩,⟨Z930,(R Z4831 u106 106),Z930,Z930⟩,⟨(R u29 Z1556 29),Z5420,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2530 49),Z6256,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z285,Z4167,(R (R Z7421 u16 16) u80 80),Z285⟩,⟨(R u93 Z1076 93),Z4991,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1845 104),(R (R Z5549 u62 62) u126 126),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2785 u126 126),Z6494,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z472,Z4378,(R Z7587 u64 64),Z472⟩,⟨(R u93 Z1286 93),(R Z5120 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),(R (R Z5723 u62 62) u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z6708 u64 64),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z600,(R (R (R Z4715 u62 62) u120 120) u126 126),(R Z7820 u44 44),Z600⟩,⟨(R u60 Z1423 60),Z5249,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2329,Z6038,Z2329,Z2329⟩,⟨Z3570,(R (R Z6868 u44 44) u64 64),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R (R Z6936 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z693 u16 16),(R Z4761 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1456,Z5313,Z1456,Z1456⟩,⟨(R u109 Z2412 109),Z6108,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z167,Z3975,(R Z7220 u44 44),Z167⟩,⟨Z985,(R (R Z4885 u106 106) u120 120),Z985,Z985⟩,⟨(R Z1655 u80 80),(R (R Z5452 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2588 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z323 u39 39),Z4231,(R (R Z7458 u16 16) u80 80),(R Z323 u39 39)⟩,⟨(R Z1147 u88 88),(R Z5047 u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1868,(R Z5601 u106 106),Z1868,Z1868⟩,⟨(R u113 Z2939 113),Z6552,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z513,(R (R Z4464 u62 62) u126 126),(R Z7696 u64 64),Z513⟩,⟨Z1348,(R (R Z5155 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2224,(R (R (R Z5800 u62 62) u106 106) u126 126),Z2224,Z2224⟩,⟨Z3373,Z6758,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R Z7017 u44 44),(R u1 Z42 1)⟩,⟨(R Z771 u80 80),Z4787,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1487 93),Z5341,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2484 u80 80),Z6160,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z190,(R (R Z4043 u62 62) u126 126),(R (R (R Z7300 u16 16) u44 44) u80 80),Z190⟩,⟨(R u24 Z1002 24),Z4922,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1735,(R (R Z5490 u106 106) u120 120),Z1735,Z1735⟩,⟨(R u60 Z2645 60),Z6358,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4300 u120 120),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u103 Z344 103)⟩,⟨(R Z1199 u88 88),Z5078,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 Z1964 104),(R (R Z5645 u62 62) u126 126),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u63 Z3018 63),Z6590,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z545,(R Z4538 u120 120),(R Z7740 u64 64),Z545⟩,⟨Z1376,Z5197,Z1376,Z1376⟩,⟨Z2286,Z5962,Z2286,Z2286⟩,⟨Z3455,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R (R Z7079 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z905,Z4814,Z905,Z905⟩,⟨(R u29 Z1505 29),(R (R Z5371 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2516 113),Z6210,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z264,Z4124,(R (R Z7405 u16 16) u80 80),Z264⟩,⟨Z1031,(R (R Z4964 u62 62) u126 126),Z1031,Z1031⟩,⟨(R u103 Z1808 103),Z5527,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2708 113),Z6416,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4334,Z7537,(R u1 Z420 1)⟩,⟨(R u24 Z1216 24),Z5102,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z5678 u62 62) u126 126),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6666,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z565,(R (R Z4615 u62 62) u126 126),(R Z7779 u44 44),Z565⟩,⟨Z1410,Z5229,Z1410,Z1410⟩,⟨(R u109 Z2316 109),Z6006,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3503,Z6843,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3825,(R Z7154 u44 44),(R u65 Z127 65)⟩,⟨Z934,Z4839,Z934,Z934⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5427 u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2550 113),Z6270,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z289,(R (R Z4183 u62 62) u126 126),(R (R Z7438 u16 16) u80 80),Z289⟩,⟨Z1095,(R (R Z5000 u62 62) u126 126),Z1095,Z1095⟩,⟨(R u104 Z1849 104),(R Z5555 u120 120),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u63 Z2805 63),(R Z6508 u44 44),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z480,Z4400,Z7593,Z480⟩,⟨Z1304,(R (R Z5125 u62 62) u126 126),Z1304,Z1304⟩,⟨Z2156,(R Z5739 u120 120),Z2156,Z2156⟩,⟨Z3319,Z6731,Z3319,Z3319⟩⟩,⟨⟨Z607,Z4737,(R (R Z7826 u44 44) u64 64),Z607⟩,⟨Z1427,(R (R Z5256 u62 62) u126 126),Z1427,Z1427⟩,⟨(R u45 Z2334 45),Z6052,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3589,Z6875,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3615,Z6881,(R u1 Z7 1)⟩,⟨Z615,Z4746,(R (R Z7832 u44 44) u64 64),Z615⟩,⟨(R u60 Z1432 60),(R (R Z5266 u62 62) u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2364 109),(R Z6074 u44 44),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z141,Z3864,(R Z7172 u64 64),Z141⟩,⟨Z959,Z4849,Z959,Z959⟩,⟨(R u93 Z1581 93),(R Z5436 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2555 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z294,Z4196,(R (R (R Z7443 u16 16) u64 64) u80 80),Z294⟩,⟨Z1114,(R (R Z5010 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1854,(R (R Z5575 u62 62) u126 126),Z1854,Z1854⟩,⟨Z2841,Z6524,Z2841,Z2841⟩⟩,⟨⟨Z496,(R (R Z4414 u62 62) u126 126),Z7601,Z496⟩,⟨Z1327,Z5132,Z1327,Z1327⟩,⟨Z2189,(R Z5757 u120 120),Z2189,Z2189⟩,⟨Z3327,Z6739,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3671,(R (R Z6942 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z719 u80 80),Z4770,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1465 u124 124),Z5318,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z6128,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z176,Z3992,Z7260,Z176⟩,⟨Z991,(R (R Z4896 u62 62) u126 126),Z991,Z991⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5462 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4248 u62 62) u126 126),(R (R (R Z7471 u16 16) u44 44) u80 80),(R u103 Z330 103)⟩,⟨(R u24 Z1157 24),Z5060,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5612,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6562,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z522,(R Z4488 u106 106),(R Z7715 u44 44),Z522⟩,⟨Z1355,(R Z5172 u106 106),Z1355,Z1355⟩,⟨Z2232,(R (R Z5839 u106 106) u120 120),Z2232,Z2232⟩,⟨Z3413,Z6775,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,Z7058,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4795 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1492 93),Z5352,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),Z6178,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4062,Z7323,(R u1 Z195 1)⟩,⟨(R u24 Z1007 24),(R (R Z4935 u62 62) u126 126),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1761,(R (R Z5501 u62 62) u126 126),Z1761,Z1761⟩,⟨Z2664,(R Z6374 u44 44),Z2664,Z2664⟩⟩,⟨⟨Z354,Z4317,Z7495,Z354⟩,⟨(R u24 Z1205 24),(R (R Z5086 u62 62) u126 126),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5657,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R Z3049 u124 124),(R Z6632 u44 44),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z551,(R (R Z4548 u62 62) u126 126),(R (R Z7753 u44 44) u64 64),Z551⟩,⟨Z1391,Z5209,Z1391,Z1391⟩,⟨(R Z2293 u124 124),Z5974,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3465,Z6802,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,Z7097,(R u1 Z100 1)⟩,⟨Z921,Z4821,Z921,Z921⟩,⟨(R u93 Z1529 93),(R (R (R Z5401 u62 62) u106 106) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2522,Z6226,Z2522,Z2522⟩⟩,⟨⟨Z275,Z4136,(R (R Z7413 u16 16) u80 80),Z275⟩,⟨Z1039,(R (R Z4977 u62 62) u126 126),Z1039,Z1039⟩,⟨Z1821,(R Z5535 u106 106),Z1821,Z1821⟩,⟨Z2757,Z6430,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4362 u62 62) u126 126),Z7554,(R u65 Z447 65)⟩,⟨(R u24 Z1221 24),Z5109,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u104 Z2067 104),(R (R Z5700 u62 62) u126 126),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6678,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R (R Z4668 u62 62) u106 106) u126 126),Z7788,(R (R Z588 u16 16) u44 44)⟩,⟨Z1415,Z5238,Z1415,Z1415⟩,⟨(R u109 Z2321 109),Z6016,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3546,Z6853,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R (R Z6902 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4752,(R Z7842 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1442,Z5279,Z1442,Z1442⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6082,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z160,Z3880,(R (R (R Z7195 u16 16) u44 44) u80 80),Z160⟩,⟨Z968,(R Z4855 u120 120),Z968,Z968⟩,⟨(R u93 Z1593 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2575,(R (R Z6306 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z298,Z4206,(R (R Z7448 u16 16) u80 80),Z298⟩,⟨Z1139,(R Z5022 u106 106),Z1139,Z1139⟩,⟨Z1858,Z5587,Z1858,Z1858⟩,⟨Z2893,Z6534,Z2893,Z2893⟩⟩,⟨⟨Z506,Z4432,(R Z7616 u44 44),Z506⟩,⟨Z1335,(R Z5141 u106 106),Z1335,Z1335⟩,⟨Z2215,(R (R (R Z5772 u62 62) u106 106) u126 126),Z2215,Z2215⟩,⟨Z3351,Z6745,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3707,Z6956,Z35⟩,⟨Z724,Z4775,Z724,Z724⟩,⟨(R u29 Z1473 29),Z5328,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R Z6142 u44 44),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z182,Z4006,(R Z7275 u44 44),Z182⟩,⟨(R u24 Z995 24),Z4907,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5471 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z334,Z4260,(R (R Z7476 u16 16) u80 80),Z334⟩,⟨Z1187,Z5067,Z1187,Z1187⟩,⟨Z1944,Z5620,Z1944,Z1944⟩,⟨(R (R Z2997 u106 106) u126 126),(R Z6576 u44 44),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z534,(R (R Z4507 u62 62) u126 126),(R Z7722 u64 64),Z534⟩,⟨Z1359,(R Z5179 u120 120),Z1359,Z1359⟩,⟨Z2238,(R (R Z5855 u62 62) u126 126),Z2238,Z2238⟩,⟨Z3427,(R (R Z6783 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R (R Z7069 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4802,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1496 93),(R Z5359 u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),Z6190,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4084,(R (R Z7382 u44 44) u64 64),(R u65 Z232 65)⟩,⟨Z1018,(R Z4948 u120 120),Z1018,Z1018⟩,⟨Z1774,Z5515,Z1774,Z1774⟩,⟨(R Z2677 u120 120),Z6386,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z380,Z4322,Z7517,Z380⟩,⟨(R u24 Z1209 24),Z5091,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5666,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u60 Z3056 60),(R Z6644 u44 44),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z557,(R (R Z4583 u62 62) u126 126),(R Z7762 u64 64),Z557⟩,⟨Z1401,(R Z5215 u106 106),Z1401,Z1401⟩,⟨(R u45 Z2302 45),Z5988,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3491,Z6809,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R Z7127 u64 64),(R u1 Z104 1)⟩,⟨Z926,Z4827,Z926,Z926⟩,⟨Z1553,(R (R Z5410 u62 62) u126 126),Z1553,Z1553⟩,⟨(R u49 Z2526 49),Z6244,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z282,Z4152,(R (R Z7418 u16 16) u80 80),Z282⟩,⟨(R u29 Z1044 29),Z4986,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5540 u62 62) u126 126),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6444,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z465,Z4372,(R Z7565 u64 64),Z465⟩,⟨(R u29 Z1255 29),Z5116,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u104 Z2082 104) u120 120),(R (R Z5715 u62 62) u126 126),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127),(R Z6698 u64 64),(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127),(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z594,(R (R Z4703 u62 62) u126 126),(R Z7795 u64 64),Z594⟩,⟨Z1419,(R Z5243 u120 120),Z1419,Z1419⟩,⟨(R u109 Z2325 109),(R Z6028 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3563,(R Z6864 u44 44),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R (R Z6932 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4757,(R Z7851 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1450,(R (R Z5301 u62 62) u126 126),Z1450,Z1450⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6094,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z164,Z3885,(R (R (R Z7201 u16 16) u64 64) u80 80),Z164⟩,⟨Z980,(R (R Z4866 u62 62) u126 126),Z980,Z980⟩,⟨Z1645,Z5448,Z1645,Z1645⟩,⟨(R u49 Z2579 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z308,(R Z4226 u106 106),(R (R (R Z7452 u16 16) u64 64) u80 80),Z308⟩,⟨(R Z1144 u88 88),(R (R (R Z5040 u62 62) u106 106) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1862 104),(R (R Z5596 u62 62) u126 126),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2928 113),Z6546,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4456 u120 120),(R Z7626 u64 64),(R Z510 u106 106)⟩,⟨Z1344,Z5148,Z1344,Z1344⟩,⟨Z2220,(R (R (R Z5784 u62 62) u120 120) u126 126),Z2220,Z2220⟩,⟨Z3359,Z6750,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R Z6994 u44 44),(R u1 Z39 1)⟩,⟨(R Z748 u16 16),Z4784,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1484 93),Z5335,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u104 Z2472 104),Z6150,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z187,(R Z4034 u120 120),(R (R Z7294 u16 16) u80 80),Z187⟩,⟨Z999,Z4915,Z999,Z999⟩,⟨Z1723,(R (R Z5479 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u113 Z2617 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4270,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u103 Z341 103)⟩,⟨(R Z1196 u88 88),Z5074,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 Z1951 104),(R (R (R Z5636 u62 62) u106 106) u126 126),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6584,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z542,(R Z4527 u106 106),(R Z7732 u64 64),Z542⟩,⟨Z1368,Z5193,Z1368,Z1368⟩,⟨Z2273,Z5956,Z2273,Z2273⟩,⟨Z3451,(R (R Z6788 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R (R Z7076 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z883,(R Z4809 u120 120),Z883,Z883⟩,⟨(R u29 Z1501 29),Z5367,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2513 113),Z6200,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z261,(R (R Z4114 u62 62) u126 126),(R (R Z7401 u16 16) u80 80),Z261⟩,⟨Z1025,Z4957,Z1025,Z1025⟩,⟨Z1789,Z5521,Z1789,Z1789⟩,⟨(R u49 Z2682 49),Z6410,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4330,Z7534,(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1213 24),Z5096,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u103 Z2022 103),(R Z5673 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6658,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z562,(R Z4596 u106 106),(R Z7776 u44 44),Z562⟩,⟨Z1407,Z5223,Z1407,Z1407⟩,⟨(R u109 Z2313 109),Z5996,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3498,Z6834,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3821,Z7143,(R u65 Z118 65)⟩,⟨Z931,Z4833,Z931,Z931⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5421,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2531 49),Z6258,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z286,Z4171,(R (R (R Z7422 u16 16) u64 64) u80 80),Z286⟩,⟨(R u93 Z1077 93),Z4992,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1846,(R Z5552 u106 106),Z1846,Z1846⟩,⟨(R (R Z2786 u120 120) u126 126),Z6496,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z475,Z4384,Z7588,Z475⟩,⟨(R u93 Z1292 93),Z5121,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),(R Z5732 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z6712 u64 64),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z601,(R (R (R Z4716 u62 62) u120 120) u126 126),(R Z7821 u44 44),Z601⟩,⟨Z1424,(R Z5251 u106 106),Z1424,Z1424⟩,⟨(R u45 Z2330 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3572,Z6869,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R (R Z6937 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z694 u16 16),(R Z4764 u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1461 u124 124),Z5314,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6110 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z172,Z3979,Z7243,Z172⟩,⟨Z986,(R (R (R Z4887 u62 62) u106 106) u126 126),Z986,Z986⟩,⟨(R (R Z1656 u80 80) u88 88),Z5455,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),(R (R (R Z6321 u16 16) u44 44) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z324 u39 39),Z4232,(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z324 u39 39)⟩,⟨Z1148,(R (R Z5049 u62 62) u126 126),Z1148,Z1148⟩,⟨(R u45 Z1879 45),Z5602,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2942,Z6554,Z2942,Z2942⟩⟩,⟨⟨Z515,Z4472,(R Z7698 u44 44),Z515⟩,⟨Z1349,(R Z5158 u106 106),Z1349,Z1349⟩,⟨Z2225,(R Z5803 u120 120),Z2225,Z2225⟩,⟨Z3375,Z6759,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R Z7019 u44 44),(R u1 Z43 1)⟩,⟨(R Z772 u80 80),Z4788,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1488 93),(R Z5345 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2490 49),Z6164,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z191,(R (R Z4044 u62 62) u126 126),(R (R Z7301 u16 16) u80 80),Z191⟩,⟨Z1003,Z4924,Z1003,Z1003⟩,⟨Z1736,(R (R (R Z5492 u62 62) u106 106) u126 126),Z1736,Z1736⟩,⟨(R u60 Z2646 60),Z6360,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4306 u62 62) u126 126),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u103 Z345 103)⟩,⟨Z1200,Z5079,Z1200,Z1200⟩,⟨(R u104 Z1965 104),(R (R (R Z5648 u62 62) u120 120) u126 126),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3045,Z6592,Z3045,Z3045⟩⟩,⟨⟨Z546,(R Z4539 u120 120),(R Z7748 u44 44),Z546⟩,⟨Z1380,(R Z5201 u106 106),Z1380,Z1380⟩,⟨(R (R Z2289 u106 106) u124 124),Z5964,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3458,Z6793,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3774,(R (R Z7080 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z906,Z4815,Z906,Z906⟩,⟨(R u29 Z1506 29),Z5377,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2517 113),Z6212,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z265,Z4126,(R (R Z7406 u16 16) u80 80),Z265⟩,⟨Z1035,Z4968,Z1035,Z1035⟩,⟨(R u103 Z1809 103),(R Z5528 u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2714 113),(R Z6422 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4336,(R Z7538 u64 64),(R u65 Z434 65)⟩,⟨(R u24 Z1217 24),Z5103,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R (R Z5691 u62 62) u106 106) u126 126),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6668,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z567,(R (R Z4616 u62 62) u126 126),(R Z7780 u44 44),Z567⟩,⟨Z1411,Z5230,Z1411,Z1411⟩,⟨(R u109 Z2317 109),Z6008,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3505,(R Z6847 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R (R Z7157 u44 44) u64 64),(R u65 Z128 65)⟩,⟨Z936,(R Z4842 u106 106),Z936,Z936⟩,⟨(R u29 Z1567 29),(R (R Z5429 u62 62) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2551 113),Z6272,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z290,(R (R Z4184 u62 62) u126 126),(R (R Z7439 u16 16) u80 80),Z290⟩,⟨(R u24 Z1098 24),Z5002,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u104 Z1850 104),(R (R Z5557 u62 62) u126 126),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2810 u39 39),Z6510,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z483,(R Z4405 u120 120),Z7595,Z483⟩,⟨Z1307,Z5127,Z1307,Z1307⟩,⟨(R Z2158 u44 44),(R (R Z5741 u62 62) u126 126),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3320,Z6732,Z3320,Z3320⟩⟩,⟨⟨Z611,Z4738,(R Z7828 u44 44),Z611⟩,⟨(R u60 Z1428 60),Z5259,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2336 45),Z6058,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3591,(R Z6877 u64 64),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R Z6882 u64 64),(R u1 Z8 1)⟩,⟨(R Z616 u80 80),(R Z4747 u120 120),(R Z7836 u64 64),(R Z616 u80 80)⟩,⟨(R u60 Z1433 60),Z5272,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R Z2381 u106 106) u126 126),(R Z6076 u44 44),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z152,Z3866,(R (R Z7189 u16 16) u80 80),Z152⟩,⟨Z960,Z4850,Z960,Z960⟩,⟨(R u93 Z1582 93),Z5437,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2556 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z295,Z4198,(R (R Z7444 u16 16) u80 80),Z295⟩,⟨Z1127,(R Z5014 u106 106),Z1127,Z1127⟩,⟨(R u104 Z1855 104),(R Z5577 u120 120),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u24 Z2844 24),Z6528,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z497,(R (R Z4415 u62 62) u126 126),(R Z7604 u64 64),Z497⟩,⟨Z1330,Z5133,Z1330,Z1330⟩,⟨Z2209,(R (R Z5759 u62 62) u126 126),Z2209,Z2209⟩,⟨Z3328,(R Z6741 u44 44),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,(R (R Z6943 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z720 u80 80),Z4771,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1468 29),Z5322,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z6130,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩⟩,⟨⟨Z178,Z3994,Z7263,Z178⟩,⟨Z992,(R (R (R Z4899 u62 62) u120 120) u126 126),Z992,Z992⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5464,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z331,Z4254,(R (R (R Z7472 u16 16) u44 44) u80 80),Z331⟩,⟨(R u24 Z1158 24),Z5061,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1924,(R Z5613 u120 120),Z1924,Z1924⟩,⟨(R (R Z2994 u124 124) u126 126),Z6564,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z524,Z4492,(R Z7716 u44 44),Z524⟩,⟨Z1356,(R Z5173 u106 106),Z1356,Z1356⟩,⟨Z2235,(R (R (R Z5841 u62 62) u106 106) u126 126),Z2235,Z2235⟩,⟨Z3417,(R (R Z6779 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,Z7059,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4797 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1493 93),(R Z5356 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),Z6180,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z218,Z4066,Z7330,Z218⟩,⟨(R u24 Z1008 24),Z4938,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1762 u106 106),(R (R (R Z5504 u62 62) u120 120) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2670,Z6378,Z2670,Z2670⟩⟩,⟨⟨(R u24 Z356 24),Z4318,Z7498,(R u24 Z356 24)⟩,⟨(R u24 Z1206 24),Z5088,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5658,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6636 u44 44),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z554,Z4555,Z7754,Z554⟩,⟨Z1394,Z5210,Z1394,Z1394⟩,⟨(R (R Z2294 u106 106) u124 124),Z5978,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3467,Z6803,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3803,Z7098,(R u1 Z101 1)⟩,⟨Z922,(R Z4822 u120 120),Z922,Z922⟩,⟨(R u93 Z1531 93),Z5403,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2523 49),(R Z6232 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z276,Z4138,(R (R Z7414 u16 16) u80 80),Z276⟩,⟨(R Z1040 u88 88),Z4979,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1822,Z5536,Z1822,Z1822⟩,⟨Z2770,Z6434,Z2770,Z2770⟩⟩,⟨⟨Z455,(R (R Z4363 u62 62) u126 126),(R Z7556 u64 64),Z455⟩,⟨(R u24 Z1222 24),(R Z5111 u120 120),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u104 Z2069 104),(R (R (R Z5703 u62 62) u120 120) u126 126),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6680,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4686 u62 62) u126 126),(R Z7790 u64 64),(R (R Z590 u16 16) u44 44)⟩,⟨Z1416,(R Z5240 u106 106),Z1416,Z1416⟩,⟨(R u109 Z2322 109),Z6020,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3547,Z6854,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R Z6910 u44 44),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4754,(R Z7845 u64 64),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1444,(R (R Z5283 u62 62) u126 126),Z1444,Z1444⟩,⟨(R u45 Z2386 45),Z6086,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z161,Z3881,(R (R Z7196 u16 16) u80 80),Z161⟩,⟨Z970,(R (R Z4857 u62 62) u126 126),Z970,Z970⟩,⟨Z1606,Z5443,Z1606,Z1606⟩,⟨(R u49 Z2576 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z299,Z4208,(R (R Z7449 u16 16) u80 80),Z299⟩,⟨Z1140,Z5023,Z1140,Z1140⟩,⟨Z1859,Z5588,Z1859,Z1859⟩,⟨(R u49 Z2895 49),Z6536,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z507 u106 106),Z4433,Z7620,(R Z507 u106 106)⟩,⟨Z1336,Z5142,Z1336,Z1336⟩,⟨Z2217,Z5774,Z2217,Z2217⟩,⟨Z3352,Z6746,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,(R Z6958 u64 64),(R u1 Z36 1)⟩,⟨(R Z745 u16 16),(R Z4777 u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1475 29),Z5329,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R Z6144 u44 44),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z184,Z4010,Z7280,Z184⟩,⟨(R u24 Z996 24),Z4908,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5474 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4265,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u103 Z335 103)⟩,⟨Z1192,(R Z5069 u120 120),Z1192,Z1192⟩,⟨(R Z1945 u40 40),(R Z5621 u120 120),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6578,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z536,(R (R Z4508 u62 62) u126 126),(R Z7726 u64 64),Z536⟩,⟨Z1360,(R (R Z5181 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2239,(R (R (R Z5858 u62 62) u120 120) u126 126),Z2239,Z2239⟩,⟨Z3433,(R (R Z6784 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R (R Z7071 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4803,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1497 93),(R (R Z5361 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),Z6192,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z244,(R Z4095 u106 106),(R Z7394 u64 64),Z244⟩,⟨Z1019,(R (R Z4950 u62 62) u126 126),Z1019,Z1019⟩,⟨(R Z1786 u39 39),Z5516,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2678 u124 124),Z6392,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u104 Z383 104),Z4324,(R Z7521 u64 64),(R u104 Z383 104)⟩,⟨(R u24 Z1210 24),Z5092,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5667,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u60 Z3061 60),(R Z6648 u44 44),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z559,(R (R Z4584 u62 62) u126 126),(R Z7765 u64 64),Z559⟩,⟨Z1402,Z5217,Z1402,Z1402⟩,⟨(R u45 Z2305 45),Z5990,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3493,(R Z6811 u44 44),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,(R Z7136 u64 64),(R u65 Z115 65)⟩,⟨Z927,Z4828,Z927,Z927⟩,⟨(R u29 Z1554 29),(R (R (R Z5413 u62 62) u120 120) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),Z6252,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z283,Z4155,(R (R Z7419 u16 16) u80 80),Z283⟩,⟨Z1065,(R Z4987 u120 120),Z1065,Z1065⟩,⟨(R (R Z1840 u40 40) u44 44),Z5546,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R Z2783 u120 120),(R Z6446 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z466,Z4374,(R Z7581 u44 44),Z466⟩,⟨Z1278,Z5117,Z1278,Z1278⟩,⟨Z2083,Z5719,Z2083,Z2083⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z6700 u64 64),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z595,(R (R Z4704 u62 62) u126 126),(R Z7796 u64 64),Z595⟩,⟨(R u60 Z1420 60),(R (R Z5245 u62 62) u126 126),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2326 109),Z6030,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3564,(R Z6865 u44 44),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R (R Z6933 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4758,(R Z7852 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1451,(R (R Z5305 u62 62) u126 126),Z1451,Z1451⟩,⟨(R u109 Z2409 109),Z6102,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z165,Z3886,(R Z7208 u44 44),Z165⟩,⟨Z983,(R (R Z4874 u62 62) u126 126),Z983,Z983⟩,⟨(R (R Z1653 u80 80) u88 88),Z5449,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),(R (R Z6313 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z317,(R Z4227 u106 106),(R (R (R Z7454 u16 16) u44 44) u80 80),Z317⟩,⟨(R Z1145 u88 88),(R Z5043 u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z1863 104),Z5598,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2933 113),Z6548,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4462 u62 62) u126 126),(R Z7629 u64 64),(R Z511 u106 106)⟩,⟨Z1345,(R Z5150 u106 106),Z1345,Z1345⟩,⟨Z2222,(R Z5797 u106 106),Z2222,Z2222⟩,⟨Z3368,Z6751,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R Z7002 u44 44),(R u1 Z40 1)⟩,⟨Z750,Z4785,Z750,Z750⟩,⟨(R u93 Z1485 93),(R Z5336 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u104 Z2475 104),Z6154,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z188,(R Z4036 u120 120),(R (R Z7297 u16 16) u80 80),Z188⟩,⟨(R u24 Z1000 24),Z4916,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1725,(R Z5488 u106 106),Z1725,Z1725⟩,⟨Z2626,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u103 Z342 103),Z4276,(R (R Z7484 u16 16) u80 80),(R u103 Z342 103)⟩,⟨(R Z1197 u88 88),Z5075,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 Z1962 104),(R Z5639 u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6586,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z543,(R Z4528 u106 106),(R Z7734 u44 44),Z543⟩,⟨Z1369,Z5194,Z1369,Z1369⟩,⟨Z2275,Z5958,Z2275,Z2275⟩,⟨Z3452,(R (R Z6789 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z87,Z3764,(R (R Z7077 u16 16) u80 80),Z87⟩,⟨Z894,(R (R Z4811 u62 62) u126 126),Z894,Z894⟩,⟨(R u29 Z1502 29),Z5368,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2514 113),(R Z6206 u44 44),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z262,(R (R Z4115 u62 62) u126 126),(R (R Z7402 u16 16) u80 80),Z262⟩,⟨Z1029,(R Z4959 u106 106),Z1029,Z1029⟩,⟨(R Z1791 u39 39),(R Z5525 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2694 49),Z6412,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z406,Z4332,Z7535,Z406⟩,⟨(R u24 Z1214 24),(R Z5098 u120 120),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u103 Z2029 103),Z5674,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6660,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z563,(R Z4607 u120 120),(R Z7777 u44 44),Z563⟩,⟨Z1408,Z5224,Z1408,Z1408⟩,⟨(R u109 Z2314 109),(R Z6002 u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3500,(R Z6838 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R Z7144 u64 64),(R u65 Z125 65)⟩,⟨Z932,(R (R Z4836 u62 62) u126 126),Z932,Z932⟩,⟨(R u29 Z1564 29),Z5422,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),Z6260,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z287,(R Z4176 u120 120),(R (R Z7435 u16 16) u80 80),Z287⟩,⟨(R u93 Z1082 93),Z4996,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,Z5553,Z1847,Z1847⟩,⟨Z2787,Z6498,Z2787,Z2787⟩⟩,⟨⟨Z476,Z4388,(R Z7590 u44 44),Z476⟩,⟨(R u93 Z1293 93),Z5122,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),(R (R Z5734 u106 106) u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3317,(R (R Z6716 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z605,Z4733,(R (R Z7822 u44 44) u64 64),Z605⟩,⟨Z1425,Z5252,Z1425,Z1425⟩,⟨(R u45 Z2331 45),Z6046,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3575,Z6871,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R (R (R Z6939 u16 16) u44 44) u80 80),(R u65 Z27 65)⟩,⟨(R Z695 u16 16),(R (R Z4766 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1462 u124 124),Z5315,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2421 109),Z6114,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z173,Z3983,Z7245,Z173⟩,⟨Z988,Z4889,Z988,Z988⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5457 u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z325 u39 39),(R Z4240 u120 120),(R (R (R Z7468 u16 16) u44 44) u80 80),(R Z325 u39 39)⟩,⟨(R u24 Z1149 24),(R (R (R Z5052 u62 62) u120 120) u126 126),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u45 Z1880 45),Z5603,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2946,Z6556,Z2946,Z2946⟩⟩,⟨⟨Z517,Z4476,(R Z7704 u64 64),Z517⟩,⟨Z1352,Z5159,Z1352,Z1352⟩,⟨Z2229,(R (R Z5805 u62 62) u126 126),Z2229,Z2229⟩,⟨Z3382,Z6760,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R Z7033 u64 64),(R u1 Z44 1)⟩,⟨(R Z773 u80 80),Z4789,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1489 93),Z5347,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2491 49),Z6170,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z192,Z4051,(R (R Z7302 u16 16) u80 80),Z192⟩,⟨Z1004,Z4926,Z1004,Z1004⟩,⟨Z1737,(R Z5495 u120 120),Z1737,Z1737⟩,⟨Z2647,Z6362,Z2647,Z2647⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4308 u62 62) u126 126),Z7490,(R u103 Z346 103)⟩,⟨(R u24 Z1202 24),(R Z5081 u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u104 Z1966 104),Z5653,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6596,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z547,(R (R Z4545 u62 62) u126 126),(R Z7749 u44 44),Z547⟩,⟨Z1382,Z5203,Z1382,Z1382⟩,⟨(R Z2290 u106 106),Z5968,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3460,Z6797,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨Z907,Z4816,Z907,Z907⟩,⟨(R u29 Z1508 29),(R Z5378 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2518 113),Z6214,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z267,Z4130,(R (R Z7408 u16 16) u80 80),Z267⟩,⟨(R Z1036 u88 88),(R Z4972 u106 106),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 Z1810 103),(R (R Z5530 u62 62) u126 126),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2731,(R Z6424 u44 44),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),Z4346,(R Z7547 u44 44),(R u65 Z440 65)⟩,⟨(R u24 Z1218 24),Z5104,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5693,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6672 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z568,(R Z4651 u106 106),(R (R Z7781 u44 44) u64 64),Z568⟩,⟨Z1412,(R (R Z5233 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u109 Z2318 109),Z6010,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3506,(R Z6849 u44 44),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R Z7166 u64 64),(R u65 Z129 65)⟩,⟨Z941,Z4844,Z941,Z941⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5432,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2552 113),Z6278,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z291,Z4190,(R (R Z7440 u16 16) u80 80),Z291⟩,⟨(R u24 Z1107 24),Z5003,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u104 Z1851 104),(R Z5566 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u103 Z2829 103),Z6512,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z486,(R Z4406 u120 120),(R Z7596 u64 64),Z486⟩,⟨Z1321,Z5128,Z1321,Z1321⟩,⟨(R Z2159 u44 44),(R Z5743 u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3321,(R (R Z6733 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R Z612 u80 80),Z4739,(R (R Z7829 u44 44) u64 64),(R Z612 u80 80)⟩,⟨(R u60 Z1429 60),(R Z5261 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2338 45),Z6062,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3596,Z6878,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33238 ok33238)
