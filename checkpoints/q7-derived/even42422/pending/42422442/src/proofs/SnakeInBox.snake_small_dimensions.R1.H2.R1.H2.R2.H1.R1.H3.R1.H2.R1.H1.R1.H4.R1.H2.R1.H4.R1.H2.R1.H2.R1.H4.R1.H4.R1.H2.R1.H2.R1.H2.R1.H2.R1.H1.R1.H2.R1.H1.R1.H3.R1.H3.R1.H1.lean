import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s34940 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 16510779510) (lf 57349)) (node (lf 48932092846101) (lf 100066497396790) (lf 48932092846101) (lf 48932092846101)) (node (lf 11584834534455200006170) (lf 86865713889310) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1108003719927611542) (lf 7231790284410349322248) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 1122313) (lf 3162443) (lf 1044942877501489220) (lf 1122313)) (node (lf 125906229502117) (lf 711647908646338576) (lf 125906229502117) (lf 125906229502117)) (node (lf 918844288368394372) (lf 1008906378532012072) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892581) (lf 8560262102494514708488) (lf 1892581) (lf 1892581))) (node (node (lf 7526974222789667537028) (lf 3383707) (lf 8707836094666878156880) (lf 7526974222789667537028)) (node (lf 8707709976289488486564) (lf 6715317487938654404632) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 7896107282434980642868) (lf 1663051) (lf 1663051)) (node (lf 15638233288) (lf 114359142055956) (lf 15638233288) (lf 15638233288))) (node (node (lf 15944596496403) (lf 85766403784732) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002839869819446395028) (lf 963853890657894424) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 44535388905489) (lf 96767426330644) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880279) (lf 129753513033766) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1597579) (lf 3227941) (lf 134152231092260) (lf 1597579)) (node (lf 972861642219094152) (lf 7516717091) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 532541) (lf 783713200876404766) (lf 532541) (lf 532541)) (node (lf 729113) (lf 130851011411976) (lf 729113) (lf 729113))) (node (node (lf 110511187370119) (lf 3424599) (lf 1108013063494090856) (lf 110511187370119)) (node (lf 1035927981061849222) (lf 918813493921382416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646665) (lf 783720897457799212) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 108861046964236) (lf 7315726437) (lf 7315726437))) (node (node (lf 87420906365063) (lf 900799095143686160) (lf 140753864818792) (lf 87420906365063)) (node (lf 105015240155279) (lf 8264852997332330070040) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928820162629) (lf 918834387058524214) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 8560226080294565445652) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 810733705035423890) (lf 810734798842003486) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 105015777091751) (lf 85766202261532) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101206729) (lf 13288824902) (lf 15101206729) (lf 15101206729)) (node (lf 25502253116) (lf 108863999754296) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 9076689887159191650340) (lf 10000343173)) (node (lf 1279055281468424204) (lf 1008918473160097859) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4228309023) (lf 7896026205547059920926) (lf 4228309023) (lf 4228309023)) (node (lf 1810643) (lf 1153012773199069192) (lf 1810643) (lf 1810643))) (node (node (lf 13624254603) (lf 3228003) (lf 7969885260326791331908) (lf 13624254603)) (node (lf 7181017131) (lf 810727102059282448) (lf 7181017131) (lf 7181017131)) (node (lf 57729259970569) (lf 900814490990870572) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 1098968478427414540) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898509) (lf 89620398538776) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318457409680) (lf 774702706307989528) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912724033677) (lf 918844282663174216) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 135249997512726) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546408279781031942) (lf 94568939094056) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 31339772813337) (lf 783712104586002460) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973254165) (lf 1044925283906158628) (lf 5973254165) (lf 5973254165)) (node (lf 3219847) (lf 135253084520516) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 3473729) (lf 7305739406784581795878) (lf 2617368583)) (node (lf 104464276209806) (lf 6715299469142098378768) (lf 104464276209806) (lf 104464276209806)) (node (lf 614467) (lf 963857189192777758) (lf 614467) (lf 614467)) (node (lf 193520556818520) (lf 7969876220142187741192) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 95117487743115) (lf 3252619) (lf 1153049061109858372) (lf 95117487743115)) (node (lf 97318390292645) (lf 79172353916944) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311039013061) (lf 7527172397661583638574) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781959) (lf 107761669537806) (lf 16577781959) (lf 16577781959))) (node (node (lf 792713258540826760) (lf 1008889885857701912) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 31339638464533) (lf 819738699360550936) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027415695) (lf 134150821576712) (lf 14027415695) (lf 14027415695)) (node (lf 16577880275) (lf 107763145932836) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145159) (lf 1008900880973979692) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543129) (lf 1008892084880932892) (lf 4362543129) (lf 4362543129)) (node (lf 103367511405016791359471638) (lf 1044942876092203076) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178765) (lf 129756868477016) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 6789149506826970382372) (lf 77978150488493595035746308)) (node (lf 10330573028832560971784) (lf 1008906383028650038) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548443) (lf 1008893184392364062) (lf 1548443) (lf 1548443)) (node (lf 729175) (lf 82472499068936) (lf 729175) (lf 729175))) (node (node (lf 40133852209159) (lf 3490125) (lf 1062958375522631750) (lf 40133852209159)) (node (lf 1026919682161262724) (lf 6715326490739862650896) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 117653516058664) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 1099005861554880520) (lf 1876131) (lf 1876131))) (node (node (lf 7527046286980976582788) (lf 878287698908119056) (lf 1099005866386718800) (lf 7527046286980976582788)) (node (lf 8707709976289488437388) (lf 7895909108658213191704) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679563) (lf 963869283820683316) (lf 1679563) (lf 1679563)) (node (lf 15906726059) (lf 16375775252) (lf 15906726059) (lf 15906726059))) (node (node (lf 3556974613) (lf 918820090991370268) (lf 3556974613) (lf 3556974613)) (node (lf 31339772796967) (lf 6420178592157042720796) (lf 31339772796967) (lf 31339772796967)) (node (lf 62128917192777) (lf 738672804676984854) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577650871) (lf 12349472824) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1089541) (lf 3211559) (lf 7969822192339821985828) (lf 1089541)) (node (lf 972878684850651272) (lf 918844288233209928) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094009373) (lf 8264925058224903012382) (lf 4094009373) (lf 4094009373)) (node (lf 123709622509721) (lf 6125057697579801018376) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 110511187435657) (lf 3440987) (lf 134156391940206) (lf 110511187435657)) (node (lf 57727112241189) (lf 6715389541134645952528) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 8264952087519248678956) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 129751768203276) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671497359) (lf 963849490866135056) (lf 10671497359) (lf 10671497359)) (node (lf 131403384971407) (lf 83567179005976) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124497688531386436) (lf 918844280247222336) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 130307833233580) (lf 90170020102166) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1237015) (lf 900806791724818462) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 1008892084880736284) (lf 135802102669463) (lf 135802102669463)) (node (lf 114912724066449) (lf 15570526312) (lf 114912724066449) (lf 114912724066449)) (node (lf 17249001711) (lf 129754720993336) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 9076770951952484466724) (lf 11074117765)) (node (lf 990895282651873428) (lf 1008923977362178134) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564855) (lf 918821190502973470) (lf 1564855) (lf 1564855)) (node (lf 1728667) (lf 936845488643768328) (lf 1728667) (lf 1728667))) (node (node (lf 1155085) (lf 3309929) (lf 1153030369411907652) (lf 1155085)) (node (lf 11745452171) (lf 8264952072126085890064) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 1008900882047959084) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927751) (lf 7969876222341210996748) (lf 7449927751) (lf 7449927751))) (node (node (lf 1225023080250851336) (lf 810731499300347928) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 7717953587) (lf 7379481339386699038744) (lf 7717953587) (lf 7717953587)) (node (lf 130306960629957) (lf 8265105227498765598796) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946257) (lf 8560027923010472411158) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 87421443301511) (lf 10939269160) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543159) (lf 7527082315773431414812) (lf 4362543159) (lf 4362543159)) (node (lf 186922480205844) (lf 972868789379727398) (lf 186922480205844) (lf 186922480205844)) (node (lf 3350935) (lf 127556637229126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 8707908129171172032550) (lf 4765048839)) (node (lf 352291) (lf 7895891089861657165840) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 963864884028997672) (lf 1663171) (lf 1663171)) (node (lf 141302345474265) (lf 1153029265873731592) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 112711552835723) (lf 3449251) (lf 8560226107782356140102) (lf 112711552835723)) (node (lf 130303739125925) (lf 900799097828081680) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502109321) (lf 8265060175009817395246) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584161895) (lf 127552879132686) (lf 7584161895) (lf 7584161895))) (node (node (lf 936845489248256136) (lf 107212585173016) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 101716973740181) (lf 900803493190172696) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040681671) (lf 96767426265100) (lf 16040681671) (lf 16040681671)) (node (lf 16443654372) (lf 127554355527716) (lf 16443654372) (lf 16443654372))) (node (node (lf 7896026202252887867526) (lf 900827139535339566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717040857240) (lf 8265042150715703230492) (lf 101717040857240) (lf 101717040857240)) (node (lf 119311441748119) (lf 1044953871208480856) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211535) (lf 17181638744) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 8560036937906308562980) (lf 1335429)) (node (lf 101715094462601) (lf 109962102112320) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466539) (lf 774706001621647390) (lf 1466539) (lf 1466539)) (node (lf 53332287348761) (lf 11812274184) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 79790579942186610048679940) (lf 3342673) (lf 134154378674256) (lf 79790579942186610048679940)) (node (lf 88858040197222780681601030) (lf 7895918111459421437968) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 963880277192015912) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 6051198665889813790732) (lf 1892515) (lf 1892515))) (node (node (lf 25840603750411) (lf 89619861667856) (lf 1099005866923589720) (lf 25840603750411)) (node (lf 61026049777679) (lf 6346391613663047041048) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663115) (lf 963870381587300406) (lf 1663115) (lf 1663115)) (node (lf 7315742797) (lf 7969732111551181389844) (lf 7315742797) (lf 7315742797))) (node (node (lf 86321931657363) (lf 1008895937198424092) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508503) (lf 7379409283991684235292) (lf 65424767508503) (lf 65424767508503)) (node (lf 12396716473473078755400) (lf 11141341222) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7986683961) (lf 14496956504) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 4630585349) (lf 3424553) (lf 1153022670682914852) (lf 4630585349)) (node (lf 1286299) (lf 1008916280780783688) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 7379508364282998194206) (lf 12685058205) (lf 12685058205)) (node (lf 123159866687640) (lf 8560027915313891016712) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 900803497552822404) (lf 3408225) (lf 1098997068682952760) (lf 900803497552822404)) (node (lf 31338833158153) (lf 8264916043329066860560) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745223) (lf 819749697698054188) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241477) (lf 6125057699778824273932) (lf 15638241477) (lf 15638241477))) (node (node (lf 11745222795) (lf 1008913528579162128) (lf 11745222795) (lf 11745222795)) (node (lf 8781442908838841073806) (lf 83570400231448) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12249124497688531337228) (lf 963882476215304256) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 130307430383788) (lf 107762206408726) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 47830836387863) (lf 918821190502998046) (lf 47830836387863) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 7527046286976412385308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728595) (lf 16509747227) (lf 1728595) (lf 1728595)) (node (lf 17181884654) (lf 17181376568) (lf 17181884654) (lf 17181884654)))) (node (node (node (lf 13221798021) (lf 3440955) (lf 828759099599945766) (lf 13221798021)) (node (lf 10551816850382935736334) (lf 123156241973344) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702584) (lf 7527172388865490616350) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101304989) (lf 134152230862856) (lf 15101304989) (lf 15101304989))) (node (node (lf 24740152582149) (lf 3211631) (lf 1098992671441682500) (lf 24740152582149)) (node (lf 1417261) (lf 7527091316375616405520) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 7527091332868290822190) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 8707836057283482812428) (lf 6912794663) (lf 6912794663))) (node (node (lf 114908697059469) (lf 83567380529176) (lf 114908697059469) (lf 114908697059469)) (node (lf 12282388627) (lf 783709905562746904) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132676) (lf 698134917183275016) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657386792662171728) (lf 8707800033984021921814) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 118207768879239) (lf 123156241842216) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953542185) (lf 819740898383806492) (lf 35737953542185) (lf 35737953542185)) (node (lf 52232775721031) (lf 108863463579718) (lf 52232775721031) (lf 52232775721031)) (node (lf 3514795) (lf 17181491270) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 882806693846089784) (lf 13355786375)) (node (lf 1400995) (lf 6420169578360718196752) (lf 1400995) (lf 1400995)) (node (lf 6778626117) (lf 1008901980485435432) (lf 6778626117) (lf 6778626117)) (node (lf 123709823844560) (lf 8707754990291166740488) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 95118293082253) (lf 3219847) (lf 8560262136579375169606) (lf 95118293082253)) (node (lf 130304007577765) (lf 8265105194513416765456) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035209) (lf 819754092523339828) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129453998121) (lf 7969732108252646506510) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82814444134824463330082835) (lf 774708756574732316) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973625493) (lf 83570400428056) (lf 101716973625493) (lf 101716973625493)) (node (lf 130855844004038) (lf 738675560569667598) (lf 130855844004038) (lf 130855844004038)) (node (lf 134706416615604) (lf 135250937036836) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 13745439023113) (lf 819754099167117364) (lf 13745439023113) (lf 13745439023113)) (node (lf 516157) (lf 918820093407363100) (lf 516157) (lf 516157)) (node (lf 135804116164807) (lf 140753058881640) (lf 135804116164807) (lf 135804116164807)) (node (lf 3457297) (lf 135255500439656) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 891809494249029668) (lf 1335431)) (node (lf 119307280490633) (lf 112155286855744) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548349) (lf 8264916051025648255006) (lf 1548349) (lf 1548349)) (node (lf 794713) (lf 114358336749576) (lf 794713) (lf 794713))) (node (node (lf 79791760605869320014209030) (lf 3473749) (lf 1108004267401068632) (lf 79791760605869320014209030)) (node (lf 100617059360903) (lf 810727101253877776) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490512007) (lf 112157702848552) (lf 13490512007) (lf 13490512007)) (node (lf 1990851) (lf 91268860657676) (lf 1990851) (lf 1990851))) (node (node (lf 9961448981879765196806) (lf 810737552788455440) (lf 140753864687704) (lf 9961448981879765196806)) (node (lf 131403519221931) (lf 711652308303462424) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535388921869) (lf 8265042165009354391606) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129722466349) (lf 7674728321559367811092) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516339658901) (lf 107212853608476) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 711654510547943452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12396716473473078722576) (lf 12349300792) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 206716105588792) (lf 1999024) (lf 206716105588792) (lf 206716105588792)))) (node (node (node (lf 2483200005) (lf 3506477) (lf 8707745998485074772004) (lf 2483200005)) (node (lf 1286173) (lf 963882481382768716) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 810734801861902366) (lf 4362592311) (lf 4362592311)) (node (lf 778323) (lf 6789149491433807593480) (lf 778323) (lf 778323))) (node (node (lf 1006739467) (lf 3514795) (lf 1153051259327840312) (lf 1006739467)) (node (lf 10920940896786378440712) (lf 7379481334988652527632) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729796874309) (lf 1008900880973955116) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 7969732107153134878732) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745353871) (lf 702645109250031640) (lf 11745353871) (lf 11745353871)) (node (lf 97318524526737) (lf 774702703086764056) (lf 97318524526737) (lf 97318524526737)) (node (lf 112713566560397) (lf 117655261069376) (lf 112713566560397) (lf 112713566560397)) (node (lf 1648379043718676526) (lf 127553416003606) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 47832447049751) (lf 1008893184392585246) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 783712101364776988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16309215443) (lf 747687708499165220) (lf 16309215443) (lf 16309215443)) (node (lf 2105568) (lf 127556503011396) (lf 2105568) (lf 2105568)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 1044931881714122790) (lf 1543577607)) (node (lf 105014031999119) (lf 684626310882066448) (lf 105014031999119) (lf 105014031999119)) (node (lf 175926223028280) (lf 7896125284738862252062) (lf 175926223028280) (lf 175926223028280)) (node (lf 6510338079) (lf 8707691939896383438856) (lf 6510338079) (lf 6510338079))) (node (node (lf 42334217805837) (lf 3457393) (lf 1098997069488259140) (lf 42334217805837)) (node (lf 11068532865973856059428) (lf 900799095143661584) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455614601) (lf 918829986595995694) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 90169483231246) (lf 15638257831) (lf 15638257831))) (node (node (lf 97316510998665) (lf 918823944382414872) (lf 97316510998665) (lf 97316510998665)) (node (lf 1482805) (lf 7527082313574408159256) (lf 1482805) (lf 1482805)) (node (lf 8707854107422429315212) (lf 747682759421771784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1666396741031313458) (lf 140753864146966) (lf 1666396741031313458) (lf 1666396741031313458))) (node (node (lf 118209782145171) (lf 819749701120606252) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825639465) (lf 819740901605031964) (lf 3825639465) (lf 3825639465)) (node (lf 65426780905495) (lf 882806692436803640) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211529) (lf 16376266832) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3260743) (lf 1107986675215024184) (lf 11208417415)) (node (lf 88255274378863047984037892) (lf 7526974222785304559632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713432342661) (lf 100059853537320) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 8560226073697495678984) (lf 843877) (lf 843877))) (node (node (lf 112710479093893) (lf 3441021) (lf 8707908146763358076998) (lf 112710479093893)) (node (lf 130304812884133) (lf 702645107438092312) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560226109437932765320) (lf 918833285130879028) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638249700) (lf 11812372500) (lf 15638249700) (lf 15638249700))) (node (node (lf 12013723795) (lf 810733699330375708) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 7896125281440327368728) (lf 134702322458773) (lf 134702322458773)) (node (lf 130855441318030) (lf 1044920335231418382) (lf 130855441318030) (lf 130855441318030)) (node (lf 7986896951) (lf 108862791794726) (lf 7986896951) (lf 7986896951))) (node (node (lf 48929945346057) (lf 918833290969448500) (lf 48929945346057) (lf 48929945346057)) (node (lf 516147) (lf 774706000279437342) (lf 516147) (lf 516147)) (node (lf 1108004270019068102) (lf 7305541231908302716936) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3162391) (lf 135255768875116) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 90117) (lf 3490073) (lf 2097396) (lf 90117)) (node (lf 48932092846089) (lf 900819985864613942) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564861) (lf 900806791724859422) (lf 1564861) (lf 1564861)) (node (lf 1777753) (lf 7305577260705321746440) (lf 1777753) (lf 1777753))) (node (node (lf 13745036271623) (lf 3375437) (lf 1062957276011003972) (lf 13745036271623)) (node (lf 810742502000967812) (lf 6346391609265000529936) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412634141899923931268) (lf 100063074762792) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 8707836055084459556872) (lf 1925349) (lf 1925349))) (node (node (lf 7527046280383705464964) (lf 684626312694005776) (lf 1098997070293565520) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 702645109048705048) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7181279307) (lf 7896125296833490157620) (lf 7181279307) (lf 7181279307)) (node (lf 1925227) (lf 118757188632596) (lf 1925227) (lf 1925227))) (node (node (lf 3556941843) (lf 900805692213452828) (lf 3556941843) (lf 3556941843)) (node (lf 9002857884217955877012) (lf 1008889886931681304) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62128917192781) (lf 828747553519894548) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577880247) (lf 130853024677926) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1335443) (lf 3309861) (lf 1107982276363206692) (lf 1335443)) (node (lf 972878684850667668) (lf 10939662400) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094074925) (lf 7379481342685233922078) (lf 4094074925) (lf 4094074925)) (node (lf 6510288969) (lf 16375676936) (lf 6510288969) (lf 6510288969))) (node (node (lf 84122371432581) (lf 3490135) (lf 140753059053672) (lf 84122371432581)) (node (lf 8486322024707295297670) (lf 963849490866176016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 7527055302971760164908) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 114358605185036) (lf 7047258181) (lf 7047258181))) (node (node (lf 96216999387271) (lf 900827137522073616) (lf 140753864851564) (lf 96216999387271)) (node (lf 131404458762415) (lf 711652311524687896) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535388872717) (lf 8265105215404137693238) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 1153035863748902932) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 810731505810817156) (lf 819741998096760862) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091735) (lf 900805692213231644) (lf 105015777091735) (lf 105015777091735)) (node (lf 14027399313) (lf 13959913552) (lf 14027399313) (lf 14027399313)) (node (lf 3113020) (lf 114361557975096) (lf 3113020) (lf 3113020)))) (node (node (node (lf 11074084997) (lf 3522869) (lf 1153030367264423972) (lf 11074084997)) (node (lf 103914386137229) (lf 1008918479804039244) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228243487) (lf 8264961087021922041886) (lf 4228243487) (lf 4228243487)) (node (lf 1810635) (lf 828759097586679816) (lf 1810635) (lf 1810635))) (node (node (lf 11476787339) (lf 3309923) (lf 8560181070686570725444) (lf 11476787339)) (node (lf 11745468587) (lf 7379508356586416799760) (lf 11745468587) (lf 11745468587)) (node (lf 57730333810761) (lf 7896125292435443646508) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986815079) (lf 9076536751577721241612) (lf 7986815079) (lf 7986815079))) (node (node (lf 44531361898505) (lf 774708756306296856) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879694480) (lf 6641611576436974796824) (lf 11879694480) (lf 11879694480)) (node (lf 130306960662733) (lf 8265105225299742343240) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040911023) (lf 17181098006) (lf 16040911023) (lf 16040911023))) (node (node (lf 87421443301523) (lf 95668450738216) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655861) (lf 6715425576528734748700) (lf 3825655861) (lf 3825655861)) (node (lf 186922882973764) (lf 1071946881670430756) (lf 186922882973764) (lf 186922882973764)) (node (lf 3227907) (lf 17181474884) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764852231) (lf 3506497) (lf 8560118003799113007142) (lf 4764852231)) (node (lf 1335331) (lf 684626312492679184) (lf 1335331) (lf 1335331)) (node (lf 680003) (lf 1008893185466564638) (lf 680003) (lf 680003)) (node (lf 193520556818512) (lf 8560172030501967134728) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 112709673787531) (lf 3375481) (lf 1099008064604700740) (lf 112709673787531)) (node (lf 97318390292621) (lf 7527172381168909221904) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035269) (lf 7896107279136445759534) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 108861181181966) (lf 16577781927) (lf 16577781927))) (node (node (lf 936828446616682632) (lf 1008913529116033048) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11363464596172608782372) (lf 7527091320773662916632) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16040730823) (lf 140747891343368) (lf 16040730823) (lf 16040730823)) (node (lf 16577880243) (lf 108862657576996) (lf 16577880243) (lf 16577880243))) (node (node (lf 6715326495144419672198) (lf 94568939651116) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825541145) (lf 85769423683612) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215052822) (lf 1044943975603830854) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3195149) (lf 130856380121176) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 7231871364596804927524) (lf 1106053)) (node (lf 84122774184073) (lf 1008906378532118582) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 86868935114782) (lf 1564851) (lf 1564851)) (node (lf 5973401625) (lf 7674521149379438624776) (lf 5973401625) (lf 5973401625))) (node (node (lf 22541666230281) (lf 3178833) (lf 1044949474571255888) (lf 22541666230281)) (node (lf 8412526040113556504708) (lf 711647910256951312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504451858498) (lf 123151745286184) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925351) (lf 1153049057083326472) (lf 1925351) (lf 1925351))) (node (node (lf 1171471) (lf 734173610343907344) (lf 1153049061915164752) (lf 1171471)) (node (lf 1433647) (lf 8264843990133075312664) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 1008905280094470196) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 135249863294996) (lf 16040943787) (lf 16040943787))) (node (node (lf 1946329093) (lf 918841536836894748) (lf 1946329093) (lf 1946329093)) (node (lf 34638441930791) (lf 6641539521041959993372) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750363153) (lf 738675561106538518) (lf 53331750363153) (lf 53331750363153)) (node (lf 1112522164304265398) (lf 13154779204) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 872488965) (lf 3309863) (lf 8560118002699601379364) (lf 872488965)) (node (lf 237595) (lf 963880277192015939) (lf 237595) (lf 237595)) (node (lf 499757) (lf 783713204097630238) (lf 499757) (lf 499757)) (node (lf 119311441666201) (lf 792723703497785352) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 684626317392527492) (lf 3490139) (lf 17181868208) (lf 684626317392527492)) (node (lf 31338833174537) (lf 774698305040252944) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852103) (lf 810742498443296812) (lf 48933703852103) (lf 48933703852103)) (node (lf 6778560549) (lf 16375709708) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745239183) (lf 963849490866397200) (lf 11745239183) (lf 11745239183)) (node (lf 131404458746023) (lf 900803493189976088) (lf 131404458746023) (lf 131404458746023)) (node (lf 12248998395249496195084) (lf 963880277192015936) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1067481769849749676) (lf 91269531746326) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 17044108140563) (lf 900806791725080606) (lf 17044108140563) (lf 17044108140563)) (node (lf 135801968418983) (lf 85769423487004) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709085556881) (lf 15838961772) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249001663) (lf 130854232637496) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 1153040262869221412) (lf 13221601413)) (node (lf 990895282651873420) (lf 117655261069379) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 963857187447767070) (lf 12819226783) (lf 12819226783)) (node (lf 1663131) (lf 972874285662797832) (lf 1663131) (lf 1663131))) (node (node (lf 24740152582155) (lf 3342697) (lf 7969930296323065118788) (lf 24740152582155)) (node (lf 15772016811) (lf 810727105280507920) (lf 15772016811) (lf 15772016811)) (node (lf 99135754527527676485877828) (lf 810743594733699118) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 7674737324360576057356) (lf 7449927719) (lf 7449927719))) (node (node (lf 1225023080250834952) (lf 810731500307120152) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12282405043) (lf 7527055291976643887128) (lf 12282405043) (lf 12282405043)) (node (lf 121509793800333) (lf 963882477960216652) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913489) (lf 9076536757075279380502) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985504407) (lf 109962102112296) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772715033) (lf 7896017197248293535772) (lf 31339772715033) (lf 31339772715033)) (node (lf 186922882859028) (lf 1044926383417786406) (lf 186922882859028) (lf 186922882859028)) (node (lf 3416479) (lf 129755660517446) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9597689991) (lf 3195205) (lf 1099005863568146470) (lf 9597689991)) (node (lf 417827) (lf 8264825971336519286800) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 1008900880973791272) (lf 1728707) (lf 1728707)) (node (lf 141302345474257) (lf 7674737322161552801800) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 86321394720901) (lf 3506553) (lf 8707800060372300988486) (lf 86321394720901)) (node (lf 130303739125901) (lf 7896125277042280857616) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595131529) (lf 918829989012013102) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274537) (lf 129751902421006) (lf 7047274537) (lf 7047274537))) (node (node (lf 936845489248239752) (lf 734173611149213724) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 134702322573477) (lf 918817891968090136) (lf 134702322573477) (lf 134702322573477)) (node (lf 13624729743) (lf 936833944040112140) (lf 13624729743) (lf 13624729743)) (node (lf 134706416615604) (lf 129753378816036) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7896026205551489900678) (lf 918829992434565166) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717040857240) (lf 900805694897848348) (lf 101717040857240) (lf 101717040857240)) (node (lf 135804250415303) (lf 140751984590875) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244303) (lf 129757942218856) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 1098969579549671460) (lf 1597573)) (node (lf 119307280507017) (lf 109955995164736) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466523) (lf 7379472335485979164702) (lf 1466523) (lf 1466523)) (node (lf 5973401673) (lf 101164197019656) (lf 5973401673) (lf 5973401673))) (node (node (lf 79791760533807327459983364) (lf 3375445) (lf 140751448440912) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 8264852992934283558928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504384708614) (lf 1008916274136809512) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990891) (lf 6051207673089068548108) (lf 1990891) (lf 1990891))) (node (node (lf 25840603750407) (lf 774708755769425936) (lf 1153049062452035672) (lf 25840603750407)) (node (lf 11142112669538808283150) (lf 6420178589958019465240) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15772246155) (lf 1008906378532094006) (lf 15772246155) (lf 15772246155)) (node (lf 59930564993069) (lf 8560027921910960783380) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 99516071190675) (lf 1008892084880957468) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633258023) (lf 7526983236581629083676) (lf 65424633258023) (lf 65424633258023)) (node (lf 12396644407632368042000) (lf 1441819) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7047159865) (lf 15570698344) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1409392645) (lf 3457321) (lf 7305793448880598712356) (lf 1409392645)) (node (lf 1302683) (lf 109962102440008) (lf 1302683) (lf 1302683)) (node (lf 12684992669) (lf 7527082316872943042590) (lf 12684992669) (lf 12684992669)) (node (lf 119311374549144) (lf 1098968478158979080) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 900803498022609030) (lf 3440993) (lf 8707908139066776682552) (lf 900803498022609030)) (node (lf 57728185999397) (lf 6641611572038928285712) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964745) (lf 900814488306450476) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241445) (lf 6789140486433576091660) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911367) (lf 89619862257680) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715651726) (lf 6420241640352802766872) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082885) (lf 1008918473160097856) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 108861718052886) (lf 1957999) (lf 1957999))) (node (node (lf 47832447000599) (lf 918841536971112478) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 7895981168451274506268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 712787) (lf 16510050422) (lf 712787) (lf 712787)) (node (lf 17181884606) (lf 108864805060676) (lf 17181884606) (lf 17181884606)))) (node (node (node (lf 7231862348606289805445) (lf 3473723) (lf 882802295128490022) (lf 7231862348606289805445)) (node (lf 10551960965571011592206) (lf 123152819290179) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702584) (lf 7896107270340352737310) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14832738461) (lf 140749300629512) (lf 14832738461) (lf 14832738461))) (node (node (lf 24740957921293) (lf 3244399) (lf 1153035866970128452) (lf 24740957921293)) (node (lf 59926403964965) (lf 7896026197850478526480) (lf 59926403964965) (lf 59926403964965)) (node (lf 110514274869385) (lf 7896026214343152943150) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 1153040261258608652) (lf 16040927463) (lf 16040927463))) (node (node (lf 97316511015049) (lf 900803493189935128) (lf 97316511015049) (lf 97316511015049)) (node (lf 16308953267) (lf 6715425574329711493144) (lf 16308953267) (lf 16308953267)) (node (lf 8117504253868195217548) (lf 698136016694919176) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657386792662138960) (lf 1153035863883120662) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 118209782161559) (lf 10939662376) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953542169) (lf 7379517370382741323804) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426915254343) (lf 114361021718608) (lf 65426915254343) (lf 65426915254343)) (node (lf 3547567) (lf 118761215164496) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3162439) (lf 936849889374634040) (lf 10134610055)) (node (lf 1466531) (lf 6641530507245635469328) (lf 1466531) (lf 1466531)) (node (lf 5167947781) (lf 98960341893160) (lf 5167947781) (lf 5167947781)) (node (lf 140752589652184) (lf 1098987169856929800) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 112710479126669) (lf 3375485) (lf 8707836089169320017990) (lf 112710479126669)) (node (lf 103915728511117) (lf 963849492611383312) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107668906121) (lf 8264961099116549947444) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047028777) (lf 82473304375316) (lf 7047028777) (lf 7047028777))) (node (node (lf 10134659219) (lf 783715955829489692) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 7896107267041817853976) (lf 134702591025317) (lf 134702591025317)) (node (lf 114362766901390) (lf 96767426281486) (lf 114362766901390) (lf 114362766901390)) (node (lf 16443539636) (lf 17181212708) (lf 16443539636) (lf 16443539636))) (node (node (lf 31337759301653) (lf 98960341893155) (lf 31337759301653) (lf 31337759301653)) (node (lf 499763) (lf 8265105201110486532124) (lf 499763) (lf 499763)) (node (lf 118211661586583) (lf 134156391768174) (lf 118211661586583) (lf 118211661586583)) (node (lf 3522833) (lf 17181769832) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 972874287541846052) (lf 1597575)) (node (lf 119309428007061) (lf 117653516083264) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575925) (lf 774706004842872862) (lf 4362575925) (lf 4362575925)) (node (lf 6510288921) (lf 118756383326216) (lf 6510288921) (lf 6510288921))) (node (node (lf 79791760605869320014209028) (lf 3539285) (lf 1062977067220303976) (lf 79791760605869320014209028)) (node (lf 819750800901554310) (lf 819734300642836496) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15503909063) (lf 1008923970718318632) (lf 15503909063) (lf 15503909063)) (node (lf 1990819) (lf 11812306956) (lf 1990819) (lf 1990819))) (node (node (lf 87420906365067) (lf 819744752043212816) (lf 1099008067020619880) (lf 87420906365067)) (node (lf 105015240155303) (lf 7379409281792660979736) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928551710789) (lf 900819988549009462) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315693645) (lf 8560172037099036901396) (lf 7315693645) (lf 7315693645))) (node (node (lf 99516071190661) (lf 89620801191966) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104703966975552176150) (lf 783712100156768284) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14027432137) (lf 13153894427) (lf 14027432137) (lf 14027432137)) (node (lf 1693418338057388088) (lf 16510222454) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 4630683653) (lf 3359023) (lf 8781532974780047196196) (lf 4630683653)) (node (lf 10478020865789331144716) (lf 963882476215304259) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592303) (lf 819741997895434270) (lf 4362592303) (lf 4362592303)) (node (lf 778315) (lf 7969741112153366380552) (lf 778315) (lf 778315))) (node (node (lf 5033287691) (lf 3539297) (lf 1108019661100728376) (lf 5033287691)) (node (lf 10920940896786378424328) (lf 7527055287578597376016) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 44535120437257) (lf 94565516705836) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 8560027917512914272268) (lf 16443547845) (lf 16443547845))) (node (node (lf 6420178585566483398790) (lf 734173610880778264) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318457409680) (lf 7379472332187444281368) (lf 97318457409680) (lf 97318457409680)) (node (lf 130305886871693) (lf 123152819290176) (lf 130305886871693) (lf 130305886871693)) (node (lf 1958123) (lf 129752439291926) (lf 1958123) (lf 1958123))) (node (node (lf 84022336846697872777953286) (lf 89620801781790) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 7379481341585722294300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134419) (lf 828752501791981604) (lf 14430134419) (lf 14430134419)) (node (lf 3162371) (lf 129755526299716) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 1062946280223637542) (lf 2617319431)) (node (lf 855771350710796430) (lf 6346364587667236257808) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 175926223011896) (lf 8265060166213724373022) (lf 175926223011896) (lf 175926223011896)) (node (lf 6376054815) (lf 1153022668803866632) (lf 6376054815) (lf 6376054815))) (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 1153040265016705092) (lf 81000833945388945089052676)) (node (lf 11068532857727317475340) (lf 918813493921579024) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107668906183) (lf 963865983540789294) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577847527) (lf 91268994875406) (lf 16577847527) (lf 16577847527))) (node (node (lf 114908697043081) (lf 918841536568459288) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638579237) (lf 7896017195049270280216) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898083468) (lf 828747552714588168) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577896691) (lf 91270471270436) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488007) (lf 94568939257900) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825639449) (lf 900805692213428252) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151174) (lf 972878684984377400) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 135253889826896) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 891820490170613828) (lf 13355901063)) (node (lf 88255274414891845003001860) (lf 7895909104260166680592) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907571875973) (lf 900819985864507432) (lf 125907571875973) (lf 125907571875973)) (node (lf 827427) (lf 8707800026287440527368) (lf 827427) (lf 827427))) (node (node (lf 112711552835717) (lf 3473789) (lf 1153049061244076102) (lf 112711552835717)) (node (lf 130303739076749) (lf 6346382606463792283672) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262138234951729288) (lf 963869282075672628) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108541542600) (lf 101165002326036) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161207443) (lf 819744752848519196) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 8265060162915189489688) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 10403086356) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 114360350015526) (lf 7986798679) (lf 7986798679))) (node (node (lf 48932092846103) (lf 1008905279020490804) (lf 48932092846103) (lf 48932092846103)) (node (lf 516139) (lf 783713199668396062) (lf 516139) (lf 516139)) (node (lf 972895731106496662) (lf 8559919828922833928200) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3211543) (lf 17181802604) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 90119) (lf 3375389) (lf 17181884534) (lf 90119)) (node (lf 10330573028832560988180) (lf 918834390481076278) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548467) (lf 918821190502776862) (lf 1548467) (lf 1548467)) (node (lf 6510288983) (lf 7674512142180183867400) (lf 6510288983) (lf 6510288983))) (node (node (lf 22541129293831) (lf 3391821) (lf 936857585956028486) (lf 22541129293831)) (node (lf 1026919682631049378) (lf 6420178585559972954128) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026930679425286276) (lf 109955995140136) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990885) (lf 1153040260990173192) (lf 1990885) (lf 1990885))) (node (node (lf 7527046286980976582794) (lf 878285499884830736) (lf 1153040265822011472) (lf 7527046286980976582794)) (node (lf 8707709976289488486540) (lf 7379400274593406222360) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5167996939) (lf 8265060178308352278580) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 127553281785876) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004497941) (lf 900827138327379996) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 711654505716105244) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395921) (lf 1044920335634071572) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577781975) (lf 135251071254566) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597587) (lf 3326245) (lf 140749300858916) (lf 1597587)) (node (lf 7969822186296669536392) (lf 7516741696) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4094074909) (lf 7527055295275178770462) (lf 4094074909) (lf 4094074909)) (node (lf 6510288921) (lf 135249057988616) (lf 6510288921) (lf 6510288921))) (node (node (lf 110510650499205) (lf 3359067) (lf 134156257722476) (lf 110510650499205)) (node (lf 31338833174565) (lf 1008885487810969616) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964805) (lf 810742495222071340) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258149) (lf 118756651761676) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731956871) (lf 918823943845543952) (lf 140753999134838) (lf 9731956871)) (node (lf 131403519221903) (lf 810731499300388888) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162573) (lf 963870383332311094) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 1153049057888632852) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 810733704834072708) (lf 89620801388574) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107859607) (lf 918820090991149084) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101206673) (lf 14496235547) (lf 15101206673) (lf 15101206673)) (node (lf 25502253116) (lf 118759604551736) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 8560262117887677497380) (lf 13221568645)) (node (lf 846763051944411276) (lf 1008923975214694486) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 819742001116659742) (lf 12819292335) (lf 12819292335)) (node (lf 1810587) (lf 882802293115224072) (lf 1810587) (lf 1810587))) (node (node (lf 13624270987) (lf 3178857) (lf 8707755023276515573828) (lf 13624270987)) (node (lf 11611234443) (lf 7527082309176361648144) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852041) (lf 8265060173910305767468) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274567) (lf 1153011673955860492) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361882121) (lf 774702703288090648) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879678096) (lf 6715398552731947221016) (lf 11879678096) (lf 11879678096)) (node (lf 121510062301325) (lf 963880278936961096) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958063) (lf 792723704437309462) (lf 1958063) (lf 1958063))) (node (node (lf 100615582834835) (lf 98966985670696) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558569) (lf 810733699129049116) (lf 35737953558569) (lf 35737953558569)) (node (lf 1531272257321074708) (lf 828753601303609382) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3293443) (lf 114362497499206) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617434119) (lf 3522881) (lf 1153022670817132582) (lf 2617434119)) (node (lf 303139) (lf 7379382255796850196496) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 94562295316520) (lf 1614019) (lf 1614019)) (node (lf 193520556769360) (lf 8707745983091911983112) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 95118293049483) (lf 3408249) (lf 1153051260133146692) (lf 95118293049483)) (node (lf 130304007577771) (lf 7896107262643771342864) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455598217) (lf 8265042160611307880494) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 114358739402766) (lf 15503777959) (lf 15503777959))) (node (node (lf 7674638247921714299016) (lf 89620399128600) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11363464596172608782356) (lf 8264961083723387158552) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14027382927) (lf 698136016963354636) (lf 14027382927) (lf 14027382927)) (node (lf 16309182643) (lf 114360215797796) (lf 16309182643) (lf 16309182643))) (node (node (lf 7895918115861830975622) (lf 819750800632234030) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107974297) (lf 7527172387765978988572) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441748167) (lf 1044949473161969744) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244301) (lf 16376332376) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 7305658340891777351716) (lf 1138821)) (node (lf 101715094462613) (lf 1008913531129298998) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564843) (lf 6420241643651337650206) (lf 1564843) (lf 1564843)) (node (lf 53332287348809) (lf 90169080578056) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 40133852274697) (lf 3211601) (lf 1062963873080770640) (lf 40133852274697)) (node (lf 1368103) (lf 7379409277394614468624) (lf 1368103) (lf 1368103)) (node (lf 12027664485213765386246) (lf 7516717096) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990887) (lf 1099008060578168840) (lf 1990887) (lf 1990887))) (node (node (lf 17043571204107) (lf 711647910458277904) (lf 1099008065410007120) (lf 17043571204107)) (node (lf 25841409253391) (lf 702645112269930520) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980235) (lf 900819985864589366) (lf 13758980235) (lf 13758980235)) (node (lf 1071986469458493610) (lf 17181081620) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3557007381) (lf 963859940924637212) (lf 3557007381) (lf 3557007381)) (node (lf 31339772698647) (lf 6715326497336932417564) (lf 31339772698647) (lf 31339772698647)) (node (lf 62127843385361) (lf 1044920335768289302) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986815065) (lf 13288996934) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 1098979475154468900) (lf 1409359877)) (node (lf 253979) (lf 963880284506996808) (lf 253979) (lf 253979)) (node (lf 499741) (lf 6715425577628246376478) (lf 499741) (lf 499741)) (node (lf 123709622395033) (lf 6789140484234552836104) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 7379382255801213173892) (lf 3318163) (lf 7674737348549831868472) (lf 7379382255801213173892)) (node (lf 57728185999399) (lf 7527046280379342618640) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874311) (lf 819749694476828716) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906709733) (lf 135249326424076) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938911371) (lf 963877532305375248) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384938639) (lf 963853888912687128) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124497688531386380) (lf 1008916274136809536) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 130307833036972) (lf 11812388886) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 47830433718291) (lf 900827138461597726) (lf 47830433718291) (lf 47830433718291)) (node (lf 135802505322663) (lf 6715389547731715719196) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085524113) (lf 1998875) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248936127) (lf 16376070200) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 1099005863433928740) (lf 11074183301)) (node (lf 8117414155484147122316) (lf 117660831318102) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564847) (lf 1008893184392560670) (lf 1564847) (lf 1564847)) (node (lf 120960373571738) (lf 1044931879700856840) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 24740957888523) (lf 3244397) (lf 8560226106682844512324) (lf 24740957888523)) (node (lf 15771984011) (lf 819734301314039824) (lf 15771984011) (lf 15771984011)) (node (lf 114912455614661) (lf 810743597954924590) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798663) (lf 7969930265536739541004) (lf 7986798663) (lf 7986798663))) (node (node (lf 79724190736521) (lf 819738699561877528) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148170899) (lf 7895990173451506008088) (lf 12148170899) (lf 12148170899)) (node (lf 130305886822541) (lf 1008918474234003532) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722695761) (lf 7969741119849947774998) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171548823) (lf 109955995164712) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655849) (lf 8264952078723155656732) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 1071947981182058534) (lf 1761367) (lf 1761367)) (node (lf 3449251) (lf 16376184902) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134560903) (lf 3227973) (lf 1153049059096592422) (lf 10134560903)) (node (lf 1351843) (lf 684626315713904656) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 94565516541992) (lf 1613893) (lf 1613893)) (node (lf 141302345441489) (lf 7969885227341442498568) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 95117487743109) (lf 3539321) (lf 1098992671575900230) (lf 95117487743109)) (node (lf 103915728511141) (lf 8265060158517142978576) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107668971721) (lf 963865985285799982) (lf 128107668971721) (lf 128107668971721)) (node (lf 7584161865) (lf 135249460641806) (lf 7584161865) (lf 7584161865))) (node (node (lf 1204243) (lf 711654507528044572) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 963853888912883736) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040681615) (lf 1044920335097200652) (lf 16040681615) (lf 16040681615)) (node (lf 16443654324) (lf 130852890460196) (lf 16443654324) (lf 16443654324))) (node (node (lf 7896026205551422750854) (lf 1008901980485607470) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416630936) (lf 7896125283639350624284) (lf 12416630936) (lf 12416630936)) (node (lf 119311441649815) (lf 1071984265065775208) (lf 119311441649815) (lf 119311441649815)) (node (lf 3375377) (lf 130857453863016) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 1153012775078117412) (lf 1138823)) (node (lf 119309428007063) (lf 109964249595968) (lf 119309428007063) (lf 119309428007063)) (node (lf 1400987) (lf 7527046288075924013086) (lf 1400987) (lf 1400987)) (node (lf 5973401625) (lf 107761266884616) (lf 5973401625) (lf 5973401625))) (node (node (lf 79791760605864921497911300) (lf 3391829) (lf 1044953872617767000) (lf 79791760605864921497911300)) (node (lf 88859811120682653817520134) (lf 711647913478176784) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430052551) (lf 109958679560232) (lf 14430052551) (lf 14430052551)) (node (lf 1925315) (lf 7674521151578461880332) (lf 1925315) (lf 1925315))) (node (node (lf 9961376916589078724614) (lf 774698305241579536) (lf 1099008065946878040) (lf 9961376916589078724614)) (node (lf 11142328850567594852366) (lf 6641539518842936737816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1679437) (lf 100063074844726) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 7674674278363839266836) (lf 7584194637) (lf 7584194637))) (node (node (lf 99516339626131) (lf 89620667564060) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 7895918118056491204636) (lf 65424633159703) (lf 65424633159703)) (node (lf 12396716465226405969936) (lf 1441947) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 206716105719896) (lf 15839133804) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 2483134469) (lf 3391789) (lf 7969876235535350530084) (lf 2483134469)) (node (lf 1269907) (lf 109958679560259) (lf 1269907) (lf 1269907)) (node (lf 103915929829532) (lf 7896017198347805163550) (lf 103915929829532) (lf 103915929829532)) (node (lf 1008925627905540248) (lf 1153011673687425032) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 900803498022609028) (lf 3473761) (lf 1099005864776106040) (lf 900803498022609028)) (node (lf 57727112224777) (lf 6715398548333900709904) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 918828887084367916) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 7231862344203410636812) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480967) (lf 79172353941520) (lf 10671480967) (lf 10671480967)) (node (lf 8781505959783715618958) (lf 6641602569237720039448) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082829) (lf 112157702848576) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648379043718709350) (lf 114359276273686) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 47830836371475) (lf 963857187447791646) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 774704905331245084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942163) (lf 2097179) (lf 942163) (lf 942163)) (node (lf 17181819070) (lf 114362363281476) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 1105927) (lf 3506491) (lf 936845490657034278) (lf 1105927)) (node (lf 10551960982613777399830) (lf 5756068777307456864272) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 8265042151815214858270) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123160135041180) (lf 7674674271766769500168) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 42333143965709) (lf 3285391) (lf 8560262135479863541828) (lf 42333143965709)) (node (lf 59927477723173) (lf 8264961079325340647440) (lf 59927477723173) (lf 59927477723173)) (node (lf 119311039013063) (lf 819750797209681966) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577798375) (lf 82472901722126) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697059465) (lf 900803493190197272) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308920467) (lf 810731500105793560) (lf 16308920467) (lf 16308920467)) (node (lf 8707800064226900869260) (lf 10402988040) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792527921232) (lf 8781623039076013375510) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 100615985488019) (lf 810742501865848876) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543157) (lf 7527091322972686172188) (lf 4362543157) (lf 4362543157)) (node (lf 48934106488855) (lf 118759068229720) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 127557308317776) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 972878686393663544) (lf 11208351879)) (node (lf 29140078370853) (lf 702640711002193936) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681079912863791333380) (lf 1008905279020367912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140752589652176) (lf 1153030365385375752) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 112711552868493) (lf 3391869) (lf 1098997069622476870) (lf 112711552868493)) (node (lf 130304812916909) (lf 1008885488885170192) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560262142083443769540) (lf 819754095744565300) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807456308923179341512744) (lf 7674521155976508391444) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013707411) (lf 783712101566103580) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 8265042148516679974936) (lf 134702591025301) (lf 134702591025301)) (node (lf 130855844003982) (lf 828747553117241358) (lf 130855844003982) (lf 130855844003982)) (node (lf 2023543) (lf 11812519974) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346069) (lf 98966985769012) (lf 48929945346069) (lf 48929945346069)) (node (lf 499755) (lf 963856089681149980) (lf 499755) (lf 499755)) (node (lf 135804116164759) (lf 76974940848136) (lf 135804116164759) (lf 135804116164759)) (node (lf 3490067) (lf 130857722298476) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 1204363) (lf 3178789) (lf 1044931881579905060) (lf 1204363)) (node (lf 119309428007049) (lf 123156241842240) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575917) (lf 6641611579735509680158) (lf 4362575917) (lf 4362575917)) (node (lf 729161) (lf 127552476479496) (lf 729161) (lf 729161))) (node (node (lf 84122371432583) (lf 3359063) (lf 1071984266475061352) (lf 84122371432583)) (node (lf 1035927981531652258) (lf 79169132494864) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14430036103) (lf 117655261069352) (lf 14430036103) (lf 14430036103)) (node (lf 8929278100447367282850) (lf 101164465455116) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96216999387275) (lf 89619861864464) (lf 1153051262549065832) (lf 96216999387275)) (node (lf 97318524477583) (lf 7526983234382605828120) (lf 97318524477583) (lf 97318524477583)) (node (lf 42336231399437) (lf 7896125297933001785398) (lf 42336231399437) (lf 42336231399437)) (node (lf 59930162339885) (lf 7674737328758622568468) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 99516339626117) (lf 774708756708950046) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407757334) (lf 810733698323644444) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101206733) (lf 13154607172) (lf 15101206733) (lf 15101206733)) (node (lf 206715166064696) (lf 2097328) (lf 206715166064696) (lf 206715166064696)))) (node (node (node (lf 4630814725) (lf 3457327) (lf 7969885242734605287460) (lf 4630814725)) (node (lf 1279038238836817932) (lf 963882483530252364) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362592287) (lf 7379517371482252951582) (lf 4362592287) (lf 4362592287)) (node (lf 680011) (lf 8560036922513145774088) (lf 680011) (lf 680011))) (node (node (lf 9597722763) (lf 3162467) (lf 140753864425528) (lf 9597722763)) (node (lf 3154485291) (lf 7895990169053459496976) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 7527172396562072010796) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 8707601870102859120652) (lf 16443547813) (lf 16443547813))) (node (node (lf 1187857) (lf 711652308504789016) (lf 1187857) (lf 1187857)) (node (lf 11879694508) (lf 7527046284777389129752) (lf 11879694508) (lf 11879694508)) (node (lf 121510062301381) (lf 7896125307828606435400) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943791) (lf 130851950936086) (lf 16040943791) (lf 16040943791))) (node (node (lf 84023517438318590189256710) (lf 86868935335966) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 7527055294175667142684) (lf 1515577) (lf 1515577)) (node (lf 16309182611) (lf 882795697320525860) (lf 16309182611) (lf 16309182611)) (node (lf 3187075) (lf 130855037943876) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 134152231108646) (lf 4764803079)) (node (lf 87421510402190) (lf 6420151563962208682000) (lf 87421510402190) (lf 87421510402190)) (node (lf 565315) (lf 918821192918990878) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 7305793433487435923464) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017446539126980612) (lf 3506545) (lf 8707908145663846449220) (lf 81000834017446539126980612)) (node (lf 11068532865973856059404) (lf 963849490866372624) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119310502125705) (lf 1008901980485582894) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911047) (lf 11812323342) (lf 16040911047) (lf 16040911047))) (node (node (lf 114910844559501) (lf 963853888912908312) (lf 114910844559501) (lf 114910844559501)) (node (lf 29140480991253) (lf 8264952076524132401176) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027415751) (lf 936833943771676680) (lf 14027415751) (lf 14027415751)) (node (lf 16443662547) (lf 11812503588) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532423) (lf 94562496806956) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953443865) (lf 918820090991345692) (lf 35737953443865) (lf 35737953443865)) (node (lf 103366625961301253300994070) (lf 1044936279022436408) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3293449) (lf 17181573200) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 936856486444400708) (lf 13356032135)) (node (lf 88255274414894044026257412) (lf 8264843985735028801552) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907840311429) (lf 918834384642424872) (lf 125907840311429) (lf 125907840311429)) (node (lf 843843) (lf 1098992667415150600) (lf 843843) (lf 843843))) (node (node (lf 112711552966797) (lf 3506557) (lf 1153051260267364422) (lf 112711552966797)) (node (lf 130304812884109) (lf 6420169582758764707864) (lf 130304812884109) (lf 130304812884109)) (node (lf 8560262142083443769480) (lf 1008905279020466228) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108541542600) (lf 107762072190996) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7748434236364146507923) (lf 819740898585133084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 918817894384107544) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395977) (lf 738675560972320788) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798647) (lf 118758396592166) (lf 7986798647) (lf 7986798647))) (node (node (lf 31337759285257) (lf 1008913530995081268) (lf 31337759285257) (lf 31337759285257)) (node (lf 516123) (lf 810734797835272222) (lf 516123) (lf 516123)) (node (lf 1108004270019068054) (lf 78074452492296) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3277079) (lf 135255903092846) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155659) (lf 3391773) (lf 792724804888477732) (lf 155659)) (node (lf 10330573028832560988168) (lf 963870381587324982) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1548459) (lf 963857187447570462) (lf 1548459) (lf 1548459)) (node (lf 5973401673) (lf 8559955857719852957704) (lf 5973401673) (lf 5973401673))) (node (node (lf 40133315338247) (lf 3457357) (lf 1044943977013116998) (lf 40133315338247)) (node (lf 1026915284114751620) (lf 6641539514444890226704) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026932878448541828) (lf 112155286831144) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876163) (lf 8707908112678497615880) (lf 1876163) (lf 1876163))) (node (node (lf 7527046286980775231620) (lf 702640711203520528) (lf 8707908152260916215888) (lf 7527046286980775231620)) (node (lf 8707709974640019669132) (lf 7526974227183351070744) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12175328511995280900106) (lf 918833287546896436) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040960235) (lf 129752305074196) (lf 16040960235) (lf 16040960235))) (node (node (lf 1946361877) (lf 918823944650850332) (lf 1946361877) (lf 1946361877)) (node (lf 1499191) (lf 6346391615862070296604) (lf 1499191) (lf 1499191)) (node (lf 62127843418129) (lf 10403102742) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577781943) (lf 17181229094) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 7231952429390097743908) (lf 7158066364012550996100)) (node (lf 972878684850667656) (lf 918844280247222339) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499765) (lf 7895990176750040891422) (lf 499765) (lf 499765)) (node (lf 123709622509769) (lf 17180983304) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 110511187370117) (lf 3391835) (lf 140753327489132) (lf 110511187370117)) (node (lf 22542605918217) (lf 6641602564839673528336) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 7527082324569524437036) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 127552744914956) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938927759) (lf 918813493921603600) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384971431) (lf 819738698689347608) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551661581) (lf 1008906379606097974) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833233612) (lf 1099008061383475220) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 810733705035423876) (lf 86865915412510) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 135802102669479) (lf 963856087935942684) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085556937) (lf 14496784472) (lf 123709085556937) (lf 123709085556937)) (node (lf 25502253116) (lf 127555697705016) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 10000375941) (lf 3408183) (lf 8781623046772594769956) (lf 10000375941)) (node (lf 990878240020267148) (lf 1008923970718318659) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292319) (lf 900806791725056030) (lf 12819292319) (lf 12819292319)) (node (lf 1728715) (lf 891809492369981448) (lf 1728715) (lf 1728715))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 1098987173883461700) (lf 7453250302387237781643)) (node (lf 15772000427) (lf 7896017190651223769104) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 963864885774172204) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 8560117989505461846028) (lf 7047274535) (lf 7047274535))) (node (node (lf 1225023080250851340) (lf 783709902542848024) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 3691421747) (lf 783709902341521432) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323533) (lf 1008916275210747976) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856946281) (lf 6789140491931134230550) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118207768879251) (lf 100066497314856) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558553) (lf 7379508363183486566428) (lf 35737953558553) (lf 35737953558553)) (node (lf 186922882973716) (lf 882796796832153638) (lf 186922882973716) (lf 186922882973716)) (node (lf 3326211) (lf 118760544075846) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 8560262118987189125158) (lf 4764917767)) (node (lf 319523) (lf 7526956208386795044880) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 918828887084204072) (lf 1630403) (lf 1630403)) (node (lf 123709890961617) (lf 1098986070345285640) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 112710479093899) (lf 3424633) (lf 7969930297422576746566) (lf 112710479093899)) (node (lf 95119232770189) (lf 8265042144118633463824) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906181) (lf 900815590502498350) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 118756785979406) (lf 1908841) (lf 1908841))) (node (node (lf 936845489248256140) (lf 83570400452632) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101716973740197) (lf 819738702581776408) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040730767) (lf 10403020812) (lf 16040730767) (lf 16040730767)) (node (lf 1108019665060905138) (lf 118758262374436) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 7896026205551489900690) (lf 95668450885678) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416630964) (lf 7896107269240841109532) (lf 12416630964) (lf 12416630964)) (node (lf 135804250415315) (lf 140751448268880) (lf 135804250415315) (lf 135804250415315)) (node (lf 3162383) (lf 135254426697816) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 7969741127546529169444) (lf 1204357)) (node (lf 119307280507029) (lf 100066497790006) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564827) (lf 6641602572536254922782) (lf 1564827) (lf 1564827)) (node (lf 6510288983) (lf 91268592222216) (lf 6510288983) (lf 6510288983))) (node (node (lf 40134926082057) (lf 3244369) (lf 1071971072335528016) (lf 40134926082057)) (node (lf 30239724216359) (lf 7526983229984559317008) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736542807803314182) (lf 918844280247222312) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892547) (lf 78074720927756) (lf 1892547) (lf 1892547))) (node (node (lf 25840603766799) (lf 878288798419763216) (lf 8707908156658962727000) (lf 25840603766799)) (node (lf 34637770711055) (lf 711652306692849688) (lf 34637770711055) (lf 34637770711055)) (node (lf 1925323) (lf 918834384642506806) (lf 1925323) (lf 1925323)) (node (lf 1941613) (lf 7231862348601457147924) (lf 1941613) (lf 1941613))) (node (node (lf 83417800140907063963435012) (lf 963856087936163868) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 65424767508519) (lf 711654507326717980) (lf 65424767508519) (lf 65424767508519)) (node (lf 62128917192721) (lf 11007123492) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986815033) (lf 13960085584) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 2483101701) (lf 3375401) (lf 9076626836764408348708) (lf 2483101701)) (node (lf 221203) (lf 1008916274136809507) (lf 221203) (lf 221203)) (node (lf 12685058221) (lf 810734798640676894) (lf 12685058221) (lf 12685058221)) (node (lf 123159866687688) (lf 7969732104954111623176) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 900799099506311300) (lf 3375457) (lf 8560226100085774745656) (lf 900799099506311300)) (node (lf 57727112241161) (lf 7895981161854204739600) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453641) (lf 7379517379178834346028) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443580645) (lf 17181016076) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671480971) (lf 1008885487811190800) (lf 10671480971) (lf 10671480971)) (node (lf 7010555477762724118670) (lf 1008889885857480728) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124496039062568972) (lf 109958679560256) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1067481769849749676) (lf 101165136543766) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 30238650343447) (lf 918823944785068062) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 774704902110019612) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008921229187940496) (lf 1999003) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577847487) (lf 135252279214136) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 1153049058962374692) (lf 13221666949)) (node (lf 1302559) (lf 123152819290147) (lf 1302559) (lf 1302559)) (node (lf 1564831) (lf 86868935311390) (lf 1564831) (lf 1564831)) (node (lf 15101305037) (lf 1062946278210371592) (lf 15101305037) (lf 15101305037))) (node (node (lf 42333143932939) (lf 3162479) (lf 8707800059272789360708) (lf 42333143932939)) (node (lf 8633859947400709554314) (lf 7379517363785671557136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125765) (lf 7379517380278345973806) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798631) (lf 8560226075896518934540) (lf 7986798631) (lf 7986798631))) (node (node (lf 97316511015053) (lf 89620398735384) (lf 97316511015053) (lf 97316511015053)) (node (lf 16308936883) (lf 8264925054926368129048) (lf 16308936883) (lf 16308936883)) (node (lf 130306960629901) (lf 1008923971792142422) (lf 130306960629901) (lf 130306960629901)) (node (lf 1657386792662171752) (lf 7674674279463350894614) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 100615582834823) (lf 112161125400616) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655833) (lf 810733702350274588) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587207) (lf 101166882185272) (lf 48934106587207) (lf 48934106587207)) (node (lf 3482023) (lf 135253218738246) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 1153051258119880742) (lf 11208302727)) (node (lf 1368227) (lf 5829873768000938803216) (lf 1368227) (lf 1368227)) (node (lf 5167980613) (lf 95661806960680) (lf 5167980613) (lf 5167980613)) (node (lf 1153045214430691536) (lf 8560181037701221892104) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 112709673787525) (lf 3187075) (lf 1153035867104346182) (lf 112709673787525)) (node (lf 97318390243469) (lf 918813496337596432) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311039013001) (lf 1008901981559586862) (lf 119311039013001) (lf 119311039013001)) (node (lf 7584161833) (lf 17181032462) (lf 7584161833) (lf 7584161833))) (node (node (lf 1543675923) (lf 89620666974236) (lf 1543675923) (lf 1543675923)) (node (lf 134702859493557) (lf 1008889885857677336) (lf 134702859493557) (lf 134702859493557)) (node (lf 16040648847) (lf 10403037198) (lf 16040648847) (lf 16040648847)) (node (lf 134706416615604) (lf 16375906340) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1253401) (lf 95668451278894) (lf 1253401) (lf 1253401)) (node (lf 12416614552) (lf 8265060165114212745244) (lf 12416614552) (lf 12416614552)) (node (lf 135804250415255) (lf 1108013062084804712) (lf 135804250415255) (lf 135804250415255)) (node (lf 3408145) (lf 16376463464) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 828759099465728036) (lf 1204359)) (node (lf 101715094446217) (lf 112161125400640) (lf 101715094446217) (lf 101715094446217)) (node (lf 855787295240175770) (lf 7895981169550786134046) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510288969) (lf 108860778528776) (lf 6510288969) (lf 6510288969))) (node (node (lf 79791760605869319544422404) (lf 3424597) (lf 1062968271127281752) (lf 79791760605869319544422404)) (node (lf 88859811120685952352403462) (lf 783705503087001616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503794375) (lf 1008918473160097832) (lf 15503794375) (lf 15503794375)) (node (lf 1925283) (lf 90169349013516) (lf 1925283) (lf 1925283))) (node (node (lf 9961448974183116652550) (lf 783715955024183312) (lf 1108019663248212056) (lf 9961448974183116652550)) (node (lf 97318524510375) (lf 6715326495137909162008) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388921925) (lf 7527172402059630149686) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194605) (lf 7305793440084505690132) (lf 7584194605) (lf 7584194605))) (node (node (lf 86321931657349) (lf 85769423708188) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855654) (lf 8264852999531353325596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12396716473473078755344) (lf 12348489755) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 206716105719864) (lf 15973351534) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 4630618117) (lf 3457325) (lf 8560172045895129923620) (lf 4630618117)) (node (lf 1269899) (lf 109964249923656) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 8264952079822667284510) (lf 1564735) (lf 1564735)) (node (lf 123159866572952) (lf 792724803009429512) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 1138699) (lf 3490145) (lf 1153049060304551992) (lf 1138699)) (node (lf 57728185999369) (lf 783705504295010320) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852101) (lf 963864884029161516) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676933) (lf 7305649320498383061004) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745222791) (lf 734172511369134104) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 6715389545532692463640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 1008923970718318656) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503521126143666995246) (lf 118757322850326) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47830836371463) (lf 963877533244899358) (lf 47830836371463) (lf 47830836371463)) (node (lf 9076626847213796245654) (lf 6715398554930970476572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839151123) (lf 2097307) (lf 5839151123) (lf 5839151123)) (node (lf 16510730430) (lf 118760409858116) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 1006706695) (lf 3522875) (lf 972874287676063782) (lf 1006706695)) (node (lf 10551960982613777399822) (lf 5829855753602429288464) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028284) (lf 900806794409476126) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510338135) (lf 8560117987306438590472) (lf 6510338135) (lf 6510338135))) (node (node (lf 42334217707533) (lf 3408241) (lf 8707836088069808390212) (lf 42334217707533)) (node (lf 59926403915789) (lf 819734304535265296) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 900815587818078254) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 7969669057857863204878) (lf 15638257863) (lf 15638257863))) (node (node (lf 114910844559503) (lf 900827138058944536) (lf 114910844559503) (lf 114910844559503)) (node (lf 8929043885775664726162) (lf 7379508360984463310872) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132620) (lf 738675560167014408) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1990771) (lf 1153049058022850582) (lf 1990771) (lf 1990771))) (node (node (lf 118208171532435) (lf 810742495423397932) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638497305) (lf 8264961085922410414108) (lf 31339638497305) (lf 31339638497305)) (node (lf 65426915254295) (lf 127555161251944) (lf 65426915254295) (lf 65426915254295)) (node (lf 3178761) (lf 129756331606096) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3227975) (lf 1044936280431722552) (lf 13355835527)) (node (lf 88253503491431971867082756) (lf 7379400270195359711248) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840344261) (lf 98963563118632) (lf 125907840344261) (lf 125907840344261)) (node (lf 140752589619408) (lf 7969930263337716285448) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 95118293049477) (lf 3416479) (lf 1153040265150922822) (lf 95118293049477)) (node (lf 130304007577741) (lf 5829873772398985314328) (lf 130304007577741) (lf 130304007577741)) (node (lf 7969930299079227113608) (lf 900818886352961588) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108541542600) (lf 90169885884436) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161191059) (lf 810737553593761820) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460773) (lf 900803495874592792) (lf 134702859460773) (lf 134702859460773)) (node (lf 130855843971214) (lf 936833944174329870) (lf 130855843971214) (lf 130855843971214)) (node (lf 7986896983) (lf 101166210285606) (lf 7986896983) (lf 7986896983))) (node (node (lf 31337759301641) (lf 98960543318068) (lf 31337759301641) (lf 31337759301641)) (node (lf 499739) (lf 1008892085954936860) (lf 499739) (lf 499739)) (node (lf 135804116066455) (lf 6789032397843495747592) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195157) (lf 16376496236) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335435) (lf 3195173) (lf 1062946280089419812) (lf 1335435)) (node (lf 828746454143238280) (lf 123151745310784) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575901) (lf 6715398556030482104350) (lf 4362575901) (lf 4362575901)) (node (lf 5973286937) (lf 129751499767816) (lf 5973286937) (lf 5973286937))) (node (node (lf 110510650499207) (lf 3408215) (lf 134155989287016) (lf 110510650499207)) (node (lf 1035923583015338118) (lf 900799095143464976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466154191170060422) (lf 123152819290152) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 107761535320076) (lf 1876069) (lf 1876069))) (node (node (lf 9731956875) (lf 79169334018064) (lf 1108019664321953896) (lf 9731956875)) (node (lf 131403519221927) (lf 7895918115857467949080) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551710733) (lf 8265060179407863906358) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315497005) (lf 7969885233938512265236) (lf 7315497005) (lf 7315497005))) (node (node (lf 702645114753925252) (lf 774706001822973982) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101717107957927) (lf 819740897712603164) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027432081) (lf 13288128539) (lf 14027432081) (lf 14027432081)) (node (lf 3113068) (lf 107764488110136) (lf 3113068) (lf 3113068)))) (node (node (node (lf 9463472261) (lf 3506479) (lf 8560181053094384680996) (lf 9463472261)) (node (lf 1279055281468424212) (lf 1008918477656555596) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4228309039) (lf 7527091324072197799966) (lf 4228309039) (lf 4228309039)) (node (lf 1558297153620230170) (lf 1098969577670623240) (lf 1558297153620230170) (lf 1558297153620230170))) (node (node (lf 11476770955) (lf 3195235) (lf 7674737355146901635140) (lf 11476770955)) (node (lf 3020251147) (lf 8264925050528321617936) (lf 3020251147) (lf 3020251147)) (node (lf 48933166948361) (lf 7896107278036934131756) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 8781388846397831544844) (lf 15369543845) (lf 15369543845))) (node (node (lf 9346855575561) (lf 878288798956634136) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318457409680) (lf 7895981166252251250712) (lf 97318457409680) (lf 97318457409680)) (node (lf 130306155323589) (lf 8265060189303468556360) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958119) (lf 16375791638) (lf 1958119) (lf 1958119))) (node (node (lf 84023517546404981246148614) (lf 107212987826206) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558581) (lf 8264925057125391384604) (lf 35737953558581) (lf 35737953558581)) (node (lf 1089988771729391762) (lf 972867689868099620) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3195139) (lf 16376168516) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543626759) (lf 3440961) (lf 140749300875302) (lf 1543626759)) (node (lf 104464276209814) (lf 6641512492847125954576) (lf 104464276209814) (lf 104464276209814)) (node (lf 581699) (lf 8265105202209998159902) (lf 581699) (lf 581699)) (node (lf 1585320401457315920) (lf 7674728314962298044424) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 86321394720907) (lf 3539315) (lf 1099005865581412420) (lf 86321394720907)) (node (lf 11068532865973856010252) (lf 1008885487811166224) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595147913) (lf 95665028333614) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 101164599672846) (lf 16040911015) (lf 16040911015))) (node (node (lf 114910844559497) (lf 1008889885857439768) (lf 114910844559497) (lf 114910844559497)) (node (lf 33538930286629) (lf 810731503327019032) (lf 33538930286629) (lf 33538930286629)) (node (lf 16040730827) (lf 1044920334828765192) (lf 16040730827) (lf 16040730827)) (node (lf 16443662515) (lf 101166076067876) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782210711) (lf 918828892922937388) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543145) (lf 963856087936139292) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038939215151126) (lf 1071957876786708536) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 127557845188696) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7305658333200028598407) (lf 3457353) (lf 972885283463430212) (lf 7305658333200028598407)) (node (lf 99517413499013) (lf 702640714223419408) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026932878649893058) (lf 963870381587218472) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 106994141370981130044981282) (lf 1153035862943596552) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 6346382602072256233604) (lf 3539325) (lf 8560262142076933308496) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 6641530511643681980440) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262142083443753096) (lf 98963563216948) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638249672) (lf 108861583835156) (lf 15638249672) (lf 15638249672))) (node (node (lf 1220629) (lf 89620667170844) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 8265105198911463276568) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62127843418185) (lf 747682760227078164) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986667575) (lf 127554489745446) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945329673) (lf 98966986162228) (lf 48929945329673) (lf 48929945329673)) (node (lf 417835) (lf 819741997224230942) (lf 417835) (lf 417835)) (node (lf 1108004270018969750) (lf 81372987424776) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3408153) (lf 17181818990) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p34940 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15b43264825904a3b6a920c271058a009a90dc05d243548fe1c78294a47b04940b4523b8fae1ef63de8873091d48e600c869ca22f1b44247c45f091d11fe232847ea17742ec3c99116a46f085c1f7523588be01a4248523388ca011424352318696105a917c38307dd48b6027819ea45709bc36f869ca453209c3eb522782f617a42df52258dbe01bc14f522380d6476a40fc81f244323c43ec521f904e231290ed1fd1115486e22f848f012a486643988ef0fad485e2e1921391f2225e4748896a3c711942748dcf808a12123e0c69d0ec219322cbc65d0f7114ee35a87270e52145429d854d0b2e1ea48f192130f7219743b98d670dda102420a8db30f1e1f0417f83731b9d1f061ac82d105e2368c6c787c9103e1f044468593046e08cc09e8141028a35bc6aa832500d604ea909c6b5242236a22cbc6b50e4e14ec2a4854d0e520b4428a87b90cba1ea48f186710ee61da4346921305e21d1490a8343027a36a41ac85968f93099401a86a504f9165e6d18d671b1e165c13280350d4a22443e4827ca42b139c37b5213882a102417f8373242236cc6cc878f1b51484636986f8a41f1d7c3b4520d87c20f3c68a520b879e0f8468652098802216c480884ca40f10ec22952058de63232901c41f08a9480647c88e78f321f363e688e6a3ff10843d0447588ba11d2245c45f091547f64778872a3f73d747c982a91ee947e63778f92a3c3191432585528a7714ec35a91e10e4d001600280dca3ef099413c51e1a36a1ee229dc6b50e4e1ca417b853b0a9e36548f051f580e215ca8f9c4270f4147c603e8572a3df36cc6d3878d1b5147b622e86a3097211d28f5c7e5104147a67c88f930f1a3e6a8f3c5090aa5479635a8768a3c71ad429b854923c31da48efc75d0c9947761b086a5007209ea8edc2c3018604ea8ecc173033d042622787b4820b04140068108a29f111c8a750a1a14219828ebc7890f6547561168441035e09528e3c43b238d472e215871f0f49468633190a188ae426645b88b910c5097e119825ea0f31c548a050758cb608b40d882531f1b177c0d3c8a1102906860d0800f034d02d613680430d7a0dcc14440b3816a002c0594f79809e1202771c5bb0aca17ea76fc7d90f7f00243e087be8a6b030429a8102900323a44004edba12a41dc3c890a0904b209483a878f213120963c9878d20f1135e22687b6810f1ac423f408380b2016c02e805700aa020c7718f331f1a3de418e826f23a63f2404386e31f9e1e3c7d083a50535021e8e98fc904de47041518fa1075e1e3c7e740858d4a09e2041c14500b2015c0418f350aca3b52041c14500b6015c02a80831f1e3b947bd831d0dca474c8cd91c11faa0ebc7d1878f1fb5020e0a280850106021c02d805d00ae01548d08edb0dca20948e084d70aca474c76f8ee889af1b948e08825063a135c76fcee70f263b7a8e0c26f23a92096233882489af09bc372831d1dd2135c8e091caa3ab0e9415051c1a3820a828e9c26f0db20a7a8e8c6af0df1473e370875b07521e2a8e6c353082d472e23384d70dae127a8e4c34b0765471e2108456a38b013c0d151c3803a07928e0c1d316553b6e2b28edaa37f11941368051004d46f635b8549090d1fde47887f6919f23bc46745f38be619328ddc6bf00a2120a437c8ad10dd46e6478881ea36f1d6c3c548258bda135424f417582ea105a3e4c7c91049031e11b80c6862f0c6c18b8416a36b193c284859d0aa51f4e40d86630fa622ea8d4c01d03d920468d48810a3670a8c36f86e30f6d46c637182a0a35f09bc15151ad82e6078a8d5c5a70ce144be328912ea353240445751a785860cca8d2c5670ade3f128d1c8a30cc546867c78edd0aca3e328cfc233027209828cec7450f69466e13786e50545466632785a70aa51f9647087e4919b238446651978eb61da28cac64f0aa5210e3e98842a32723c443551918dca0a828c7c8cd11c221b244ec9011139463640388b0906b23dc41a48a3a27a22c2450c7cd1141212e45188b91095462e43788ad104544c63299130a31321ac47888c6a30f109c3d151858e0e1ca28c1c84111d223e2380c6af0ed61a3437b46ff8dfe1a0438048f59f5a3f943c98fee91b31f4447e47cb91ea1c5c3e588d70ea91f3e3e788d8a30310a48b2517fa27a45f621287a2a2f7104419b517981f2092a8bbc27104e6105a3a9c6ef0ea545d61548f7086d308841b482268fab1f544228398a2e72174403c8f7100d45c68ac8452a2df05ec12f516d88d211ac326516b8c1245a62d985c6a2cf16cc2ef513fa27e1d528b2c7170f49458e1a59161858610bc20b423f845608fa8afc3d522bb114c8adc7a122b344f442e51578b6219328aac431033209228a9c24b048e10c40d15151887610e4667514f8466072c12f514d8d7612128a5c81d104f23bc4135149821e3b72432c7d310c922f63de88bd0cfd451e0e78226907b236c41e483b920220ea8a2c173004d450e1198260a2831d443d2913f91ae44f647b88f4a27708b421e845704ae44e642d91379202204240cc8b9103144d62178300a26719fc46288ef117944c611880fd225f10cc125480d883e08ac22b80d310c609043e8c7d11019116e0a3880711ee1fba124c2310491116622d83f108b144b6115841f047d44ae1168659087a0952894c3c708721162893c50f0ae1) (ReplayFast.packedGroup 6 0x230433f463f915218fa42ac8a50c7d214e455863e90a3229c31f45079102141a200c8550801213e42884008feb214c20047c3909e10020b8c7f502e100263e180088f771eec00447c58f8a00223e3c7c700114a6e35a929aa5b3018c96c52a784364a9a9b4c6510ce149fe10e927ea58301a496043b988ce0ee295ac4b325694896137922484f31aa413c522788d6489a88bc069222d477615991dc9ef311947bc51bd88ca46f2043c465010d44be118912e82fb08d40be42cf84e20b3a14fc26f053d0a76137829c848b08c412242478462091a126c23104990a2e136828a851309b4144428584da0a12143c26d050d0a6e137829a89031194240448788ca121a24fc467093d0d5e13983568b7f11ac2df428384da0a0a12ec23304b9096e119825aa6cf10b43d1448388ca120a8d8c07923614c5e3709316a57f01e495f52dd80ea4b728ebc44923ad466e03e919aa37711948dd53658a82120a9b1c1c3004d4d860a980aea6bf0564055535d8236009a8e7c5f7239d0c26037826f063a0a7a181c303080e0c229adc6430ae94d6635d8dcea6af054c055535582a64ac29a9c2fd082d4d4626e84670bd60ee29a7c7070e4d4d363218572a5571adc955534b868645841a25163888a458a9a4c35903454d1e03792cc905b216441652ed855a4bb29a2c0b902294d0e1cf8416a68314242ab521fa43e1bd299fc04509d24a32929c6c524a546c613783af23614a7694e86f4a67b1efc43a533b8c8e180299cc30b022d4cde13783a70dc60a7299ac5090ae10a8613782a1053e0e7c18b47318ca61cc2966c26f2599225647b8894a66745cc228532188be4c82998c50f0e4d4cbe17b8344a32305dc326436f84de01f43729191053e0e7c18b836f0ed90a561338294a5db099c36392eca65b0e941f652bb84ce4b6418892baa4771b1491d532b827e0252994c6b5232d4c9e362848ea63f09bc98f5325805a07fc04b53238262009a990c5d509214c7e1d29190a59b1b8c96648cb8fbe232c37a531d8e8a135a98dc64f26254c660b781f5037d4c3610b930ca51301ec944531788ce01ec2fb849ea62b001c08b53138a121932988c24f03c91f9e47787e691a7238446952e9842a4ba2987c219261b010405852bd8d624af2242c46500961212426c901109a1002985c1ef0c654c262178382a5e34bc496c5307a606024a97ac5d525e94c1635680988cf319e424753038fbe216443e848d88be123297ac45f05561b4497a9301871a4b0297fc219008202b295bc069256e4b0297ec26f23214bee10580b0a56f4adc41652f98d5e484297bc46509094bd69518490a5e7123c978c1170fd621da977c6af259f1b5437c486b90d623c403492cea5a71b6427592d28ff323bc3fc467b8cf619e4976c38d05294bae32385f8a557119402592aaa5d317bc973c3a903cd4ae602e92b9012d4b9628485748137099c04d52e38e0a1c82970c6b10df14b7e0b781bea5131b5c23384db25114b7618e91d2a5b71a3c3488026a5474a8c43d52ab8a9a120a439d2ab10e54b66364848ea56b017495a43ad87560eb420b48bf91e222fc33f52d784de0a8296ac6d709a24b4e35886fca5a30dd43b752cf90ea445a91fd2b90125026e367923e81331c1c39540018132000404d52cd874e0a8295ec46525794b2e94c8726a593201c40952c78ade05a2910d22110d54b1613386cf072a0a5295ec04f25794b0e36c86f8a583099c3688294a57f1b648e052bd89ce121295dc87b25460a4a95cc7df256f216443e9116a56b117c36685d309214ace18f91d2a563087405952af889e097a956c38707d94536005801b22994aae47787d7012d0bce17982e3082d4aa68c98874a54f002c00b92a586ea068a951c8ad10551ef63de8868a5430bdc2a68102a53f17a4326529da3fa2312931c2f30486498a94dc72925331a4c3b44dcf88ce134c6e752978eb61aec34e52958c6e125431852938d76478a948c465229923561ca88d4837b117c24881bd0ffa21e2947c0970fbb22b43ee528d842601b405843b98dc201c424f43b7876e102c1dc528b807e053492651dd84ca477246ac26711a91fae47087eaa51317b424f5287801e002c0f1528580160792941c26705560a4c9148096a5031a6c346831d00ea0a7a46ac6c700ca0a523fec8d50ff949fe27980b2870b16943384381870a10141c0527d892a17e28c8c07d23214676226919ca4f710842158ca4a4f311243d95277807e02ac00a810283d707ac77d81ff1f4907ae0fe82031e05079e0f5801703cd49d61e8926ca4e749cc93a8f6905623e9a93ac2b5056e3d7a939ce1d1c260acc706527184da0124141526f887a1964850526d87c60f7c5aa47738a1215ca3b6c7730d0a1db2398c01d01ce454a396c7310d061cb2935c67309de19d2934c0d723961c7c16e926791f620de46d8836a4cb0af418a5263817a03fa930c75b0ed5497e3ad925d8d761daa130c4090806098292dc12f004d496622283b0a4af05cc0f248cb90b2232a92ac6b72309494e3de88c484f3099401a82d704f149460b981a2a49f02f409d524d817a040a847d08d211e1d1c845516f846645bc32642a384de1b8c151524b8c9e19c2924c671248f190c2b8524588ca193c24348578802219c42b484991d22122921c4650d76121a8cfc44b233d092e118824a9db7)) (q (ReplayFast.packedGroup 6 0x3ae405c8115049e079492b816d20863c4294ecaa315ba0aec4188f1390be116275dc06d11823aec05c8115049e079492b816d1e26410e01987c6a067201c8964f478f523dc27a2c06525d93a4e05c809b006e148c434886d0fce1f9408b80dd06160b4419e4ae588ba02e404d803715ca21a2648d36f01552b963f387bb022a05b49884a2b9ebe4bb479449a989d240ca4aad0430f5215da3f4c8c5271118d6247874b2539166646281c1a3fa445a0d6c64f0aa106ae81e900f1d72018405c8141222e4adc43b83870fd6079c1278114800f001c0378ae5016602c401f926925e9026e01b937c800f1bfc76c809b1e8e001c7a28ae523f606b2003cf5b1eca026c5728f47035602cc09e87e9035a05647b1859900be445c43b88790fd61ff431a81150232001c05c828f038218cc74946359e8e3da40d886ef1a8916665b985d51ed23d6c7b3911710ee18d444786ef0cba16623f4c09b1e5106ae7a38ae501363d940389387016602c409e8029008a00fc02081aa835b4dc49cb8c9083570974794805f0fd206ac62989ab035a26a405c8e968357017c7b48f5b035606c474b8f6104ce28ac05c938e8fd3017c4aa8f5b1d2e3db49d780b906221fa408b4c91965632440d88c02a6e32cac64881b318f54dae20183ba8013002408b4f4795ca18cc7a351538d62478a7a5c6d50df93d1e7b2936b00e2498c9c04ae595ca454c7a58f4701361bfc01f937726e24e0e03780aea6ef08749d54ae581363d2c8a98ae51e8e4dc60ac8f5c95cb3d948bc8ae5275a350c2c78d44a2a701c41dc926322a608749b88f5ea6eb0d340be515380e2498c1dc93829e973d947a5915326ea3d927a5cf4b1e8e00fc3b98480a6af0d440be4f4b9e8e00fc9c24f49a6ae405a7a3cf6501364e9c7a5821d27523d1c9bb8e971eca4e9c7a5809b043a4ea47a38f610a463d229c7d38f26f93d267b2938b0aee4d348f38ae3013a059c7af8f69191e4aec1568f5a9e8f01c41dc926324d20edc7a38f5f1ed23d247ad49a9822a26a400453a9a2a64dd67b184a31ec1454e03892631ec212e47b440098fd600227a5cf4b26ea4ec23dec03726fa1b143de503780de4aea7a5d153042e3d949c58f4b274e40dc04d857715ca3d7c04e816725764ea47ad5153a74e454a817c88f10d93d2e9d383b9205d3d261c682ad18f53d1e7a48f470f1e3d2a817d153042e40ba8a9cf671dee17047b05037a2a601c49319037206a12e482253b1a73a4e52749ce930baa3ae29d7c06104ce3bdc74b8f2902de00cc05c87be95cb4eb457252f5a5ea059a9d6cf631ece175479453a7a73e4e9a9d5cf5b1ebe4ea69d4838d1e514ea69d482ad1ed14ea695b8f62a74f01149a692f709024e9635b9340a7473da43c98f5ea74340a482282ad201d4e7e022938580e24e129cec07124c54e6e3698576a7331ac497b5397888e096a9cac8ad0aed4e4e28680c6a7231f14415538d8a4611d233cc67908e9026e04d938ca6f71ab437d537980da4a5a04dd39100da026c9319379007e4dec7b2539180da026c9319379008a003c7b2915304264a5a9c7c7bb10d1026e04d938d80da4de49b7c00f252d026e9b78f6526f2003c022803f01364dee10980a326f64e2e76c81411d2d4dee572917915ce18147b3536fa6f2003c0369297262e0844109902fa6de40ba04dc06d206e4dec98b9269252e0844109902901364112813d18927113ace81385231d654dee9bd903f097240ca81bc4c3096e40da9c4c6a30de94e1e36e849ea70b127c34092f6a6f34de403680b104223d7a9c1cf691ece1e347b853819ed2130c7b3502fa05240bc3c6902aa6ff4a8c960537d8a4647b29bdc4ad094640da9bcc06d251a4dbc93193778aee1b4c37d93758d5e3dba9afd35f222d4dce35b8482a6e33da43c78f70a6df3d9c3c98f68a6db191c2b9536b9ece12ac7b1536581be009a941c1732506495a9b0c651048d4d7e43e882d05254d5e80e82ad200d4c069ad8670a5eb15dc95dc31f254b1b7c14f5153a2a640f42519034a2a712dc25590328137403c156809a9de3113c8a1409b9de24114807904900c2454c04d529783ca4a0e0f484472285454e3638061105621ec8a9903d095a123a934c6e5093d498e36b849ea36704443df5179a69a19c28a9d3170f1e4122480c6b50e4d06f603381bc91ef016c94148f18462454a477c6c9257523a603492f491c310ac934453b8e0e14ea46fc26f2365236e2329364918701d49b048c1807e4d7a45cc06b26ad22de10d92a4915b1b4c37d467b80ca19ea455c6ad0df122a60a79262914f119494b48a580d24c02042c26501090946116825084af08b412b48678ca645e213ec26504f909de132827684f7099413d42418456090211dc22b047508f6115823c84ab08b412a4253845a094a14bc267052d0a4613382908923117c248429384ce0a4a249c45f0925206e433881a901f219c40747f390ce1fca429c8b910a505c645c8170911322e445b485991722222401c8b910051f1e42c87c68fbf21643ef47c5915a1f1243dc8ad10f5221e46d888690ff236c43f483391b620ca3f8c8db0fe121064748840906323a4418485191ee21423e1c8f70f85221647b888490ab240442a484592022112447c8e1111d1f8e47887e28a0f23bc28347bb91de1eea3acc8df0eb119fe461867e9103) (q (ReplayFast.packedGroup 6 0xcac08c53ab8d7e0144243470b8e160b3a9d4c031012d4e9e0bb85be82af0c740ab532b8056015c99553a382e60dc40d153a189c24bda9c7c5ed099e49a29c6c37305114e2e01586c1028a232e3a588cb01294e1635f805125ed4e062ae937d8bca193245bc04b116d18d6360863491b71ac427188daa6ef014475f5371809e4a4246dc04b11b54dbe26892f6a6bb15ac32653498d664d161b88288a67b1abc37b53218d5611d2988c6ab27194bb636492eca5eb138c37d52ed8056051490d450b8a161c32956c34b0769055e0ab833ea54f128437f52a58d960a4a94ec1c10fad4856358921498f70edc1c68c7aa4ef01f415052298d96016c0a18311012a48a414951ed82ba0d128c4c4ed0dfd412e36b86fd89b61bf2824c0791d7d411e1d183eca08340fc150868105120a1c1b382e1062e105c1d0829aa07f0bb41b68282a07b1b9414f503b85c2105a190c321068540e6015813f206940b6364805d00560514816848ea06b015c96c902da432024a814c06f0161409e3dd87e18fc20372811c38d164d406623a91890de9405e01d836104f54036032838d0529402e35e82889ec31b5c37e4f4781ea1552794c1c702f93c46036821101613b6635982869d8b1ac46e74ec3838220722ccc5990de93b0602183029d7f1b643598ebda5ae0a7c1449163050d3aee35f82889d731afc1434eb7a06e15da75ac04509013ace17782869d6305bc05c80331b113a4e03682110155362622f933d05d51f1e3e3887d092532468dc83c304f52b9603780aa954746e413d4a5980e2137c0574a2b808a13ac05749a9833210c44aac653049122de2a08480911700f435286f5118e464c8dc847523ee1454168928a908f15042d7482f807a4d2413d47bf8d8e0abc14947bd8fb21f5c8dc882704f647dc149829508460d7415e843f0f86211c1cc455b80b60abc99245558aaa190c2ad47398dca04ac14f470982e64d7492b432d865a4a92366d027013506ee0b781f303750bae03393208007000c76c416d85d61c240b64595806e148c2ca46798cc2214445845958b2a2234445919323fa19e2193c34b06f50b2e371829e82330c9c20b411785961a72003c6470ae9000e00180071eca046439c81170f7a3dba08bc06309424d1c7b886cd091e21d48c9806f1ed2045c7b384e9043a3d8404d8e9711823d7239cc11900c63d942448003000e3d7c39c84f31ece1e4445b47399ebe01bc2508f690d8a1e3c2478f711ee621dc37187a911a63db43a5873906160a7a3dec6af258517463258572837b4aa496c41ab8d161c9a0b6c0bf059d0466003811902d9045e08b8f688233001c00181192032137c80e87930f1a405c9a390228233000c03792bb023215dc00384df1ed1046600186e7022f4e8c3c693471ee1043636988aa80073d7476c8f5b000e000c2798f67021a001c2508f650232000c27581bd02b2186409e911710fa20b443b87eb0da2018490e81ab022e148c2908ebd0d5a484475f8311255a0a5a08bc0611d6a02e4292811720720c443569211207506ae7b08eb30a4614840d541bd821a001c08c800309be13cc64887bd037a4eb47b28621170245e42c78b7e837b324400384eb09be13cc37384a1010217447b0410d800e000c2798f67000e02a40f784a10232445c43a86d108be0184133800309d6137c27986e70102255410882171ec2174477b8f29275a05bc01d87bf021a06f22e8c3bd0ba2183c94e45d19eca48745518517057620bc4d485d50ba2173c6c48854935345e45784955800e000c26f87bd8f7a22de7a38f728f7b1e4481692f90aed06ae75e87910d5a4b3c7614119800e000c26f8f628007001c4aa8003023206ac7ad8f671ed2001c27484a11eca445c43e882d10ea018c22f87bd027a4e2c7b08f29135200fc46092ed002e3d7c45b8f6e8f7b001c27484a11eca445c43a91931ec2026c3de81591d2d1ef600384a1222e21d42748f6108be1ef47af8a2b008202ac9538f6e94573d944d4d193275e3bdc01d91ed0a2a148493b47e98a4247b23dec2ad256e0f3c52c41ab9eb6018c250911710fa20b47b3821d14563da20b6c16d1ecd0466003811902db13747b1411992aa3d9a001c955000e12847b2806d0fd223049c589a900c606ac00190110f7a3ac2001c00708da018c7b2845f00da23049c584a104ce1b4488b887510ee21f48c987eb105a3aec0b68ae5022a0464001831123da3afc2908ebd1d8a14ec76041ab8356403c274900a8357018c244845f00da230425082670da2445c43a887710fa1fac4168ebb035613a475a816d268906ae0d58f11274126a64d4900d09ba403a4d4c9a90fd201b413380611d26137475b903e9d270184133904515ca3ae24d4ce9309ba26a2749d03d09a640d23f4c4a104260844822900f274240a436380610f1e412c82487a9208e23bc188874b207a0a4c26988270fd240d24aad04112aa4bd47ad8f6900c23d94003860308da13d403888c127163a4c74b52f5a746085c2e08ef695471824551504189123da47b9878d1e8f3d1c2bb49559ec2001c269903f0f1a2554820521da22e48742c952779ed6410e17b92769e1f0c2c19f4c9180da3242748c449082d05b68c9806104ce093c0f281e724ae05b41c3829702221efc7878eb500763a42787c09b00663c3a75bcae51d6d3c4603682111182) (ReplayFast.packedGroup 6 0x102420987270d6a48ba395c1a90c9619146b48d7d1b2a22e46c080b1118202ac96d8d851b7a154c6df872b06721be496d829f1afe363a6dfc235046e53426dec64909d613a4a6784d30bf609bc6bf80029b0b08d411b86950d2e009a6c0c0711b2a22e46b485d09aff36441548da89afb371c6ca4d699ad2057c6ca4d739af617046ce4d69a96a02cc05584a109de13c426c805500d601bca5f8d7f1afa1ae46e3828705f635a46f08d850b8237a26b4c2670d8e35cc6b48dd51ba23ac46c04d7d9afa36f42e08dbf055237a26decdbd055237826becd85055235f26e3c2f1289535fe6e48dc70b8235fa9c6c6bd271953c635986fa903f207c8ee54c98d7653228a5d14b23ed123e254848ea9df056c01f80aea9db08d411b826f00fa009aa75d2bb0ae953a63258237046604ec1928570a9cf192c1188645046e041407f804b0aa1539615b81f70001538e36b86f8a7170c7403a92bb271553861538094a9bf013c0d254dd874a0a6aa55c4af2955536e6c882af1b515366370849ea9af1a8415786f4a717192c6b28570a07b107c9374d77885a1e926b5d13908a9359603e903c9abb131c35282b52715354e41b88609aa3354c6a8813f028235726a8cd51028635aa6a9cd531aca05146bb52ed895e4bb2a6ac51d10a923a625988e8a9a707e42ea93bea9a31a1c3448026a96b1adc02284e5296951f60c4947ca99f08d411b8465008a009aa66c64b299704342b84f4b9e9617f2a64c4e108fd531e34586f6a3d747ac06e428b809a0a2a979c0b925e552ee35b94baa98b1384a5d54c380c64bca248c05d09210de61bc81a4a4571c1c91554c18b4605aaa5fc2350462067aa5ec6b7296952ee29f847ea97308d411985ed03c952de13f82fea96b14fc24154b38556080c04b52db846a08dc96d54b18dae15c2a57c6ad09da1bdaa54d4a904f152b602c81f1012152ae263856f1bc552a641187dd0105529e23a92210129529632c9488a5bf17341c3805903e24b7aa51c5eb0769528621e845484a706c41294ebd8dca01f475e549f86e60a12a4ec0d90481526e0eb81dd004d0a2e1bc828aa267119423485508e3b1c743899132a933111c0ef825e8edf1a34340876ea92f111c0e5825aa92b073412e5493839a097aa48c44703b6096aa47c665028e52363f988baa91703e4126548984ae0b7e408866085b70b7c1fa82daa6774cec2bc54878852034c1205485a19a39e425490e8a90712ec25c8e8aa903434c73484c721c151fe0858166a8fb1e9c9099478a26744cc37a547ba6fa15caa3cc5b30c16171aa34c41d087a51a2a3bc41d286d51d62cf91e685171af41454335893a15e2198c335081a0cc2a26c431289951ce9f691caa8e318a41c254518f125142a37c3d50f315036a06885ca8db44f49b348418ca2455216cc42b0e2e1e8447c88fb108220dc16c546b81e6091aa34c71722bd519e371829ca8cb03241225463857a2382a30c5bb02f9517e24e8772a8bb0104057545b8b3a19c2a2cc6410bf94f5e1ec93d6a8af01d414d5455a62e49a41d95453a86223e2a28c1d30769513e28880c6a89b0664122544b8d720a1aa24c6510709511e3b085bea4cf499c3d25445874a01e48d6544181925102a21c65127f520fe03c829a90331ae41424363903220fa16cc27505b20ffc1b1544182fe0912a1fc59f02cd50f630c865ea87718843cc54398c32171aa1bc2bd05b950d62848550a8674fa442e5431912e171aa12c51128490a6614c9258a85f23fc9b3542d886603c41228191032e4f34321809d004e4904a048153018d50ae2d5924aa84f03b4a13542985860ce40958745089a0ccaa13c0e1004d509608f80c68a2f145c2e154238d6e4bda44dd1710f45210e421889aa7ab1e649ea87a2a8431c548ae541fa7a614a2a0dc6512835507638a8528a83744bc124804701ca06440135407884e501aa0cc1a50441505e14e919b0e7e15daa0ac6df0539504e3288248a81710cca055411854e4162a07c80f113523b643288eca81b44f43d1540b8ca24f32a04c0f1048a0c1417f81970d720a22a03c365108223e43d154058dde1d52a01c5870e2a500689f879ea7ff06641bf4397851e0e5a9fec0f104894fee2d28674a7f318a433953f78c5219c29fac7150f3d4fce314849d03a217fa9f8c58720f14fbe37783d921694fb647e88890cbd4f6622593d8a7d7183c3324185830a08fa8c1d18306c94fa689e9186a7cf4a1c94653e587064f8e2088300a7c3103418053df8c7614b29eec8970b854f6e21180d90477063411d53d9824e450a9ebc79727ab1f3447c53d390b223f29e8c6bd05094f3e47c87cd0f394f36078824a8fff201c3ff53cb8d6e4f2617f93c7858e1c9a9e2c6b50ed61a4c39353c3809a0a0a9e0c65104954efe02d84b30da2025c90c8490a77b082c92b53bb80860a1a9cec4df273945160399144a7731b4414953b78d4a00bc3ec87d72372209c042827b0f7e108c15e93b48107025c0418000a76b1b1c02d87bf052a0d1c21f87f5862a20f43fa53b3a4364ec62c393b0a367139c97b467d827a486a196c07506590a46024828683771f5c3fc88270fb2099c806838d02de19f414891b303754ec64358474908f13844235349809a4d22417c6ab105d3af635f80511d794ebe02686bd06f20a229d6c04b09010cae26784808233)))) (q (q (ReplayFast.packedGroup 6 0x311c21b844d19ae2b6408791a31a56196c12b88170fe23ac450887ad23153d2e56c8eb1142237a46968403019247c47a58d28a3e314242ce8556a3473ac45088de91a5a113466b844f188e2b6408784491a1a10dc20191a30f5a47c48c580c9243e19b412593412415487e56c80c90ce2092c2ce920b97b6035469451f18fda1fbc89b913d04a206bc8c38b6919ee4d9c4208bdaa317335c6238ad9021e462c0a38d290af614246f28556a3473ac46f48d2d089a335c2278c4715b2043c2248d0d086e100c9fc8b69035e094440a88010ce6180c905820502fe061c1248bdaa3172b646978587028d3ac66f48d2d15b219443278bdb1a5203542168241101e23fc3d14a119bd234b456c870f1d6234a4508865117b6035480bc42d0482203c47f87a6942337a4696901723162da431491a31d6234a4387844d19ae113c6238ad9021e28545088437080647c45ed86730e5a1eac9f9941aa3e303540a387ed0fde44dc44293df04ad462e8d18eb11a52113466b844f188e2b6408784491a1a10dc20181af231609428d1ceb11a52468c56c50179d6234a456c90172347161c69750179d6234a42278c47086e113466b8ad9021e34ac32d8257102e1fc42019016a317205c3f89017828e03247a5c0d504962f6a758cde91a5a113422785090c9e1674758942323ce37943d686749bcb37942ba4eb18b3a193c284844d089e103c006800b027615d43b987ad270e51ec3374df3809e508a6f7c653049537a656c8de90cba113c56c8d2d188e196421b844d19ae043c3e9c7d304ad37b606a82409bd3163c6974de5a49e01dc2b84de38a12193429e85748a9314dc2a4864c873b00c43628621012e1f5c8fe860909210e6e1ce83f907351efe02d87be9bc31364a77482fa37220ba6efc04f090d377636c86fa9bb701b40b9820b03d1376617592a32019373635a92ca9b971adca624dc980d218d26e2d21f0525370e2cd87729b8336746d384a51b41360e3558d829b0301a46c04d83807a360a477c06911dd36ee01e93210a2a4b2a6c6c03d0d5647da6c5c01b2471360e23a918b23ed35e66bc81fd251e208a6c0c6d126bd35fe39380fb0e5135e6355901694e735e452f818714e535e60c6818914a91fe640e87f9037d35d66d58d718d6e012c2a684869adb1a8c23a4d5b899a52f245cd1a30f49055e0ab8d948a8f012445c41579b56055c2078d5b0a8e1ccc3db4d619b1e0a9c6c84d5b8d5a4b3a2a3c10d1b02151c3568dcd1b860aac1788ddf293e37ca6acc04d1b8d151e2a386ad0fcf1be434687688a8f1cac6b041579b561cac0ab85470d720bc4a4f87e729b635823f3cdab0a8e055c6e3800b081e4b3495d87b68a8f3d2c3958d571ab2151c00580751ae21f9c09e813f1afe35b23f3cd7d02ae1cac6ab8d5b1b1635646f4854700fa378c2ea84b31b8200bc0fc8059260d151e6be81570e56355c6ad8d8b1ab237040178de903f2016432492cd1bde17f42a387e70fae024c25084b324d2378a3f3c5d703f201648fe87e70ff24ad46f18d6525fa0c2c18e83871ae24c540df45478e56355c6ac8231027a37246b8813f028635b46f282f70a8e04126adc2350c9208cc03c91b1074a4c7c2fc81ec9ab30ad46c741578e56055c6ac8dcb1b7535666ad8eb11abd055e3958d591afa371c178804d0092002c0148051257636340ab8d550e5635646ba8d7900ae360c6f48ddd1ada378425f8203017204fc04990350fae378c3f393391ac9360e15b8d831bb217046ed4d8d9ab2002c95d922e9ab337146af8d59055a356a6bccddf056e37b26bacd79056e35d26becd8d0e56192c6be91f10d5a4b6a6bec64b0c8a371c178804900a235f28f8c64b1aae4e2ca75864b23e2355a6bfc231046e35fa6e1cdcd054e370a96dd04b299548be325938b0ae936e602794be9aaf36e46ab8d5ea3df1e241dd4dd58256011c0b14d8d9e96363435c82f1231236a415b8d99293e36ba6c6cdd51e9535c66bc82b51ae1362e6c682b51b153d2e3958d549b8b3d2c6e24dd5a312363c15a8da89b77377415a8dba9b970adc6ea4db99b72372c1538dc09b730abc15a8db89b8b37741578dc49aaf35641548d569ec31adc23f4f4b856e0aac6e54eb185660adc6ab4dd59abe0ac46e04dd183a6088a6e4c23704660c7409d4dbd841602aa6bfc2f701fd22e635c82fb050d1cae6bf872b1b023642395c72b1b320a9445c4d7f8e5636646d482b31173363c6b98d948e571cac10e88b91afe4b348f78d818d5a4b0a6bfc72b042208743248d811afe1ab426f8f4b273936066bf8d810dfd36160a98d949b0313c4a6648b980d601bc03888b91aff36546bf8d731b1d22e632588b88e571cac6ca48b9821a15e2395cd730e5608d41198d8700da07940f183a9074a363c45c8d7e9ae7010c6e348b98dfe192426f84f30bf11cae3958029008a010c01f80411b2a22e4341868b1b020b443918d671b1e36743558d731b46148c6c2827d104621bc990809b09421bec6d44d8586b24f146d74d818e56192c0228645007e01046ca8d731afb154c3964d7382be35cc0594d6f8d5a3d8245cc72b117202cc250800b007e3654020804506860c2c6b38d6909ba13cc2778da11b5253a46d180670d8a35bc0a092f29ae713bc6b4cd731b4d22e6395803f1b2a0114325864502be154c39580410086) (ReplayFast.packedGroup 6 0x1ecc39d950cac4f03940634ded885a37b2b12c51b0b85588e24b8576ac431d1419b561f894e39aab0ec34b0761586e2c3852cac33097c0399142ac2f10bc0ce80f7048958567ba8edd06223e5ab09c03f01555846909879eac1f190c2bc560d8a1215e2998c5730ee64cc2b05d2110df2582636a87b6ac0f12542b85605807e02b2af0d5e11c81580e35686af2a71580603580af2bff003409d55fd89e21bfaae7c7332b9d57ee4799366abf357e415882ab1eb557e670782a51c1957deafb82ad05563872afbcf7f056e383aafac6d50f161a1437c55f3a6ce23f43e893a4abe3419472082b12029575612f95d5228557be1598f5a9dab01d403c8ed4a3b701cc8ed4eb185023ac2af6c06f25ad531e35694c70e4d226e210889aa2cf182c8b355eb83be0ed2af4c5250f494cee03c933aabcf03f4af2c6532681578e9b685faabc338d41548e8aabbf0c7c1d955dd8f723ec246fc44f11bd576e1a6817306f557663c487b6a99f10bca67837aabaf1c647eb55d58386496aaa9d5530bf5574e3a48146aba31bb43ce55cf8eea1edaae6c50f0e761c32ae5c49509ed5726abe8decab8f1074ae2c65b2275570e1ef8f88ab831dd498e55bf821e44eaadec41f1bd956ee39987752a2156e609e9522ab6f1ee47ce453188de14c2adac3df08b156ce1399558a547113495183252285556e3a2955aab6336548b155af858e105a9b1c1c926c556b603580aeab57496c8a1555781fa555aad4c4212ad9569eabe823eab4b51b442e8456ab47097492dc13524b5568620587b6872f211441d828f078a0e5aacfc229044601b4057559d8886095aacdc9a91a654c8e09b9322a2c308d41a69160ab3310b4a17823eab2f18ac11355958f721ec2ab0c7b91e9504ce0999560ab2709fc0cd8380a7ab18849ea548b833a522aac8c6150c623e92ac7c10f08865412a0bd457282d55fe1478f76901720dc40543ff87be55fa1cbc39707fe0c4aac6c76906f94c46988837b05021da4346878307660ed4ac5c079053d56263b4837eab0f06540ce8026ab0b08c428486532aa215c2ac1d13904a156061f083c916c955fe1e48c80aafb45cc22b557ba272115aabcc43d07c235ac9055577a272095aabac3df07c22cbaab9c08b1c3d55c621d843d185155bea8e91c6aadb547422b48df91be01d48a1556b88921edaab4c5bf2625540e3299502aacf0a3c1e29050aacb2dfc0dc8b20aac71044203837caac304b4013555f8326009a691cb651a4606c46214863869e1d9a401c80310c5557638b8cc48ab315642708556aab71134a8882c302724ce48d88336aab30d340135487a90e50be407942eaaaf194c126550d8f0e5432aaac195004d554e3238570aaa3135c32686e10ec217c43c554e78c8a192ca738556aa9f012c27f4117a2ee045c20b554d887a10e4621554b80923b62aa4c3a90f6d551e03a92d6aa8b092c12480472499550ea43917308b1550647f886508b1469e22691a6aa7f0d3c20b553d83720942a9dc6850d021e2aa9cd4cf070554de4668820aa6b105c8bb82c70d39545e2179516aa67233c39a503b885e0d9c81d5531803a07a2a91c7b92a4554be3b49002aa5b1c547fd552b85ee3e3aa94c06f0535549e8ad8458aa4b44f43d25523a33a5402a90c0c3059d547e22c951d90ba546e89e8de8aa3309fc1815517860254561b38416aa271ccca88c44f0f6d1d063a0869caa1f0d9c183550d8f061a72a65c71f2995142e163850aaa17166c2aa550990ca1152a83d40d238d541632d8256aa07166c9a0550186863e72a7fc1af04a153f621091cb11c223fc1fd886508ad53ee2238416a9f320dca3b4eb380923acaa7bc1b929eb196c12a54f38e2a161ca77d13f29d553b64329238a9d71c543d254dba3022364a4354d787ba1162a68c7171ff5533e2088306a99b0c0c18382c30685532e06b82dc9073216441c54c588620922a5fc4950bfd06ee03281baa76316349d8542da59650b2929c4a324a516562518594873b129c1ce54bd89e237726ecc6d11bb137262568dc8a9731b1ca6b54b388424572a56c05b296552a601a94a8a4ef1b9493b52f180c64bc231ac4ad0c691b3625c86cc8e63003439852f38a124bca247c05d091d51462249450a8fb109ca3e42538cb6094a9ffc02d29590b661ec82d8a62310c49ff4185884a0612041c02b0105156e264855aa05b12bc81652f58d624bd239cc07d0e714a8601a9310845f012c9504171845e05c2283c4610a0d5276214949ca96b10b412051f18c9e47c26f0c0711bc14c8601e9320a77301a49dc549f80f652e2a22c6bd293d4f361069444a77b01b49de538f88664f328afc07b271d22a602388a8a17710848af50b1a1761e3c3c690b090cf08c4433541b8d76377a9f9c46729d93ae60288eb8a4d301f493453e38b06198a9d2c187272f10b411f538b8a1216742ba535f883a114238ec7190e394ce6225813904b54c5637085f1093d4bce9d28552a5b710cca0d52cb81e2513295ac7b923394a8e3dc8108a51f195c330523987c21162917c1df272d487e327859d0cdd3e367c68254a417196c0d88254a34704a40b1518b8252450a7a5c44f0f653ac621793e306f937a621087a2942337a4696844d19ae113c6238ad9021e10dc75891a31a56196c12b88170fe23d2c50886750af6051a508cf4b089e)) (q (ReplayFast.packedGroup 6 0x5282b92c0d5170d5c8e0778026ae430d2cb8fc449076131be2218c6ea7771ae49dd4f29869a3ca2b8ec60f17294f9603a93e4ac5f58bc7af571b801a002c09d5719aa22113c98b825eaa6b10bca9a5717abf23e22b5ac1c5043d5a0620187b6aabf110c66c5515a1ce43fc25a8e76872f10ec1cb53e5a82e0b2cab55067885e4f92831c40b08060e0a822c0412abe02c23c1c4490f065ad2815c19b00a537f66fe902b1d4604fc70c502b8282050c6fa4ee580e23a3e02180ae9023204412a4dfd9dca3a3c0a28dfc9dbb3b74b408f8e85bf196416f8254a023035c0698b92a01f10f4abb500986da5452718c34b1d2138b61108371044d2c9e59383c9165138a671890091c5a0aa415a8e28a01338c415b82ad1c5138b671682af201138c6718900f054a0ac4714500fa0c60a9c72b4e31a05640441558e309c77066c0c9925a9c5f411471782a9056a38ea717ce2f055e403a822d0451d020a9c83357158eb65c4e35d8768aa7310bc025804f2a7141662088407070538deb89905120b20adc71b5713ae2639341568e42ae270abc1559076ae23127c34685bea9135224566570f869a5c3a2f8c5f126b95c3e0c9817cae1b073431585faae1701cc03a961cae130a947ae570781aa2ebab82d4f7159958d6b1a8458ae0710c41189559a2ee556420b57018cb210f421091a0adff108493756fd8d1a1a043b4558d84da09ccac656fb81e637baac6c69b0d125632b7cd13d23955bde32c8256adeb196421e87d2ade7110ca5254898cb21104a4456f18cb210f4a4456ef8c8e15e2b76c3dd078e2a6ab75c37f0eb65622b74c8890cc91e6e312879aadcf195c85056e587922982ac4d6512b11176e32b85daadc70f3c5664ca188563282a98c0152a615b860949494adbf005c00581a4a92f04a4a4b563b8afe58ea8b9d49d22e6596ab6ec44723155b6e0948ef0ad7b110c9055649885a201c89e94b50f4a0324b5e547da66e50543d843ab87560c5a855c71728f9348e3b690aa98bf317c69146bd8d7a1daa6bcc0311af11546284859b0aa1362eb5f8d8b0d3957fe03595ff01595596b68964898bf317cab250938e9a424ab6cc0f72daf065c12256d587d23ec2b69c62b2c555b4600e80170275362e6c5802102755b3e2b7856709e91cae395830686af1d8c1ab423b884a08eab66c6b50ee15b2632981972d91555e2199556a0bf0abc82f42bf857e032c16e56cb8e2e42eab64c0f9048d5b1e24e807ea00f496c80380268f831b843e056c58b6611bc2e156c3831251e2b3fd67f0ae959c60fe9478aabb59c438a955cace359c466456c1846245dc32988670a1245bcad556a1884a5a8223ec47d0aa95afe00f801902750e661e08398ad7b1c3c18156bb8d3a543439f87b6ad1310b4b4456b98eca16ec1ab56b7877e59b2679d6b719e633f2b5bc3d50786344ab5ac35307655ace1aa8416ad630624a0356af883e115ab56c49509f9572620f95c8ad57109ca7556a9ad1a23648c34101807e0402b53c35107695a963c4931c91ef12cc36888f6abb31124aec4365831a0d92a37c60928dd33ce1e48cf2a72301a49c893b8ad47456c8e35657acae2022b50d17f10ba5a7e1ea84548e170c941a0432986521c2a473c8f907b6239ab4ed36717995a6e21e8456ad230bfc35c9690ad330c04b4bc0492d2b1acc1445693856a41dab48c04305115a3e3878554901f203c47f917cad0f5a1c8be568d884a063411f568b831a501ab44cded11b253aaa7bc44129ed3aee0288ebaad0f23f43e88184ad0b0c1418096838092402ab17d62f1f4d5a060a18e10acff15e424a85aeacfb107416e567b8016067ab3cc0150016040a9c1c03f27050a4621882908e831d04021837aacef1284990429183320a44a2656738dde59cc3d155858e8a56123f3c6af0fcd59d634686f8a03b407419b4e41855a3902b39c621279d59c638f8d4cacdf04e499c85090e8a4c742ba960d0b364c5ab36c43908a159ae35986af0701578e24a95e298bf06cc0d78c5eacd31a4c345878aaccf1b8c3c556658592513a3a0c37b2ca20a1a39ec73d0e81598e345872883b7076c0ea8026acc31b7c96b4e0f9c3a383c1548e0c8e17030c385502fa05e4a82a45c6530862522ab2fcb6f0c2a34dab2ec5bb0c9956ae8b695aaacb7107422b5659902a595e4008204948710c411886531352219c3988a42a4cf1c5c93356558eea1e52aaac42b0f49290eaaa94c4947f28fc521802685235944148837aaca723cc3d1565186f61af41bf564f888e0eca933c42b24ce0b72a7dc34b29f5566e470959aac9b10ac3d1463d8b8618f4294564b8082067ab24c07303c5591e0bf9598ac8b1c5cb21d15b08ad58fe20f963eac83456422b563f88765692af5c34b2bd558f62909320ac771bb43aa56399aca15da2efc77f0b6618240dc85de9dbf0d2ca284e3d9dbe025a71cc2b320b138a671c8e29056638f2b1bd61d05960ed2afbd5f71c263ddc1578fa6ac131b4cb04563591ce217aa08c77f0b663e3632d8f8c8fff1ffc104501da5fa15e2803c1c904b938ae715901d28223932715ce2b055e0ad4803562b892a17eaac0d5812c56322ab19c41f2c63061c11f562f85523dda14cc1cf053158b6208836b060155d6aba8c8b07c62dba812ce5320be0a9c8124e2b9c560aa471b562b879a0f8c5b256298f6a) (q (ReplayFast.packedGroup 6 0x149c6bb49058026248c347868708ce119433286630c06196432b89050b461be427a490588ce11ac49689052e1a243cb4489be920b258cb4486251209258e3128968925b2934b44892c92b7004c491973b12b50096009801b12ae00924adc46708d6199433193eb0c4a196451e895b2e1a26ca4abd36711fa222449fc6190cc9006e00d97c308ca19ac6ce916c804b004c49189310b46006e343869908ca1da486840138026006a010c66922d9006e34386990ed211947df401392ae248ca3688b111ca1a1c34c8769145a28c4301857b085a119c23484650f4657cc47e87d1296a032401091e1002618ac4b186610cb224fc2b9812912d2163c4824013ab3205fcb548a310c0615ec233801b002611940128a3713fa292427c86e70f3a1e541de87750efe0e045068ebf08924722012c9b70cc1008630180250036004c0108a3f12b64a3c3158a3c945b28c42bd862d145a57cc4ad4a37abe624c40548962946315ec232846709ea1a3c34386f8945b193c8994931ab7224c2514c5251f752856b9d89e8936f195c32c857b08ce11a44db8573025229342c7892c93d3186433049ad885a201c89e95e92969255e2918521202d236646c8d769247248c343869908ca1da4acc97b51fc9248e30189e91452248c21686950d0e28dc3938715117236ac518916d0cd23fea491c9e91452119c2348a15135a28b44ab8a310cb2248a4d6c46708d2196c491c9ad0ae604a451b96891245255e31495f312ad28564f48a29142a28c48a0c66d1b6e5f2250ac57b085a1994458913d29d628da4f4d777228215ecb4789ad04665f245188665117659bc43289e9238e2852b47c6590b3a28c28a0c42d08ce1194899864f146219644d693350ee604a4399810b124628dc2c791412d1e523abbbd7770af65f1cbe4977914615f26333916caf8f15ecbbc8a310cda36dabbbc4652266193c51897770cc144ce23484652266154c38780c9202d5f162e09598af8711947e1554f807e553a9a1c3a126852e765ce818716495f06037930caf7f015c0a184c701295d4e02c9752af7b1a9437a5753805e07dc1588096a5e302e409f92f0a0f741ecba957bb88564592bc6c04525211a9e353978caf675ecc7ef8fd3095a3f1abdcc6f30dda302a2e9c5d31e66175c7e745d38baa174c7a057b79e125ed62e08fbeaf675ecc7ea84b11f895ece26184ab1f9121ae251886b2c795ec627586b111595ebebd78c9f0dda324abd7c6ef0de6351abd6c6e1114d4fce02893f31d795eae2739384af5310b48b88d769b7b01b46de57a7855e016c6e257a589b2057c77257a380c605042ca57a180c64c9abc6c0372f19376e1c385cd1bb55e7e8fe979d8d8a123abcdc05d005a07f404b5345809a4d12bccc15f01651c8638287470e410a5e4168296a9474bf4a519268af2f01640fb93a8af2b00c43f45303a606025a9d1c04d27454c9694e9324a6ff4dfc91a579380920bbcbc8c14f24991f0623387c086f301441bc578f8056051404a578d8a4e11d29d4c4c127513a3e0378e8eaf17199c9be48b98b061c5445c57898e921c1416b87209b8b1b1c6e257879c1e0ad41578f5aacaf061cb2b9630ad0710ec22b83f50629468621e865923411f4e32c87d2abe30f24b36518d830e4e5c8c69756a5f70dccb414dd9854a3762048c06d00824bea002c005012138d6af882ab054a38d2bc2c06b0159538601794e0aa970bbcaa5578389e21bea91ac6d124695e062c4857f192d35067af8f77054e384a577c03d04f9162e2c58ae90afa2bba2c5c58b0b0a3502bbfc5890b1e2b8ab3dc0172cf55df63128664aef706bc22082deaa1f10bc208950eaef35cec32f57779162201c89e94b51aee5a3e064968ea5934e5c9648254aeeb1684338543d8dde0f343ce451b8c3216cc32b943d115e22c444a913d0b861e8c3cf83f70a362152b22c4212c895dce22a90990cc95dc639f8570ad3f106cb4f57578cae183c3305453a8a6461a83dd757098212d483d45df8cb6177a1cec05d07391cc61188730aa7b1104a9e538382b24e0ab32c1312cc91ef601c87bca76b0abc9da53b7855e4eda6ddc6b51b75502621994089b13019c6c4470980e61c22a2ac07b28a941c620f9070ad6708d4b59576f825205a2758c6af1d615db62f69758aed75dac0834e619cc212e4740576b803a067abb4c5750a22041abb3c42904815d9613f902aa37f07148df5763802a002c0835071a6660902794c1931e51392672482a720a9414e7229053055641c2b79c10f2de55d8646c91caaebf10f4905575d887a480abadd1cb15555676087959caeb301ec24f4811802a002c07f470d9022198a166c2cd0e195d5e84084a9210d5d56a9c8480ae6b5ccc73097351d015d4e7268e45094e391aba8c681093d5d3e205840306f95d36332974ba1321162ba4c01d001e040a751c5271d455d1e0bb819eae6f09b4b9b57458b0a162c5f257439c223e4c1578f74ae83130486554fb846653eab9fd38505de1552b9ed58704915ceea3688b0ae73107c1205733ae66435425490f0ae6f09c41805735894e39b2b99c4b509824302794c5bb1e515cc62de9588ae5f46ec23f8f790d760e0294cce4905564152397c6b525321cbab95d72b09015cb630d860516d954e60289538ac5b10bcb16572b886206740258244ae530c9c0f657278842) (ReplayFast.packedGroup 6 0x20dc4329727188a113c12f91432c32524c0e18d2522d605fc0c68bd925b64d846589365017a2b5c01396c9113634841fd94cab02f44dc8955815819244bac09d1430026097ac08c5a10ced596621e965904a9603e1f0980d884236bac05d3332c6128360c68a0cb013225c40a58078e7e1cec34e5805874a54a28a5c02f054e016c8a58294b0070ba417c8416a9d353a42e85801814e028401357ff8e4e1ca417b91e6a94f00c425d805b294d5ff605e804700255fee8a1840304954eee75c93bb0aa95fe6369937a954700e437a88c703122a8abfbc1f12f9d5fd638386dd0d395fce7ed8eed02863892bf8c4212d355fa683897e92f515fbe227916eafdb11e407c8552afd752d46bb97e981925f9e38791f0afcb10843d1915922515f8e2d986570bb95f8632785ab0ce95f7e0e281cf2cbd5f76287873b0ae95f6e36f831f26860a728a2c6a30d821d1c29390188f1738c43c5401380264512b9ec0132e7954d60099534ab67004cad94e3b802638eaaacc0132ab15c0e0099702a08b004c82255878026561a0edc01303b5401e0099006a6c7004c9b156bb80265aeaad1c0132b451cf6009873c9487004c52155d580265752b14c0132c514c8e0099322a4b7004c92d4133802604ca08bc013022d5436009950ca457004c91552db80264b6aa4dc0132935509e0099426a85b004ca16470980261c22920c01324811a76009869c804f004c013563d897658f2648c6c700b60ac401797db052a32441e7809699231a9464887d8afb7016c35282b1005e20a441591b90fba09ec1ed8096af230bdcbc857d980b64edca7053b18286486a75fc04d1d7d494e36880692762494cbde57d7842a1384a6486330a7a14cc94f57d580ce18d2be9c06f261d5f462d9945285970b2c1da829aaf9f00bc02c8096af9b05cc1058041105d5f2e15b839c994f5f2c653871519555f2e38f87171a0d28ce38b8a3291ef080c47b57c9808a4bda910d2a124425e3aa70c05b29c15f1e2a0924caf8719b431b54dd863a53726e2c31100c23712bdac6c52f795ece372976caeff0104036820b01595de60bb916f080609223c3c59d0a121d1426b9585271615c43c387892eef04dc24f572d8ca203ccb968984aecf08cc3289369253e097aabec43d083e55f41205761830e08f2b96c5090b3e37ce2ab8df323cd5c8e208840706f5597e00980e32e454d9600980eb26c94a167978e1303e23bea592d28516520f54592528587b60f846394b9d83122e72768d72d2cbd3b3600792849d933b44bb08ecd0a423b22bb0c5250a4e432a768d1011da2148c86b57338b4613fab86c5d91f8d1a1e20f95f08027004c34356e98f721ed2b47c58f2e99587e1f0974b2ef957a62c78664a06740cc458552f88360f4c22a4d79856235e2a85c4490f6954267c28ffd06223bb2828c0f105fd00860d780209f9723f4444977c9ec744f4b264f49abc20a9c15a906c925b24b47b94e399e9241441528e389d433a847b182d71f95520e3128660a8d712b42638e5ca8b703d42a94e499c923d9283bc5b30312514a828d051055241daa19c28906014fa673493e91ce9501e4039766a7d7148c2908ea8a7d3129c74546998b3e3f72343c6870d321ee4a97516d883e28f2751cfb51d463f5a8a0c0f5236944e60548168a267520ca405099a27a1e7a7dfc43d2d5d370621094ea9b5f5d7c89c94a0949b107c8d0458b8b16160cbbf4a49896a397a3ffd631030e1ffa51fd09908a928f621d8456946f0f2422c4a31add223f2516c2a71ec92836b46940f0b8d27f61ea8421230e501c47f83f92a1126fe1ea89b7a86611624d9c59f02d526668ac94a091db23b43ce498b889e524a4c2c65328d525a69c6900092b7109c8b8918692630e0c10d837c925b389c1538f86921357e46a0470da7d222c234ac64f28b51a3e2d084f488d7174c79b4469ae6612cc26484bf2185119e25284b11cc5119625e8e6e80431964220870c8037112c8a1401380261a54343846708ca11a4235868f0036008432786690ca21c9c4c584f713321c547dd8fd70a46161c7548909029a4d32010c46922d9006e00d89850ca20084338468f8d0e1a64a97446b8b42006c0098469130a19448b644698d0e1a643b48dae8037119c232801a8027119c23280131262006e00d84691b823684251892c88d3256c234846b12d21a3c334864c8d1f119c34797b292d311a423589638cd619324adc01b08ce3f444ad84a5125a3fa200dc01b08ce11947e18fb31b3a12ac0108fb69263004c233846512c61a3c4b48fb31f7212c4498973b0cc924c64b4846508ce3ecc00989630d1e3ee425a8e151f6a24c40af8f8a92d3004c4b48963094a26cca3688b10cca24c24d9c01312c61a3c4b484a7095238747ea815f1f2525a634386990ed2119c7e649638026258c233846512d23ecc2568fb892d3128c25c8fc892c71a3c009495b88ce11947e184a31fa11a3e250868f0d0e1bda491c4c12c3d236646c9396920b5d84a4e4025a83e35da009c013004a1a1c34c87691fb1009648280251262168c491402580260094496d1411b4600847ee490f8b5a19c2012c0250026243cbe28fd30cd63fa2487c0252f8a369c8b64905804a004c48297c50cc92416482895b124611944588807227a52d46bb80c90e1e542a482c025120a22c4403913d296a))))) (q (q (q (ReplayFast.packedGroup 6 0xef47a7c43d113529666f488a391465d5a3b4ca590352196c21e84210ed225dc1ea981e8ed31a2434d826d0ed216cc6f48609070223e40bf94309e3b10e444d4f17ae123aa474dd5431d35178e2f183f92d613c561a396b09d5719648ea4ea18cb227a274cc6150efe1e626f7c2331bdd3a5e0dc94109d23107cc054e51835e595a707c44704de09cc0ef91ee9c1b1964a4145b78c2a16da701c6212cad049e13782710896049a6f7c44f22ed35062f58576948b1a4434486f8865f408482e82a71ca1049e093832e947312e480c4a338c9e606a4fcc26f0032008c13981e52c9e07a24efc8fb11fe20dc432967d07f6114a4e5c6512ee92566348868904de004400c826d015e1bec4aad7871c1e3dfc1538f68929f1a44344826f04da3dcc7c382a9054e3fccbc18e26928315fc23790cc9277201c89e97ea8ee3158c2ff45e3a30e4564a9745b78cb606c4b2c436186c216dc78e84bb1e2d16de25484af1e310d867018e010946381219dc61f0ffd09d6008801f01fe25540814243887a56a2068c3411f31032e09e80cb01a2090c4e08f8113bd090e4e0826f00220064136801f04ea03fc0818653048658bc6a08f8923da28ac99794348487004400f80ff02062704137801904da57e4b0989db13520f444ea40d18196034409e83451d350346068813d0d1209bc0088271003209cc00f80ff04863e2419d844507665c0c4e54243827a004400f80ff046216dc06886910d1209c400c869b04e609b44e485e31eba24ec4a08771088a045cb818243138a0d8477c4941802209c400c801f088e072cb81894107a627123b8c9c3027a1dc249dc13d04de09cc1d89259088e270c3b8d6bf2292266a2f1c011003e03fc4e4833b0462178c21883d51389178e22291768b6f034409e834524563e2213ac26f04da3a5c74c82a51d39034609e80d1068a277a068c0d11386111406583bd04ea3c544e44275819609d4344869b0ed63aaa13ac13d0d12004434d801f01fe09d4218876b06bb0d147cc4275827a004400f80ff04621a44344869b04e60d744ef827506750d7611880d10d221a2434d8273138609d6222811681a304f4008801f01960c2c06880ff04620af41de827104e60cec4ef8d931392107421d935f10b62134748826d1eba090c2188ef906ba2712068c33b1d35032e09e826d04ea256406b80cb1e9e37bc4e18431067627244e29543087642ea065c44512b21dc413a826f04e21d14b52833702164c743ba919f01a6035c06480230d36032c06885e3127625ac2db89ae9277098c32c865b148a263451c87878f0e205631686948bc7008c34d897f142e16de11886532ad1098e807845881a3467c49d8a332b8e253a065d19f0616034406980cb01ae032413782630032008c0f781e5146627e412981b1102a3cac45086150362196c83a84630b6e4e442f149f9a33e25ac4fc89ae946726344fc8a38939749847d647718ee2256613a89c08ee30ef413a826f04e61dc47ad83b3076249fc13680c9027a004400c8959015a4c5c75089cb05ae3834a73808d1465539e38b896493971a4470f8ff7267a3fac25a89ca92b309c4139826d2a06105ca738958ae133e54aa1c2d71eb9540e6c782d71b55256606980d701922564a8189950e2e166c7eb54e781a6035c064813d04e209cc2bd814529ce105c4ac855513f2265438b858f1c3e2644274869493f30044011954292b3261c4ac843113f20f4c50b54e78462539c4c355438ca623c293fc6970d121ca27adc0d704ea100c6f7c0c91e9e37bc4e7477184ea1dc47a74a5984de09ccb8f477181925134344869b0ee21a5c1368f6f05ae25c63948ff684eb032409e868904de004400c869b04da3d6cafc8971015651343b88a5924fe035c4fc82751edd49fe4ea83d113b528b65168f7a9eb73d6c7c0c13d06893d6e09e8f8913bf09bc7ba826d1eba09bc8fd801100320a9c708927f015628ac7c882171f16170477c49719f0225c406a89df14b304f4008801904da09bcafc80af01923d6c09e8011003209b413795f9015e032415282b314b23dfa7c0c0d701a63e044c3522b84de09b4b848f749f0304f4008801904da09bcafc80af01923e047adcf5b055a3da452cca59145613c491585549f03004400c826d04de57e405782a505660b5c7bf8f8114b213c4915c10d26693d3e4e080d312dd3c5600f8019002209c4b81813d01fe09bc1368e9d1d2e3a641f280ab1bea0a9c4e0954312dd0e661a383989deb01cc03d934c9c173c547058f4f03fa3bd278ad22b1c0a07dc78a522b83e607c472a4333866648ac1975837ab722a9272ec4671cb960d624a8dc2a8231824a08581f9ad60952a76c0150016607a7d2cfaf1f4a1e347d34cd58cc253b445d4cb19a2a32c4ab78cd4b067167c9a04cb199624ad2c18c1b10c220b7ac17c12904b9096e225812704b560b62278ef124b614248b7582b8e3e532ac14c8652cb5609e2259812b04b06a41284cb1b04a2d9c4208cb119e9609668a98239bd26086a7688feb03f4d8c090825cb03b145c42a56f98c4a1984b7c88b0a91b52340a4581b8b3a19d2c0cc7850f021a72c04c611251d590e32c959ca9971084b21544fa8f26024905413185860394098944ea34f18841f0965690071d148d344558412200c22a4cb1941e3454210918707aa23e447d88ff112e) (ReplayFast.packedGroup 6 0x534c7a087c3109e3c2c0b9805b1b6628ac3eb978f012e3ab40f793911152495c0f4844722ed28ae7cd83991fe2152c712884909a23f3c3e181c0909f3e6c1cc8ff10a9638941538fe700b64c92424c3991fe23e6c2a58e25054e1f0c3588a9f028a121475647c38d6212bc2628fcf20963f9a2a5c06b02a628aa1cccf9b1aba3ab405e814f045e3fe43a683991c4a152c26195768a9701ac7cd814f00960aa436386a50dea23140e095371f9d0e666ae8ead1f36053c05e822f1ff21d3402582a90d8e1a940858db11b66016c01784c7192252e4bd388c7118a23248dc88270fba021413d8295012e0b4416a82d3068e10fc926884f0f864ed429c854b109221746e4839908a23f3c0fc81b31fce133c9be8d2a9abb042c6d895431c4a016c26381451aba5f62aa1c2a90d4a3e6c0a995431f9e01a431a8ffd064a0d0c7cd55779fce55a69499000aa8701147cd815300d654de26980aea88b3ff49e8c5631fb5376e2b18ffc9b97372c7fc43778da201a4be6882910ea0a546ed923486d7540c800944527a20ddc1b58faf0e8254ce15b8e24a31f14843a586c10972463c3f4932100763dc4a93cf0b2a074ebc800518f8e0a54cc4344721a06e3ff47d782b31ee2010c6b98ff929ce13a42778fc11fb6148480093af20160ddc1b58f0b0e8200ec16887e9231e1c82a73c7931fcd52fe037804320810dbe7f38db30f263ebc80080b51ee20aa47c2836f246f1b9ca5f8eed206e3ff47e08fe709423f3c27a92d902be21d41a291b905a217045778f0b06b248daa5fc153063a0d0aa53c1530f263ebc80080b5068a0d0c7b882d1063a50c66c68f850c1220748fe9234a8231e4c7d75409a44235e475693b7affa3c2a9d1c07300ee174a9c8c1ff03f23c2cbfe8f40a6bf003c00581e8a6631b4ca78532f8a4a1aa413c95372f114c062159526a257107c42d885d226e201c89581f5047d45969659408a0a31814bf14fff8ca65fb274bc4411d2d3e0e0c6916a88cf12cc2334eb1856e5e5a390c6a10e41248e25c89229b7b01046de4db5841a4e8a637c4ad2f412bbe3558aee97b332c45ec450b8e46142a51fc05b276d282611995aa940b3d84baa4a0188625cf24f2c2f12e7d253e211916491ab1124b5d47678d5a3ac237dc4492c511b3e284859f0ae90d4e1a98766872b28fc3304393887a31ba1c7c351038a4962191c43320a10c3621b844d0892279c4f281e38792226a011c30d1ffe0c341378f8308060064011844d089e11243d58ffd06460e4c1c783951f563cf40f1820d049219443dc4393861a10dc2018a01141e108422b8f9710ba44f4a758a0522625bec1a04323861a1124226826f1f0624dc4f38a01051e2722186c7ad1f3a0c8c19e83230f5e4014224844f07263fcc1368437080609c43678307068609b47b9826f1f0e36d40ac814f1c4e3bbc153830c8d9f09b47b9826f1f0e1a4434486cf129e0a9c1a186fb1c4e137c0a993308d9f1a5c3448727200a09bc7c38db506865f844e489c713360c341c78a0887273e741368f7304de3e1c15484370646113c22487af200a0e4c713802f26021b3c09e83412d7e0b447778085028620747ee81c10ac63f421c9c343200a09bc7c38db502a63bbc186c9c91386271c1868393084248248e346cf84da3dcc36780190046016c0179301012a486c3eb8fd1104e23543c68f431fd217b40f65301896a131c7e885631fb947ae01a91eb23ed4a3e35594a69413116442d913704c6094432c8395141145d63168676949b45d47c24141883e10f432c8a4d08ae0504abb5261889a105a915c41f2b4d27c64f88458a3df189ca5f51ed8c4e5dd2834d2270c99287621e95c893a3100c138826d0672274418380f101ea24dc348868904de279c4e48a23142e112450086f9051e1c54377906893a3113c50e857b0b4a057c8f791ed1392266c4b78a4d13a1287617b8a1d0d2e1eb4344857726b6058c6e797fe943b10dc2018153029e09c4136830723de042c0948a1d23da25ba8f7c6970d1244c439351ed8d2209bc13688ab12a9287638786970d1235dc39388f3226e47b4348826f04da532c50e89c9236a1a5490a8954a3db532cb7b89a493eb24dc4fa460d8c1a4a3a8a4c0c9236927c61ea83c913e1383e13782730f12074c1dd4937926e1da24d7c9eb135e043c4924937930e0ef41ef83d51c1e24dc4e189d320bb10ecb224e0f9c1e24de4e089c5085e24da707ce0f13a6536c4884e0fa7b2266c4e98995887a59124c8c93b10b926361f08987883e25eea06845892ef55048c049738b6628324b5c5a5260124de139826d2c8e0dea3b4c973131a1da4707905c8ed31da449b83e11e9e25aa4b9c769126e10844b9957912d525ce4b9844f04661da449b897b07c2108434b86910d12004434d8273003e26544bb95350e52114c42e913d29d6261cb6d80ff23e125de4bb89738ed224dc1f08421087625cc4ca845910ba44f4a75966f130d25ee3b4893707c226444bd898d1eb75d2cbab497b8ed2264449b83e1084209bc1398f8112f6383c224878912d60eec21e81a91eb51da63b4905d9f0225ea810c6092c693e061e48f1c9eb71964c0f47698ed226340e98f5b12d610f47c0897792ee403e1ea889a9f0309bc1f2961d080656324ccc42107aa26648c34f5b8ed252644c647698ed2453c4b547698ed2)) (q (ReplayFast.packedGroup 6 0x7a47f88f0b094213a471282b700ba1ff207fc0cd099e03fc149d3851ee103fe06680ff2ad2389207fc0ff00723ebc0f48ff10ab63e141498c908ab700e47d78f0b010207a47f891dd10461f7415980cd099e36cc8af92691e821794ba993ff115a04f4bf985630aba5e2c6f185ae81ff00e47d780cd1f3607a47f88f0b1b661b1436386c11f9e3e147fe84cf1d7a457c9349037063e3dc47a085cd1c4a466c8ee805903e205bc1c387f880733e6c0f48ff10072014636289691f9d00e60668f9b03d23fc47858db301fe3e143de8e25007200b47b880510d7e40fc75e90411d660a1c7e7807500f23ab417084b51dda3d04bed813f03e2236a01cc0cd01fe3e147cd87bd1c4a07a47f886a5056a156c75687f725763ff43ab8039099e13847e78fdb00ba18d23abc1e91fe203343de8e25098e3f6c2a094c9200100e67cd80ff1f0a03343de8e250fee4aec7fe81e91fe20ad42ad8ead25563fe438287470d4a3c2c01c8265139a5ef446391b9117e09ec3ab900106b249723fbc1e91fe20ad47858039019a01d403e8eed1f9e1f1c7ed84e1229a40023dec04509d20874814455b9f3603fc7c280cd1e1640049498e250ab621e4bfb932b1e823bb476a94dc8ab707a47f88f0b0ab6131c3fd8fdb23721fda2adc4a1096a3f3c98f92fd24d24b7c7a040ffa0021ef40258ead031e3dc40f48ff1055203fc2ad8e2500b603347858db310f25e3cbfb8fdb2fae3d0243cc1e91fe23c2c01c87d92372021413c82d125363fe23dec18f1ee207a47f882a901fe156c712805b1e1600e40668db10f7a3ab480086bb25ee133c2708fcf1fb64bb43e38a3f2f1d1ef60c78f710ab6389480081e91fe20aa47858039019a1aec24392f70a82133c7ed8fcf07321f1c776455baad2033207fc18f1ee203347cd81e91fe20a4c712804501fd0a4e25081e91fe20aa4146805b096a131c7e78fdb0f7a012c2b18ead0fee2074413855b05251fde06682791b951ef66ad8ff90f7a0b5c45b8eac8f7b07a47f882a91e1600e41468085103a209c14985630ab71594a8440ff89420874058979900e23f6c2568fce819b21e47d787f703d23fc47cd80ff1f9e21e47d789691fce03347128f0b005a36c435282b511963e1402d855b0f7a1f643eb81a92372209c110827b052a0d641c383e8919707a47f880cd1c4a0ad43528f9b01fe3f3c43c8faf12d23c2c7f381ff099200b498f807d1e82088495d8b2b1aca01647fe84cd063a3f6cbf988ca92d31b1c3608f851ffa01f495d487983d2539c7f840ff9e163f9c0668e2503d23fc4264805d01fe3ebc15b87fda4765e6a07fc1e91fe23c2c7f380cd1c4a03fc3fbcf71031f01444b440ff877a0174362848903fe13240168db10d4a0ad404b87d90fae46e48fe827b09220bac1ac85d30f7a3e141d283e6819b3f9c0f48ff11e16011476c8f710d4a40d45158fcf0d8a1e4c7d78e9310ea21e443e87f723721ff44169039019a3d04108932d07da3e141c382a92581033601c826502de019c0fa85d5263236241c380b707da0f9c054835904fa063c16880cd047203fc7565039af1a4002749c1e91fe21b140228f9b05d63d047888e9309ca054c7ed8c6f1dd940d60228f9b03d23fc425084b109863f3c7ed807102be02ba76cc1e91fe23f9ca088ec5816a40026e4d1171f0928ae9ac9000915b131c2b28fda909f12d4bda46c9909e3ab20f4cf9b03d21b248c488ad2736485246dd0351ff922b6358904a8f8f12bc9d846c983d23bb43588f0b1fce28ac7128ec5008a13ac4568fcf1ffa117c03186c91ade236ca5e815f1d5a3e1405780330172099c0368f410ba605bc3e34d6f9d8a1ac4275939494573f9c0f48f0b005a07fc5158eed0d6235bc46d84e3115a4b547568ffd1f9e12cc81c4d6f9dda02047ed97f3098a357496a8fce9abb015c04987d723fa445c81a8f8525663ff2515cf0b1fce07fc01681e91dda015c0408a2b1e8201ec03c8fcf1f0a12cc6ae97f3247d357635888db09c622b475690391ff928ae7858fe703fe00b40f48081035208840408fe706423dc43e18f8500fe0a9c36b84d116564bd42628fda8f873bb402b80810db201f497a8fcf0ba65fcc2599306864302047f38eed2a963ab409f88a900fe17fc2e986d914d24bd40b141e99e1607a4005807300d601dc03a8f411c4a3f3c7c281f1005a1f0c7b88f9b1db25a544108fe7274612cc19092192469208627386fe83d307a47b888212f563f9a410cdb303d23dc44548fcf26ee3e140288f0b1042389401681ff09663e6c76c9695253a0c8602d8db3295a024c7d7813d064240ea454c4d127092086275938483d33c2c0f48f850fcb4b747cd400584ee208441187e50fba0012427cd711ff107a67cd854b1c4a0a9c4278fcf09a215bc2b28ffd1fb607a40a78ead265e35bc7fc484f9f36152c712803910923f6c4548a2b0966213a515c2a7257122a60ff884fa3123f9a424c6d11f36152c71282a703d212bc33e47c39f36152c71282a7005e1ac4005807300ee3d047e794d323663f9a12cc1c11f9d07a67cd83991fe2152c71282a7005e016c35887c3109213442738fcf1fce534c7a0884f1e16013c0b981e90b9a4dfc91a93bf070e21f40f791ad0fbe0964bc78ead1152121cb60819e83d33e6c1cc8ff10a963894153802f109213447e784e71fce) (q (ReplayFast.packedGroup 6 0x37477681710ac63f6cbf98095022a3d0433d81bb08ea3e6c78585211ab23fe208ac0391f8203347e780991ee24a247f39001275e03fe2e08f0a81bb03347e780991ee2018c7c282ab00723f042b78ffd0d9640347cd8f412a964a247568fe70d4e17047fc8d591e15033604c8f7104da018c7c282ab00b600e47e08031114a4ee49608f4106160e1c06e887d0fbe52b40668097012a3f9c78581ef027a01340b980ff24b6559207fc0991ee2018c7c282ab00b60204bf9817109da4cc206ec0631b9102660318f850556016c01c8fc100621aac06e8d791e1603fc3ec87d7232646e48fe8d8d04f60b441ad835f022a3f6c04c8565031f445c7e74099a0021abc16880391f824c8428a91fd104e018c7c286ab04ce11746d88eed02e202647fc82d30e26158c7e786d1277248d445e830f0b66215c3ac41719f0a3ff4a8492a4822b00e47e093210a2a018c7c28f9b00b600c4910963d1d5a3fe402393052f223ff49148eec81ff018c7c2805b00723f0406e8d791e160aac1de8031010252b4ba98097012a3f9c7a081ef02e64a247e780ff1fb65fcca04801113f220bc2e68875246903fe0318f8500723f0435584ed1d8609ec1ac87012001037601c8fc101b712842548fcf0dae4cf480040cd89525e6a05bc5c11fcd020e81b8ffc80c71b648e890008073020c71280631fe200e49698f84807300e40318ff1257a3f9c0418e2509d602dc7e7828d00d21b440488f410ba63e6c2a597b11ade5424bcc821709263ebc43e838d052d018e05b8fcf0106389401c80ff094203347b880db10ee1fac7cd80dd1dda018c0c7806d041636f4460813d1d5a02e408a824f277a46b42e6838702e23e14154937e82e302dc7e786c501fe128406e8eed0106389401c818f1b7a04f42728fdb00da03347b88f9b0416230475680b929860c2c03186a5206e60140b8418f8106389407f84e5016e03747cd818f1d6e3e120c7c0b70106389407f84e91fce174c7a080db10fa20b40668f7109423f3c01c82a91e8a4dfc7d783872002085c1ba83ea82e33ff4390863481bb03347b880b71f9e020c71280ff09ca3f6c7cd86a50072013c035839902a63e140558dbd206e085c7a08ffd0e425f5206dc0831c4a03fc2728fdb09d23f9c25080b71f9e1b1401c82eb18de3d047768dbd02a63e6a066d503007102de0418a2b1c49020e0c78ff103d23dc404188a91f9d020e01c818f1fe207a47b893491f5e36cc02780cd1e8241247c282ab00b6099c95e8fe7040609b40bf8db108be12cc13c8eed2ffa004c75680b70056020c71e88f7277e1f643eb85cf0fc6209c960838b071205c49c293ab09c614547ed814501b6037421482bd080109e60f48f71031e3fc46d98039009e03347a090491f0a1b4495e8fe709664d247d782ab11de3ff43698f9b2a964bd47568fdb00561f1a066c039031e3fc495e8fe703d23dc49a48faf040602046d981a9044e03347e788e91f0a3afc03a83211f35033601c818f1fe2134406641e98072063c7f886b1009e07a49b78fce83d300bc01c818f1fe24af47f38081096607a415382b11f363e147d792dd0db24afc77692f51e825fcc0fc87c31ab907a601c818f1fe24af47f384b300ba122401781e91e82174c0fc930283d307a47c28039031e3fc495e8fe7096600bc04092bf00f23ebc101900126e2138c3f28eed2fe635747cd41e98072063c7f886b1009e07a47ed84e325ed07a60178039031e3fc495e8fe729a61b447a087c71dda01cc424418f80721a840c78f8503d23f3c07f84a1010200e423b82791fb60de47b88293268a01d403c8faf1dda5fcc7a08c6f243253921bcc18f1f0a07a47e786c5056a00bc3e38eed00ea0a4a13cc0ff094200e427085410a7e3f9c7568ff904f23dc415a94a903de07e43648f4084f314f42a080ff09c211dc0c78f85010200e40278293268a005c03c822711e2067a0c7c0ff094200e436382af06f2063c3ec87d7237247f435f875709c213342a0853f1fce3f3c7568ff905d609e47a08db51ee11d5e07f86bf08ee0de401c8757268a3dc23abcfdb0d7e063c3eb88270f7e0c2c3ee88c90fb246e415786c701fe1284040802f010a5ef41cc8f9b05a21d347fc854d02c60d0235fc6a10071063e02d82af01fe12840408039031e3dc401794e1012e07bc35f84e11fce07e47a086a10d9305cc02785410a7a23c48ec46bf9fb60e64bf9418f831e0de615780ff094200e47d78c911f363dc41bc86bf1d5a0a2e177828b20010de601c87d7104e3d147a0900102e6506c145913106f11afe015805b09425e3ca5686be83d301f40f446bf9fb613847f342939f3600e40278db305260adc15a8faf20823dc2149c29325763ff2149c1e91f9e1b1404080ff09421b9c01c804f1b660a4c7f384fd0f263ebc8208f710d7e3ab43648f4103f20bac90c97ce8d9309bc01c804f02e64f341d2829b061604cc9788eec8d7f00e42a086a1a83640022add2d91dd90a4e02e80ff09c23f6c31a92ed0d421b220f4c0ff094236cc2668fdb03d23ff4360874b1f363af47b882b5005e5ef446487dd2f7e3bb418e8d6483d34aec7cd40ff807203369b89000807307a47f880391f5e156c06682b305250336800855b01fe3f3c01c8faf019a07a47f88f0b252638949c284b52f36207c7b8455b81fe3f3c01c8faf019a) (ReplayFast.packedGroup 6 0x389401880cd232635b428a86a30d8a3e6c07f8f85055e0e747f381bb2712080c0de8fda840700c49d941bda00a19b433e85ae83771b1402e88c5119247f43ee84912752173498540ff80c63fc401c8fc10086389401880cd232635b428a81bb1f5e5f2c7f39001200a37347fc97951fb619b435380ff0b5d06ee0dd8ffd00c63fc401c8fc10086389401880cd232635b428a91b9037a07a639681bf80c63fc401c8fc105a20bc47b882b51b1906f60318ff100723f0406691931ff21d1c3538ead00c63fc40218e25192a0ad47b892fb200106ee0218e2500ba018c7f880391f8200c406691931ada14546d986df065a4aec18f829d1dda0054005839f07424c9c43e87df03763f6c0de8ff90d4e3ab40ae82f3020506f63838901200106ee01c8fc10062018c7f885230fd25efc7568ff9056a151c7b840ff82ba3ab2066c0431c4a018c7f880391f8221d44688f9b019a0adc15782b50dde1bac7d78f851ee203fc6d98d6524ee0c2c18f82ed06da3ff440c87370e0a3fe2066cf9b10521f640218e2500723f040318ff1019a3f9c1ce87931f9e40047d7896900b24ea42e081ef03f23c2c7a08375263e0fa47c283870529016602d80591f0a4c7c7a040cd8fb200e47e080431c4a00c480280cd03de025c02d805900ba3e147a097b31f9d03fe2478fce81bb018c7f8830b063e1efc7c2405180c601447f840cd918e1f6401c8fc100c63fc435180cd0dea1b143608fcf01fe3ff2066c7d900c63fc437480dd1f9e03fc7fe874b019903fe01c8fc10086389401880631fe215bc77697bf27a1037643a80391f82010c2478e248087010c7cd40cdaf863f6a030d19323724c846c6851505a21cba021c0631fe201847c2903700863f9c3c98faf0f6e135c1d09528808700e47e080631fe201847c290371ffa03749c18ead006e45147fc80ff1f9e010c7b8806f261e3c2c80081bb019a3eba0ddc0611f0a40dc07f821d26aa5e642bb40dd81fe3f3c0308f8500c63fc401c8fc1037a3dc41598f9b1f5e40dc9c18ffd1d5a03747f3821d26aa5e640dd40dd80c23e140318ff1037a3dc41598faf2f8203720dec0ff1f9e01847c28f9b00873a3c02180631fe200e47e090372706230c0af8ffd1d5a06ee7768fdb0e965e8a07fcf9b00c23e14934806f04de00e47e093831aca59940348fe7012203fa0c7c35128c102460208091004e05dc2fe4069a7063594b32831b06164bf41c386e506123bb493485cd00de09bc0318ff12fa617b47858f4102de017c0348faf294607cc1a881bf004e1fec02191b923ba3dc2034d3831d5a02e401c8fc1006e11746d994bf25623dc409e8265001101860318ff100c23dc403482ad02e33b147d7406980c23dc403480b79ff202666b98f9a80d301847b880631fe21b1c01c8fc10d4601a437a88c723261a9c75680991f9e3b940ac8f9a813300e47e080631fe21b1c351859900d301847b8804300c63fc401c8fc10e9a3e6c7ed97a502be5e647e780af00d2464c3538ead05de59e440889a9050501a60348875264d01860318ff10d8e00e47e082a901323f3c05b88c7271201847fc874d0e8e5112030c0631fe20aa438780611fce1e4c64284590842456a030c0631fe20aa47cd80991f9e01c405b900110520a349878f0b019a3ebc10e93552f323bb403081710a764012066c0631fe200e47e091dd104621bc6dd40b780723f0401e80631fe20aa48c991b91ada021428a82d1016e1cb47fc40b780c63fc415480391f821a8c01e91b904f602148c98d6d1f361b1c133808108ba1fa438e85270e323f6c2da83490eb2057c3f9814b15d102660348f9b00723f040318ff101323f6c0af9327007a0aa443a887d237220b404293b905a23c3a04ccf9b00723f0401e80631fe20aa43519253153e05640a98ead1dda026c9548c6e80c700e47e080631f0a026471292a7019a3dc47cd80b71e16063c10b81bb261a02ccbcc807102b23f6c7e78ead222e4aa495041bb80c63e140668f711f36026471280b71e16063c10b92a700723f0427884df1fb63f3c88b887510d6464c7fc93212542145475681592085063e05b8f0b019a3dc495380991c4a018c7c280391f823ebc15281bb1fce063c26f8fcf1bb20ddc7a0418f819a3dc40318f851f5e0a9405b8f0b254e02647128091031d06ee0668f7100c63e147d782a50132389405b8f0b00824a9c279928d031f31ec7a040b780723f0405b809901b6389208ac1bd1ff9033604c8e25019a3f9c06dc4f30dfd0336a9380390b823f0204cc0391f82036c08a900101323ebc066967525a1033606680dd807203fc7e040cd80c63e1402d80391f8200c47f380cd1ee20a9c7cd91891fb6488475680dd1ffa48a4776814f022a412c7e78d8110d60c2c7fc82f7067d0456357900081bb3f9c0318f85019a3dc48c48fdb00723f040868ff90dfe58f426d825910d103367f386b320963f3c7cd86b300c63e1402d80391f82552c8c48ead1fb605149088ffd0b2a1d2437c8ff90d1a4794800409980c63e1402d80391f8200c41558099019a20ac3ee887b295a025c7f381f71e824a240c7409981323dc401c8fc1094212a47e786d729e103360318f850556016c01c8fc10062033443488710fbe52b404b8fe703ee3d049448258819b03347e780991ee2018c7c282ab00b600e47e080310102)))) (q (q (ReplayFast.packedGroup 6 0x45da042d52d142d007e0428341012e026400882710032007c226970313aa0f544ad83f9087210f4b5889d9133a453c4a1409b87aa108485d91f307f2460a04cc689010a1a6c138801f0682113400c80112e061dac38b869712e1025e04283410d121a5c39489db0e2e1a24008827100321a6c00f844d2e061dac7fb408580b624dc4ed94db12fd020e316977480b7247402d83bd010610e421d843d1236245c4858ef1255e0c941d484d6810724cc210845310ba44f449b842129d62494898891300d31c5c8ff40638f723fea02dc911123a0d1402d8433085e1da448c83d1130d016e1a1805b00c31a44344869b04e6113408b405b84de09b46c78d91054a366202cc431033209d4a26405784e209b4219830680a30d1c904404388421894937403da82a519c3d8403b8c4e19c201cc16f00be1eea004c05f0172002200ac0391f82018c7f880150942129c25c84c1097a3f3c7ed8e251fce00ec7cd80692f4a293201dc0631fe200e47e080150982389425c8fdb094e3f3c01d8f712f4a3e6a01dc03b1f5e005425080391f82018c7f884b91fb6129c7e781e9097a3f9c2608e25007a084c10c8f411e16477440e8827201a3e140348f9a807b00ec7d78015094200e47e080631fe212e47ed84a71f9e07a42608e2500e212f47f38f9b00d2057c7c292ff015a3c2c00791dd103a209c8068f410bda159494b403b80c63fc401c8fc1002a130471284b91fb612f47f384a1043a5e647cd401580723f040318ff1007638940188f9b007a3f6c00a87d9232635b4bca809b0a2a3fe475682f70e5900560288faf00c600e401d8043007a13e47ed8f9b1f82389401880151fe25efc7588eed1e82015c02d8f850dca0c74ac5405780c6010c01c803b007a13e427f8e2500a23ebc7e08ff11d623d042f68031002a3f6cbdf8eed012e5e3c0f781fd1d5a27e49db405180c6010c01c803b007a13e47ed8f9b1f82389401880151fe2014402c8057118e23248c987dd1ada5e5404d80950a2a3fe47568587019a5fca02bc03b1c4a018c0218039007a13e47cd805900a23f6c7e080151fe24e243a5874d1ffa3fe402b87d90fae46e441381bf01ba0cf202bc063008600e401d803d09f23f047128031002a02542b797f2807b00ec7128015008600e47e080631fe2168401e87d723fa5e747e784d5092a3f9c30c8609193500f601d8e25002a010c0318ff100723f0401e84d50aca125424c8fe71dda015c2e093a91e1607bc0fc92831e8100f602185a31f3600e47e0803b1c4a00c400a80631fe23f3c02e86c5264e21d443e887b232646e441688c91ada4e2401e8eed26563ab403080dd01061c640428f7105de0cfa041c0430b363e6c01d81bb1c4901860318ff11f9e1b1400a80391f8200ec712805d264e21ec464938910ea46e4021859b037900f601d8e250086166c8dc801500c63fc401c8fc127123e6c2b38ffd0e8e06ea01dcf9b002a00e47e080631fe21a8c0308ff901323f6c3a68521010628e4366803b007a3ab4785828b1ee1020e0318ff10d8e1b040418f848133005402180631fe200e47e084ef02be13647f38fcf0f263ebc80080b5068a3dc41689237286101866b98f7100c23ff4800870700723f0400a86b5230a1c9c16885151b05018601c8fc11ae63dc401e80150086018c7f886a30d82018480c86f50a2a231c46291b923fa233c6c682d101323f6c3668ead007e0564445967902063bb400f92d91b8a3f3c7c284dd0dca57b45728fe7053e11142e0830b20023c2c39b86b5042e5f34381869d0ebe0ed204cc0150086018c7f880391f8213bc26c8fe71f9e529c2ad406180c63fc401c8fc11ae63dc400a80430e963f6c27784d91fce3f3ca5390011dda4b640308874802b010c0318ff1007200547fc81151ffa026471280b70e963e6c7ed84ef06dd026604c8f8500c63fc46d982b7056a3e6c7d780ff1ee102de00a8ff901323e1402180631fe200e47e0806f016e3dc41598f9b1f5e0dbc26e84ef043a3f3c7ed88c11d5a4a84bd188691dda47f418e9327300a019c7a040b7802a02da04cc0631fe20abc1548e2501323dc208ac0631fe23e6c08a8f85055e0aa47128d731ee104567cd80631fe236cc08a80ff206e3dc415a8e24802b3e6c0318ff1002a3e1415782a9055a38940b88f70802b010c01c8fc100c63fc400a8f71056a38941b7903709de3ff48c78fda802b010c08a80391f82018c7f886a31b66005495d8ffd0e8e41040248ead0d4e149c43688cd25c60b441b5411580c63fc47d787212a6500560318ff100723f046d98015001601d4037807d1dda38947e782b71f5e40fc10182ef05c23ab4bed81150d4d080e81f8283050e0d9c3408683062e0a74167934281ff1ae41788dc7050a0034005836d06ce0a8418b868b059e4d0c14d40cd80723f040318ff10d460164bc9979127523dc40238aa31e15010e01c8fc101fe010c7129001019a464c1018ff90d4e3ab464a80631fe20adc15a8faf25f63dc2101d00100c63fc401c8fc10086389401880cd232635b428a8dcc83d3018c7f886c11bb503fe0318ff100723f040218e25006203348c980ff1fb61d2c3f48ffd1ff2401429d900081ff018c7f880ff1f9e00e47e080431c4a00c406691931ada14548dc8563037b3ff43a38f9b037707a47fc40ff80c63fc401c8fc10086) (ReplayFast.packedGroup 6 0x14ba31fc63f08ba118c48f85ad0d8e26049b4940b0c06277421592170f451b1e31f891f0b32269c22e84632be6254431680a926ce23e444b85c902fe170c11086090d8d18fe31f86e913021a7450c86cb144918fe374898108ba118c301862d0c7e2542374c5990b42269c32893690076180c3168ef1255e286c4a8907713ee10c4a628389278118fe31f93a48d97117423085870c691b2632886748d8f073450d46c1928e458c4a6455b8cb608b423184610c1621442ad46bfab961ac427e46a387c25c9a34bc5a70ca200ea2adc89f0ab5166634b85990d2a1a8a355c60912b91a8e35585ad0d7e166411686710ca21a8c21689808d7f16642d686770cb619c432086430d7d1aae2cc85a12eea19dc32086430ca21aac32d86bf8b421a4450d46ab845a1174231846110aa201444188f30d561afc48389970b0e507235fc42d1bda53ac49a46ab93121a9e21686a28d2f166434b98108d47118c23086a190aa594a34ec64f23551a5e34b85992eea190c32086950b4210f43488a3b14961a6e38a94ca8d2f08b423184610cb621544798de88d23581c3d4927c8d1716e41b546898f1217fa341c0a902c519f624a898e8cf71c546bb463fa7ba202231ac7150049186e22e84630bc7485c6f445958cb616522e7c745271516d622e84630b851666313860308ba118c2cc865b0b86225c47c8de9143516663018595845a1174231846127ba18fa2adc46308be06c42ee42e785ce4022155d0b71d160aac836454b8a96438425490fa8a97130425a90c88a7f49d4592453d87aa178a29dd1871715149e8c891c489c71184231885089ab186c8c3945311fa18e44449482899b0f241e783c316a9124e7cf8fa7094e3e8208ac07724c5025e08a8096892306441914475808a13ac9cc440983b6097a200c3590eda3eb21fcc5090ca60a0c1f5c2312ef219321dac59d0ee50e7e16480c6873b10cc1254399881645ea1c6c59d26690e2e1c58189031a2c121c5cbc7030e2d5a048c14d2c250046008809087130044bfe4379802253b21bbc01130010dbe00897de86db0044bfa436b8022601a1afc01130310d6e008982c86930044c13433f8022604a191c01126c90c86008965e863f0044bd640138022004a18dc01114010c5e0088e3a861f0044822430d8022561a184c0110f81076e00881da85db004480342eb80224d8a169c01111a90a8600895a2853b004439e42978022290a14ac0112ba90a4e0088a088517004437d428780224c8a141c01124b504ce008813284f30044a8642758022526a139c011284d09c6008942c84df004496d426d80221c2212cc011114d080e008869c804f004401341fdb0060a1a032c065258901663a4874d21390046522801100b209bc13691fa83d309140dfc40304bd049e71883ec819719449fb4061883e183cb734059939224dc4e481271222016421b843900c207a202cc9c900b206fc4e040599392108422b885b002209b47ae8d9305a2016442682d324fe3e5202cc1271222032c4e3801104de3dd41a38389138a3e2402c83ec824f27240fe801104e209b40938203138610ec12c896f06462704b2d885d227a472c4e780f31d361e8212cc9c903fa004409389c308762724008826d037e2704b2d8f5d2996217416b940684070044138826d083a107c4e0832312dd07f64cd8243139107a606589c6837f1084008826d2996115c387885d2e6e5924219896e837b10f40ddc3e1113505c631290a0822f10c4b7d4103881e1ed204bd3eb1d3d0066a4091332216130473f4011812e006400889c881ff04a4bfd401193a6004434b86892ade270c19c89c10e525342066c59f01e6579204bc011019a025c4e88060812f004404b833c819b006406640978256025a066c93713910066008810302b2006408b817080330334081801901fd045675193eb145103fe008815301fe04520b8c0110206054c08ac097067903fe00889d104e6054c34886890d360454a9a89f5126e1be43b593ef14450066008810302b2054c06686910d121a6c139809701fe0cf408b95350022054c04b80ff02be1a4400c87b907de0f9c054821d1c1e127c8bc411784e209b4204872a822b025c07f8061067903fe07f8010820709bc1368a4512a903fe4e8833c81bb38d48329031054e396a066c26f04da29147b980b79fe60aa47c340b587b249b204ccf492bc24054157904e812f09bc138844d2c41021622c9159129d0186118843322ed016e32c95be80af4fb48c3405187be226a011c6052141007e2178e308023004400f84211445007e008805b003e294451189370ca2008c124817f13fa27fc420982312c9008e49b86970d121a6c1368431086627fc3b587290196278c6d68f6f1fee283c16989f10872014200fc01114460044ab6865d087610f44f792a31375004600f808500b61a44344826f00220064136802312fe2724b448959142e1ee437c859d0c9e2554338862d0155008e49b801f803e016c34b86910d121a6c118843322621c9c0118a170e2a45dc6f7844d134a362c4f3810f1dd5008e00f86890d2e44c43938057019210cc118805b00c210846f79177086e008c22b885d10c244f43f894eb13d626bcae996a280c3007c219823100c1021602d80852b7224dc4bf96891466285a042c01f0d2e1a24118843322621c9c042956f061a)) (q (ReplayFast.packedGroup 6 0xcae8a78f8115a504e619196d6804b009430c80250272195c30d8a1b06561a9a09cc139004a08ac3d04705aa2215bc12e46a7804a186409c86a7134e1c4c38289b48e5f11243c4845c8e2704e4012822b0f4d1a9e0128659027208ac35346c78d620daa33ec6bb08fd19e638798328a57107c0dc865b303d118e21e907088bf16e44314025804a117cadc892e88c310ecae4445fadb6009450f89b9087a118432d8a4708be226a230c13908c2118c115885511e600946f48a1e827300942958a1f0a56009409c8609148e18844b0898b1372117c7a745dd892a14242cd85708bb71bbca0145a98ca616a41188509306a3ffc326811f024a16ec01340e781ce03e401345b5893a17ea2cac717260114ae30c8138877f484c2e44391877e3c720f4c43327f904e609c81e907210ff63c483fd2bb1117e01283bd07920f541f08a0b13f63b7c4b043fd8ad218021c8c3910c36286a1c8c3fd07220cac4de85b5112e23e4bdd879f133e1c5489889b08657117c295832b255d14ae01287b889c7113c3c495ea88bb1ee43d943fd804a294c01285b5112e23e4b26879f13c21c548988a4087ef16ec0eb819526e904e60128993027225b41c8c6590ead04e60f48025132604e42bd89970b1e160c2c489071312260c094867d0ee504e64c081e9131e00944c98665115e22ec41d88651de2042c09c897508b25a0c39995d9079225f2195cf4b0bde17dc87b41e983d226040f480251326195c1c8872f12fa112421e846308be0b7c33083f7035222bc1de889d0bb61dd4195439183d225b40f480251326113c32b846308be0fdc33083bd115e22742ed85dd0eea06a41c8897d06574ab41ea897883d3138c1fe81e906561d0c32b8679124e165422e84610cbe51cc458852b122919e632b845d08c219e450c85850cbe51cc45889dd0a57221421994650a5519e632b86612a3622c22cac58312690cae0cc80250ed2065c22e846308be118432b86791b4a366c1958d9e8a5f07140e7832283d3138c1fe859503d205fc22e84630b8a224c44e8199004a1da40cc8191032e05fc22f905103521dac12dc12104b907a601281e9148226e4297825b143d14be012845d08c6091421989e10997170c90991ca84b7009422e8461019203ac06f80f105d6278412d871f13da14bc41c947683d3195c231845f0d8e5134265889f0bba06a40f4871313411b1e06480eb01be03c436382eb305d1b1e22e84610d8e267a3ded7fb0243048408d80268ed7118ca2989a087fb138c3b58657226226a41fe871313ed0ff623184610cc21c4c33c88bb13ae0ff4c14472f88c6117c39747a78cae1e8623084630cf11dae01289a90ed31c4c4fd455b85d64aba271c55b004a258432b84e30d561d5c49e44e3804a258432b846308be177427188a1045a22cc49e865f2db6240c2c789668ebf0484a48475788c61184116867887ef118c23086610eae22bc1fb88548eb3228c8c3475788c611841ca83fd0cf11cf603893868ab7156c01287570e7a26e23abc5cd004a118c23086310eae369432b86788eaf0094adc96db125d1cf632b873d0cc11d0e012861b143d1cf626588b08d5706a4957439b851e0e6a2ccc1890b95132e44a85b4804b1aac301802508ba118c26585c3112e23e451280250b32284c2bf858d1432247c9b387a313021064b7d44cb8d56180c012859914261174231845f0b86226443f84cb14491aae0128a25004a166450986ed0c3a117422f86aa89c7118c22f84e2804b009430e861a8e6f582437b46e99de215bcb8c40258b32009451386e90d291cbe0dc94f7034e1772395c04b25211ca613a825c8e434a7c34a45f38a12193c119933902724e2c1da87430be65d6238ed38b270e0ed2384d6c9089e0a52012c0250b321c2430d4349886644bc072824901ee0d22389c45d08c6485c8c347098c3a28d2360c48108fe002cba846ab9f6e3f7c96a8fc6815b011403880ac804b0094294c43d0d350cfe328843301ff44bc072824901ee113c19f40258d5600942cc845d08c21c5421094eb0d8223ec44385290a5e15fc06489831242194407f46ab8b32117423089ab0afe1aaa31ac85911b9132e37684ca804b1c1c3848449047214542cc87150c6a1b04012918b12411c262cc8a030e2a0092383c4390d3518d62cc82430c691a5e21e94ca804b1174230857f004918d622e8461135626c44b6857f0c6918fe89e8dc08b331a5c2d6863f0b321c1c30d86090c4226d438287088e0f5b6c34bc5a10d2d1aae21086aa8df745f41ea95408dd71944219912f07120922360c4210d811a5e37586968d83117423085870d571c54a0f94ea8d2f18fc35586c10d2e4da422794931272188430d46978c7e10842cc870907c226f422c885d227a53ac34b46c18c7e1bec35585990e0a08cc22794931bd25aa4af988ff290e252c4a28865238e1a1c36047059bd25aa4af988ff134224f4432868713461c0e1a583e528a11aae31f85990e0e1c1431f87031bd2186caf988ff0d5621948a78687140d1c0e381863e8e1325b4065893c8e0b18fc9b487048e0f1c0c4da4705931e1c0e304861a8e0319042fd46978b3225b434b89b08df7166448686eb0c7e186c3108609120624ac33881cd0deb1904b1546eb8c7e1ba6301861a89c7138c44f85dc8d97485c3d346c79362472c38f88fb110e) (q (ReplayFast.packedGroup 6 0x231446583cf16d623245b848cb9a2a343c464c7150ea12316898844f1186199445987cd0cba11743ba87989187163c2c28d3491830f3c63c439195120e4454348bfa30e2b023fbc43303323ca43fb48bd86960eea45bc7250e46080a452c8a5004d0ade15b82aa915b523433248a9a90a248c52490be914f4d742fd44d5831213522a5c54b27d1229692093929143190c0634893a6ba1802445c8ff10ca5fc2442c41b2d6d197e0e8865e8fef0934072c0e50fed220e2069619248121fe31585ae90f72a3c54a852d8c3214b232fc1c7004d14b62c187150f3e23e447d88fd112e221c444865f0c7618e42969441287121c617f83030d5a4f1a3f9c3c11e290a861fb961705420a0c0ee827524821fca435c0170016068a42cc6190c422dfa417c3e107aa2d6a415c017093d1f163e2882a90330d4417947f781ee009a3e1c6210f8508160c482048ec31d840bd85be8f0f54ecb3483088ec70d1c1e1968a88970eb43b196668267112c43781328ecb0114114471da78a5a1222dc64d0eca16fa01cc7dd0072116c042919f0e3a1fdc3c3893b10ba3efc22c83df180d1fde3c3824310311e1e21087f70f0e21ac5ca47f78fee2fd45ca852917d91fde42087f718c2266468447f788421fdc21e8c5929e61bbc60347f78d3621c238ecd390e3a2f7ca6d9689196e34c4327844d0e8a4c742ce838d271601dc370849f26ce5aa447e8cfb0fa24584a5a828710b2032423c91e08e3b34e438e87871a611c764208cfb084e194443f445b8072116c3fb882e88b721ec5ef80851a725a2469887dd0072336c4418c4b021e1a543168d2b0e3a163441180c908b5220e43d8bdf010a34e4b448d310072453c68888830c064d9c47c87cd287a3222441c6950fb922062ce876d212121fea7986ed010634aa43dc7dd0072210443cc76d06863e62438d00f1a051fde8a795a908761fda14ac44f052a21be21996d890db1bbca0048598a124c74a23864c8cff1f1433f43d98dde0f643ce4757885a1d5a15bc2b71c8103e638a8717198500e642c87dd01f20214210803910da21ac58f486d90da59bc5bc4039810a21b45bc8b4d0876471c42e893b161200e459f9645170121b64378b1f087a21b2437d4fd167e21bc5a6834916125a245c0486f887621b6a658715170121ae21e956c90b3608c07c4857ac922172424c17d004d1e9e21e87a6869319441a44039a38e217489e859d2bce1c3c8ff4025804a00e2004c02500111eee01287ba90730094440467f804a19fa3e2c0250f8920bead4882d887a10ec6134829886604b2413c4210e2a4fc4a658733086e1ed207cc0f916d9208e8f8942323691c76005971b0e39207e38a961a812f025c751481998c25a2462c480b830e4b2207cc0f92be62f7a22dc45b2969171e28487331bc903e63ee80f90b8e206440547378d5a1cda40ccd390b3a207c40c862111f21f3498e87750f320f8c644481f8e1e1c5caf38cb6903316748c387a519f610aca458cb701fa555caf38131236a0c34a11813709320ed2405cd391a621c5404285870fba202c408cfd71b9a3f62405c5a11a5634c430f846f0ff61ff69d68f7926c11fee7e187ef8cda3eda2e3cd390fde34c466d86510462142432685b10b3a18842e38cb7057a593493388f90192225c8da846d0b85171eaab95e702fe1c3cb0885c68fdf312c0428cdb0b0e1c543fd47ed821e051c3f687ef226e22149ef959c8ff7110c08786210f3e23cc47c88fb226e225c3f8959d04a2052431c81f10b8d03e68cf80f88ff310c409640f98fba336c0428651067e32dca318d310a125fbc227829301f2522c9b091c523691fde21c8cd28fe71444b1347eb8876596a3f4c76d1fc91e2ea9f878a8fcb10ac30d47e3884e22e23eed5b901091e9e21c8c408ed310843abc6590c35016e210805a82830504abe470d8c3218c47c846eb8c4a5dea204c4dd0aed0cae3868e0c8267006c12f81c3026504b632893c10492011c2238409017a450a089d617289a02f4175408595ba02143b48a7a810b044c5488add0eae0cac534844f0ca21e9c9578ef12c3204b43758af30636021455747c7a2e61c6406c949d07f6202cb3e47578eae29ec56e811315221f1c5758905155e556c55e8af30fb310ec34d47c78eae29ec0898a9115ba59bcb1f8abc8f8706242e3475795ba2bcc95a8abd08765914a658aaf0e2a1d5a3e0c85d0d0d1efeac994cf06f61c9490743d3a9d6160c5184085958e0f4c04247a782262a4456e92af1de21bac557844f15e61c5cb0c8abd0682471c7ca885d0e5a44f414b894f158d1da60898a9106561da23b5c3e10b291a9e84c88b08c371a9c3d1411382261964578876b0c3629ea3b5c1130cb22bc456e8af30ed61e8642e97f08ed710b43b5411382262bc43d0861b8c362b723d0ca7b15e62b7421e87a1157a1e9c12b810b0e8a4e2ca65871515d51e9e216957a8f4310f48e394cb10ba1c5449d8aea8ed7201c89e94eb2fd62baa3b4d5f314d11d5e8988aea8227044c55e87138cba4ad2089c11314f61c4c579913113d22bac458871521311d0e02f81110065044e221871305a224a457995fb226e095c12a8113022200cc45889e88067201c89e80328e272abc56e843d2c8a2bca353c8fd111227a2019c025085a4e5c12094eb02de00cc813461b93322b1c42081bd14d1) (ReplayFast.packedGroup 6 0x1c120ecc4952699063e0ec818e8e771a4c6bf47058f5218022d7d01b20ae0aa484a459bad320c122a1d29920e50d5e20b854306ae17f2156d62f054b0a9415695ee854b3da41528f7e856f011492142ab85560adc72d82af20c907ae0f58dff1c26080470d41ab8d0206aa0bac23502e9165e9e483028b17466ca2b94150536519c99d454fa846479a2a2c3050d720bfa2a1d6b9082d039601380e5018d138e26484bd1cbd11f6b9d866084ef1c147f942258e26165ca80412f97c64e945b840b789ea011427e405b891a0a1a015c65d0b2e016c46286030056475c0978317016e042cb7881e3151102de02d85090b2e36dc46288db085e02dc2f385eb0f021e1432687732c1a0dac45b85450502533205bc5971dde2314015805b0cba36dc8eb88db025e09dc31585090a2a10bc168845d0f62102c206873f044a3dcc498847d267a22dc7f991df0d4a150c2a7934d1d5e466c05c80b723d50896794828104fe0dac11285b9093a0744300447d868644d213bc6030cba18dc467983502165bc202dc8c50c06016c01588db0cba09dc31585af0b1607043328fb50e0622ec18b88652d5e29e42378a7684ef00ac2cb91d704ed0c5e21c843b156909de1f68fb12dda5b920e0c47f0d7628120a0c7a90e7500ae389802a826b18e44f4402b8056050409a841f11b6547451e84570872263460f8703162504d68cf81350cba04be778812f038203ec13a92ae83833bc4957812f04ea113c3dc845d02121e143c0836b0ace22dc23e41358056107ca4c8135116222ec40388652b7a57c451e8cd0826b5264015841f026a186433295e90b0a57c469041358056262c42e88072b7a24fc2c7898d16f900ae02d81c100561f4c45d886511b6197422c83bd1de2113c30c812f026a4abc13a80fb04ee11e42ee859b0e7e155445b878108b909de31b88c2826b04bc09a842f1e520c5c013827f01f61efa015c05b005607063e988bb10ca22bc89b88db0cba4ad422c83e1079207043818afd2c862bda0e0cb8d2c862eda015c7d31176219402d919f08b20ef43e487f7092a128446d8ef10c32138c085812f11be523c456808100564abc13a827f121207041e48bb68383042c45d8865115e20ec21d845707ea0c4c18a951306b20b4495785ef04ea3f1c13f81c11ece207413b47f780b61864ba2865d0fa622ec43288db0b5e1fdc7948ef102160c5c141827f08b2523c45683bd01920204b9780528fef18dc7e947d380b61f4c49f858f1d422e623e9c05b127e163caad956f17811f262c7858517e11cee285835e8e0b129c7e846c7884e2f12266d38506050fa6a4c83e9099a3ec235fc04526e51a2621d969e89db15a49be44e18bd61c12246c2352cb90e76022804f044109f6284857125e60daa126c1d30d11089645280e9004d016e02d84490f12197422e420389fa13dc358848680cf0b0c930405b80ce262c02d839d0c561254101819904fa58ac32086470b721fdc0508225049a15ec1de865d0f724ad4a3e807f0216159c3da84370fa6226c545424d892a581cae586c709f9080e02d839d046210cc033898b0c5609f4b1585bb092a17fc1ab848d0b3615ec32386410cba4ad410186590cc622c489e88bf2dea042cb3f87af082e0b141bb824d28ce01fa126c43301ca49040cb824c891b58ac2dc84950bfe578caa987af06d6105c91186be84fb186413e439d8cba019c898858b0c321ee443f4391904e555a13ec0671316016c32e81a9256a09f45458f81151109f616f843d08862ada101c3911515019e464865d11d2231431b84a1252a0e7402d8619226210cc2e687b910f63d0c2708fd100ce123443a91b904061e0413e835f06d6143c89387b50af215ec21b810b0fa509f61ac82d10d3e0a047b9827d15de00bc7e184e91c4d080e1ac865d0f7208c4168845d0f62180421b873b0e7e190432385b9294a080c085828128f63dcc4238aef1f850e7602d88c90cba23a430c9131086617341ce87b910f6190432191d71e863fa42708eaf0c6e4a5425086011fa21e04033848d10ea46e4276810b2de25222276c35905a215e42b9836b09da0a047f987c91ee523a646492ae91bb5b9453148d587c25b8a467ca572fca2a22464c8c50bde016c30c81a90866233c898865d11921172467c8c50bde1974ab048c9886e0b7c43d48c58cba1864461c7b91fd121f62198248904f194c07e85091be513be7bc93ad048913868eb88dd099b1334464405b8c32016a245d187185d016e24588c50cba1ee42709131256a21fc2c7858500b5138632e848b0f7244c4461865d10fd122e46791310915133626688d483c307840ec8026891719743dc91d71fd2122c41388c2891718dc25087b90b9a3f7494a84ed09c213bc7e88ff31f86389c362848b10fa1f7c3c78eb1002a17bc7a148dda3ae5b5246dc76d0cba23463dc9002919f231489888cf2d1e197495a805b0b0a5d3202dcceb00b63172467c8cf226219743dc88c310ff3fa443f8fdc919f19743dc91d707da3ec2462c65d089e262c46288d1119e133422e878911ab0f841ea8b5291a323144c5865d119a233c3dc9131104f0f841e48b67104e2d8a467c44f0cba117446287752c69233622795d90f1248bc0ef88cb865a22f2464c4cd16c20f6c67848c59316113c32e913108ba1e243dc81090e66230c33288b50f9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x459a4a2c945226e22bcc044947922a34c24a2d75f2abe482a48ed7492cf2079248cc18703122f220f9cd3103e631623a9c02100562464c0488af116222ec89b913d10ca24745ee975f172608cc3a98bf12f76471c5d89163177924760158021231a2466af98bec922b189466a48cb82fe45aa429c4410efe3e323a9c75917911716023976a804300842e2802b2db6161401c45c580421614010802b0cba17143dc919d2c3e160c663891319d9171601c83e1285220b444d426d886603c4136458587c23d6a28bd4291501081621089448043008409e82050b0a146a102c02b007104be28b8852804300840158205004200ac09786110cae1984458913d239630442e283f13061171645c8cba86570ca41954205840a195c3088661116244f4b6d975a840b5b6c042412f989632dc32c96f8804300ac09782050042171401c8acd0d4f195c3088661115e22740d9877f22cd1716217802b01e21714136d2af1de24d7c13682448b8b24642c186a6804304bc0158021007229d432b8611301222bc4588807112a1712331c2e12e450086010844f005618943a986570cc222cc46587cd0cc51d4e69c8c890b061d4cbbe48cb9a2a259463c4021805650a44b080210b0634e2245c3ed1e5d0caeb349510840b04bc01589510656195c3088661116620042458acd158206cc102448b919650a4245432b92a2021419588cb81e210cc957935f12390cae688865d18963b44bbd412f865600ac09789150cae184433088b1128e232c570494781e218442d986570056197431887b91bd63b4c42885190a3a441486d85a3038124562248085128e322462586592906259469c412f805604bc48a49658b061d4a4b0c6110cae19844588895100e22bc2e28960825f184432b86611162201c09788cb8b06146a0edc42f29f60b14224834b046656bc140827f04f2076ca8888cb04b925865dc893f171d24565ef8d390b0624523a9c3e30ea5257632b847c865700ac19586110cba18c43f4448b8cae184433088b1227a122c49f875919950cae0428cfb06565b6c625495192a2184432b8661115e22c444a880712ba2f142e2c22b0b665d840c385c492bb195c30886611162256644a96c292a32f7cb438cfa8ea722cc3e688b50f9e1bbc3a995cf0f35253636d878a92970b2449a494781e210ccb0b82450ebe065492094fa928b195c21d81708b8b53542e249438c162b2a010cc4b0042344249cc125127124fe221983080571c4c0154395887210f461f41fbaef6343a0f9c41f0cb210f40fd8661072a07cc16f43c187c225da102c3c104090fde1fb8a60927b108445c4939813e05a2495cb71167224ac59449378e3e306a49ac4452461201653780d91505068e0ba81a283f7107c49a912b294220140fd9816926b44b420f912b04025282499c03f016124be1f78fb107af2c941eb926c92571c64a02492982ce05a401f81068c2f4f3c8c340578c2e015a493c4290ffd249619491272a412486064891f857a499a48ed2510489246e06b9724922b10b448a490d8b46578a239c07f04e509d639f958a805711cc13a890d0afa06ec015490d88e6113c015865d08ba0f843ba86252c6900ae239827500561da458e484f8842186a015c275169611ccb6d802b121a2df20f9c1f32065039692080e48a5711042954139801e04e23e9c2a7251d07f635c81fc84eb145413a44e18bda13821fec64707f9166631085988c17182c83b47c1856a213a382c65101051bae269939e815b134c056409180d6024233fc41d13bd198e1e78e988bdf07bc5ce457d887610f4612427588e6198c13a867f0b060f8444d83e9887610f461542758cc6160c2be84730af619743dc822502520fa4917827517d61c1468d42759e96113c24a81290ae6097428885ef04ea02943e9467f8cc615ec239857d0b061bac5a88b2316ee10ec33f81e316cd19fe8eb86190cfd1c164d687c08dd7198c2c185852db629b2239c90b0e0a198c32e872f08e624642c18c490dd6343a48ccc4f0dd632c2382c4730e0a240eaf98bdc8e0b11cc33185832be62f8a239c4730cc519fe16f94a50352042c382447396d6160c5b8447188e611c433f46638cc65c04481491182de0022481c6631216240c48849159f9653aa488d61f1625240e331890b122210ec481491188762442489c43b3055244632e872f03c62c5a331c65d0e5e244432c8663115e44dc4898914922f472c656491596d6475468749138cb2198c458913d115e44dc48991d527ea3452489c6590cc622c489e93f516e124464858c49189e2c64353c7150d4e5df2486c43b2c8a532c38a8b3c92175b6c112490781b22aaa481c421120318941f0977291ef2ccca4e8afc87ef1074af843e987ee0fa2394c41d240d0fde1fb88f701d6037c090872891ef0fdc0ce825b04ea048428946378b4618da450c4330a590676218819d0489144e8a1840d11425fea166c513059923be04787fe91d342c488848cf8b16359499b83a50c0121ee43d8f64919339fc7a981f11e4523167be82a91ecd230e7f988bf9c4e0abc7c348ad945a3862452c65f2da521fe35a838290f74154154908a908f074c3b84827882205f492047f789fa13dc35892108e0b125438247d3892a13f4ae5960925c11f2619693e48f7f1e3c00a4781a06e58e23b8d5d90f121dc2382c57726da) (ReplayFast.packedGroup 6 0x73c0e282728c03197c300496d815253024b4d4951e5204824b3c0a305d525963a0821e92a3123419047d58a7e1bfa1f9c3f30fa921660d783cf1c05210e30a88588a4f14242cf85270aa50d967c1884306c90d8e1b19264929b04ac4a6426b87aa09aa2dbc3e10b6d16a607985090b3e16a46f9494d8e8a1b3a318c41d0c61109629880a30849069e2ef81a72a790d3e0549596866710441a78332928b34640dc8d42927308cc778844f1e960424a90894c807b006c01e89451271251e19c82c322c9244e1478912928b2514699843d0842251c68292cb2b4a2fba4a3c9991a650a461f28290928b3534699843d2c8a331249cd6db18b524ae090825b03920392425c125004d2116095853f8b4644e2298d18b305e10340e181c905d609cca124425b05e04a40e181c907a309cc0b04063883e0f4201ec0631a761c5400d85312db650a4626853f1a7633746458d13051e1ee4377803d20de41b435692cf084914fe2248c8b1a761c543dc86ef0f6a1ccc3a788d7227a35dcb558be1259633f21cdc77f073505760a7815d26b50e6e1e681b90bbe212c1cd442599160f3469d86ef0dfe14fc4228d3686cb10941b249158476503c7c14635858e5732298c72d256a32e469d87190f720cf4853428bac7618d429841e3912e3e0a031c01b00c62454a1487150516349c677843b03c50a2e8a78c630516546c47249138f723e1a145c7b912260a2c5fb4913a3ae353c96592791226342a48ad42912290f1660483c518852456b6d869718523024210843b07be4572489c77528dd243604e802685230d2c1484063aaba1cb40314901824a5b1a29fc5a3015218ac24a92eb0a7d21160dc877f07362114471879691ef168c49c42758892472495682750f6d222e0859825044114c62bf853090ff064c0cd80268d07168c341428b85162664685842f06960f94b23965090db0b14a12484d8c562432295c3c90a5520c62d98609141909ae1ef8c7484d309a4135884c901f168440748299f06503c9ed480f892a491c01d47e9884e10b457f46a18b661a823eec27f004d1e6ec1781291dea1d7e9ad938726991d4e1398ec102d51c2e38f91cb29f223ea383c62709e91a9e01d86270c82190c3488676825f08b432d86090b6604ba318d4371aa61ca2125c431298a0654191824a87a35a341e893328c2309e43db458586960e0a29fc7f72c0d1466b16968487ef433487f84bf1cf10b3e77c85c11f210ae6b9a84691cb909b627f86d709ed02d605a8b2483f70fb4abf419d8b2e104443f401b84da006c5bd81fb11fe21948e392b5169d006e136801b033a0b3c12196dd16390676136801b057214641fb853f033a2d444898b40833b1084a75869b11fa10ec3e888f716662c4c0ce859507aa2d0a29fd3d916462c442ca83df161d0fdea0594290a7e2c34a36885d07ed14fe21094eb11fe21948e396dd162514662108529281a0fdeada8b30857309b400d82b91f022d9a15cc42129d623fc43291c711160ae4af88b4485734f6458b966d078a2c3a00dc4210572006ca838b4a80370ae41fb844916fa299c28c8b3d0e5a536c38b8b07132a2c74096801b04be3e54218870b16b2135c1ea83a91f5114661218b1d04660d248b18b070df62d621fbc2b9059f10845b184392ad90ae615c8a6d29fa2d047c08b6704862c8c1678b5108c220a458642cf84660d248b18b0d16be203cade42b9884253ac47e88ff0fa221948e3852905720fdc1678b1314ba56f44148afc87ef1084a7588fd0fa20fdc52b8a5b293a165452a83d5025a10c452f43f7884253ac47f886511fa1f44ade94fd15f62c4422c812d07aa10c459a42cf8a520b3caad8a56859f0b0c21094eb11fe219447e87d12b7a116429f801f085e53ec1188af685731084a7588ff10ca471c15c83f70a320b3c3838b448a331c1c59b43f7a9fa0fda167c42129d623f43e887150692532c21c8a612b7a2c0215cc707162d09b65b78b6b16e209b4581968914c60ae4b6d8b1885732dac33d88fb0f9e23cc38a901704560ae4167851916521bbc3a787332bb22db432d85b310a90ae65b5968914c61c5433d88f3120a2ce447c88fb0f9e50a44189137202e2d84a7b8b6d0b0a15fc5b4849516c22d1c594858b07da0f3414786ef20c20ae4816874e8b0b19ec47d87cf0e2a0b3a136cb7116d61c54328826d28162ce4396842b239623ec41b87cf0b0a2d1ca1b80c9278210c42c7c76d1fed16165b887450b4a0e140958b29125615dc377857f1fd6136c5b4432b8e8a4c742d2838502563502136c26d16d50b3ea028b2884db2dc453185870e2a21b459441fb970637045b741f38042161432e802b02e21f743538ad103e6587c68741f38b1e34820b8c6310b0a008401581f303f605c4227826d255e3bc49ec96192a624d7cb81832b059d07ee68e97e51a6107ce2c28021005607cc35380210b0a00ac0f98657122a343a0b8c6110cae07ec210839502e107ce32e8d1d17da34c4216912903e60f3c21c885f089e5ea448087cd08ba352c3ba874d0f351c360d981b1187d07ee0fd8c488b0b1d4c2c28631005606741a58231089219749a5870c833b4abc3af8ef103aa0c8c0ce81208c6300ac32e86310c4a1fa22c2c0210056251462c8585189125163128659128e25444a24961883a55e24a8c1b10cb21984457889d2b82)) (q (ReplayFast.packedGroup 6 0x1ee43b6861922312716624852d189d270e2be900e938325b447b827280af162402b49bda8520722286c3e50a19146620885188c1f002c30744e38c06138a4ddc5a52edd1a9e2d086a68cf34b2c33c49a58b9a017a49ec1251279008e1ac802290db0d6402f40e981d22692070c0e110d907ce0f781f280234c3c008444b8822112a4dcc377228e009a4dbc07923a526d637c84fe9363264c10f484d909a08a2330c9a70cc1236e3a490a48393072446d461b88921172213c4270c35172e8c392130b9511f6b7d8407130a0644b6480f30b3e50944cf837708f926be8bf885c935755bc42749a7a2fe22c24aec1c5004d0eee22483ba92af1c5465a494b82fe514a09ad68d100e22c430c813514190d961a3836487871814be8436587860d9249cc9932ec646a408347eb825605823f2c19b014e08a2307c0170e8a0a1c28483348a9f4804b2642ed8f5a54fa0e4c3590e26017c32b890b0042072430c8661117621948e387e483930d64389805f0c1e153c1ac87130042110c4a5805f0cae048c33082df116222ec0dc913d10ca07242e682ec839306644c286791bd20722176c9390fd60bb249ccde9175d153e1ac871300be173449c83590e26008402f86572de629642a7494b86b21c4c02f860f06b21c4c4ae805e92370f7c4bb48898256222233cc3e50cf122263a2935a8fcb1f946084873a6ce2e3a2a2c91b20223052233d2fd08ce4b5a286c34b053211a443f448f80ba21cc2474469846e252a199c6f30f290b2600a8f350bb23f1208ec44d22c210bc19c811d1b2a019a091c3590e26008a08ec42f05860ce407a811d11120c142a28123004d0476164811d0a1a038c063412382460cca233c6e30bfd11960fb902280b7142402d42b9ae6a0ae4234846708c922ce9d588b2925712bc87849179ca6417c85148b3809e0e0a444c339058610bca5b4205a2622e3a011c05f109e242c444820500462dc458c84430b9a1974768975705be22cc0dc87cd16c21124594845d0dde5952102c205122e24fc8c68b8e922f44c40f9488980be213c4858917127e245c32b85cd11121814b7f48898cba2dc459c97bb11fa22247688660922f245c58c8b1120ba2c8a48bd809116222ec89e8865238e313cbdd8c10921b1d3cae78794915f1c54a0247cb8f965eea451c0a3121921361c482268a9f1f94555447d8ca60334079854e82e318ac2cf817087a75bf499e411181ea0c0a02fc84f044a242c45183d308fa1da432c8a1517bd00ce221865905be5294330805f022222c489e803288fb213c1e9890b044a228c3b4847c8d3326543a1447d8cb211f450a8be288fb186423e4639823e15ca0b8c495015260d427b8125023e05c223ec84f08fa18e2019d181006518e632e87b90886196416f94a50cc206a408588af116a44dc3e7872f17a23aac581884d17b6162434c8bdd0e2a58ea1e9c90b109e0f4cab78c4a87a7242c4278225114655bc5c789170c3210b4627863907a6312231ccc4f085a167c30d87a312ae18e447c8589112e311c2e1862b015211b4ae54917971e57cc58c48a39256196448b88a3022e4b2c0f9899b96f22e045b693e311762194ada8b2c927b167ca2f492b92563184625843b20ba305c96581bb163d24ae48b88a3a596228a48bc65d0f720cf47ce48a3822e00aa429c0f512d9213e010890b183a19644278cca8cf30d2c2188199289a14bc4b2417188f2009a010c90b004219e432c884f0c32242c01086790cb21984458913d02e2228c96582248cf330842108de90c3623fc32b8865184e57c433c482d8372214a33cc703183d11f632c847c8043242c010822482e34d9c5dc40218cf200ac0108171169a2d445a58657127919e632e87b90cf220b43b48b12905b010c21083e12fca186c44d8c1f23ae195c4164679968e308470688b1227a245c07a95f317721e7c3298678922f228c48b843d00862d44b228b32922f2c4c615876b1819228e61086591942186a010cb4700423362424c42f07ca269a289d14f10910bb65f18baf17be228cbdd41c9922e343a09cc3c9133504a6094918b305e100c0e181c9064604e428982ec83d307a49c7886f0322190c4954967a3161034c1791a3284a259a4d3c1db064d2696162939293475b84094982f038607244d1496992d2066c4b481cd014608824d1c59f0ee60c849728683270d266e3bf90209273183c01c484988ba1ee4b348938804710ec32b84210045018e21e806284d7028c10b8848807b09ac4cd803d19fa44c4b548be093430714b53499d9b9e058a135d6db04d626723a1c43d238e216c42e913704ae1d0c12a499d933a00f44d08ca92262267461b843d0842114c42e913d2d3926864ce8c37087a1084685871722b9267e2cf94251096058a4cec26b136d266e01e894d067916a632985a885530aa4719904d055e404a4c1c4e3130501d603a8576932f10149b54993801e002c0f6492f82a63bc2154c92f05520ad471f492fa0d60a9c744403d807a07bc49744e39326138c1fb4993896e130c2628e62931f3f8470f81ff1e0d24be3dc892e93133c0c77981f91bfd261e73c9515096239aa4c1ce611ced26067eb8feb09723eea4bfcd650f9215da4bec2450ca9027e052809f004d25e60a993510aed0ec6076951885970b2c1d84975a756025a421c1ef108525c621d8e9092df) (q (ReplayFast.packedGroup 6 0x1bfa2c4c0f523e10f6628f88310a3e1624b6d83d88b8f04e45d643d9933214ec47c86090f9a0f645c243c391f2184c1e145898a3e16241ea8bf522fa23fc432975d18c2453c4428d248b13147c418858883c7078c47c45898b12453c09c8bd88b1326645cc4583887a256a28fd6db0a3e090c607451f8842090c3d188ff10ca50a460e920707be2ff2271c64f28b50efe61c843d11360f7c63b423b831a16cc8c388f311fa21543e883bf0475123e2d2806087ef008c01c94950b06524a166c7a9059a0d7a1abc3f706ae1bfa1fbc2df004600e43b686290ca24fdc42383e711e90d7647490b1216a1e4488f42999fca0a647f743578e0a0b7e3b688d0854f00844aa8c9285331e3400a426f9306138c13783f709764352137c4c72e8104ce3b690bc80eb466c03a91ae81cb065c0c880e4809321e41618049004600e4328862904de4fdc21980230072074400b8231089a04cc1ab42958dda4812099c1d10ee1012695a95b900422b240108abf0a3e2b7a011c049233e008c420813305221622099c023108210c402482c302660a642c440d18c12446410d90bc804703443b6804900460d72033c65b045a1a82011c5cd046210cc137886f00ce005c01141c38e3e035c089c67f2395034695a804981a2044c0e18841199601241218c1c8387044c06882df0093453c328884103de4abc778844f11be0a540e1834105261c243828029032e1cb465386e926c2416c844928b009601243688e4f2106407c153848e85bf0b7c0898651108203442e386250c1a186440a83410c46100c3024625908230bc678810f034d0b7e089884101a211242e382df0c1a186440a83410c4710842258c0f187230c438b86ed0b1a1674846873721151866210844b1866518c607460d8ca210cc302c24902fe144e30485131bd10b7e2e38113108203443028cf92262205467f834105be33da302c8410c0a518c652460590821944219824902fe45ac67f88970e2a23e43cf45c7822621040688ac108421814553860d158a5b2440a8acb15861c5c3768823019251dc41a88d70eaa1d3c2bd85c68c1b044c42080d108421814553870b2396032447c9361112e232a302c1130ca210cc12485fd82fe176e3d186090a27484c8b441138042044cadc8abe8227176c2278ef1255e17342fe84310226144a2fec0210bb6034456482951952518c3848d048bb7176c068956f004232e456f8cfd057a566a2edc0d10b12008422485fd159244c46858d050bb631d22fec43303320d2c1f293108b130084adc8a931d2e2b522c1c4032a89123e254848e8a3f10ec80743bf8a3a147c1df91f28a1b1c5c4ab40d18a1a0d643b680d10ca210cc124817f0a4d1436adc850c8a4f16cc30494528a1b008457a91870c1223e43e683d9154911a621d8d6b2b1d112e32d95be85bf16344404299846224d2112d705151507260f085fc80870b0c21783370dc64074325878a805710bc1f284690a1a0d2c19382990fb9008e143802280431c4c0104023a63a1d1422540218392242c427858308760894010802b0046010c16f8c392c8a471c607885d100e44f429396330a75010e0e4884f0b060894010802300861622293c6532aae08c407a85268b1319640158021027a10ec4a48b5f2c8a532c3a1870f019a2bfa2c1c1c9109e242c32e82250042008c6178b550c4a24fcbbd8cfb0e5e33c226ac5a91309072626a81c90b060894898802a8b07160c4df96a91605160e01082248a635a94ac2452d8b666072225c44b0731146eb838cb4899701b40f2442788de132a1a9d2712786091a0f9c509127a2542091c1c526ad00ae01081f300560d4c32c899b03e6008409184270eb22d62213c02102460d4c32c81f30eb22d7c45c84190fd214b45af435380425b6c0f98123162a00ac3ac8b1e85bf008c4858b14839b5aa467f4171839a05c202bc35305a500ce3d684992ab100860e4802100660ce4422403380ae00cc427890b135630bc4369757116222ec89e886505bd0736007811c826b073411040618a6203b44b3405f87ce08a2010c1c92852008402bc659142a015a010c02100ae00cc485884f1862311c21d806100bd00ce09a805680430724a14805700660d6402f80210c1a22c445d913d10ca1d5c16fc90b00ae08e4439916d00ad00ce3118057027a5b6c213903d05be213c67f89f300650b7e02b862305bd109e31184270cca162462783e9201e30e2213c8b1227a109c8be8c2e884f22ec43289a7238e213a1e1c7cd2ba10b7e32c866083d305840c881b981c2212a08ec5bb1149015e0e4811d03d203c49658433048a44c4437817f032206e44e2865900ae109c67f40578cb20b7c3f1805685bf19640e48cf90e2a03842c193e3004e22d409287cf0d0633dc3aa86f118e506e608e81c901e210cc122819110de09c40dc842101c2009c09281630af646820dcc11d039203c4219824502fe4b2c0f481b913fa30e20dcc1c92262251c96581e90372270c45081c88373213c3ec8c32823b0f0cb6d8b8f0cb2109c1e196db171e2f8c0e48bc5023a2f742c194290a3621b208ecbc503920474427886d0886167c30294a505be042c0d481b90ee62f441f28d652e410f0e1e18999137a5b6cab78b8887871da44858b8b137a21b401089a50cae10ec210971d2141015e32c865d0786015c6988d290c56) (ReplayFast.packedGroup 6 0x2746ca864d002215a4198817083271d0c3a787132f021c5423790cf21a21d6cb66417186461bfc08881711c721c4c3a197811f1d05c6051900b1f3100462dd8011043219542f885fa8223038418f823b013a028c45181110d0a1a4c1aa81710cbe51841af801082e3064c23e853a82230c7c0b881110476028c18f80f50d02118497b947488c308ec051819308fa167c28480e10c82118429d426b842209aa230c49b0c021b6c2b8423b82e208ea088c59f116e03d40888554863f05c4429419382e203d42cf819302d50c3eb98970e8327038407a8171287e04942cf842f1b2a142405480a31146192cad981932846154c99a86412ff25c3c1098f112bb6600c3d788248327038407a8171287e049405488a31e52127c346859f0326028cad9842f0a121bac2a986412e1e3c44ac4419381c2066c0c988a3037205920b8c0f50b3e038401e81710336064c45181b902c505c61878339007a167c284831f282e142c3f281710e4a5dc43b9815308c1142e4d1830f007a0ce4010831f07fe226a18fc42f01ea167c1a583e506f60bc413f9833269a054cb5a81b8861f00f419c80f50b3e268c0708899061e0bc4140827f306615540b8935b1b9e4bdc09284cf10fe08a41de802111350c3e44c803d085e03d42cf850901c20c3c0b1831f024a15542a9902b10fe0b94320899f2b665c3c1bd8383239e5652187c0a9013a028c0a988a3061e56cc003970f1e220dea18fc0f51132142c01e842f0b3e03840b1812510fe1ee43da87b108160c7c1c14899807a03d42cf80e10ade058c054809d11463ca49c34171913204ac0b886d09133167c07a80e10aaa1dcc0b1816711461bac794803c82e305c4325c59f01ea15544b68111a70a04420b8c1250b3e03d42aa80e1007a054c43f817107ca087c8df94ce82e30494070803d10fe054c2cf87e5061603d42aa89a311ae2524a2b864b13ca05c41cd89348c9710bc3f2830720b21aecb7e84618df222c43dc82ab01321bbc1b991208647027414f41c389d65f22096c9d51a1211845af88990c9630e44e98bcf19fe10841f081390f4633d447c8447025a225c9579619086651e40ea8cab02fe4d8419180e71a0e070c56549d588c22d7c3258c3919fe5264bf28cf493a71184af98b5e88c3192c61c889913a62b2c30c8bcf19fe2754684862908c127563258c3919fe453c09c8cf493a7192cb6d8c389017196c0d8880a80430084ab849458042251201ec02100790f1601083c48037008400d49d1804260da4e7c0212f5d27360108c5e93930084aae49c7804233ca4e2c0212b01270e0109574937f0084aa643ff80420ffa4dec021243926e60108b209367008456a49ab80422afa4d3c021185126960108b4e8b2700842c9499b8042293a4c1c02115e925ce0108ade92cf0084576495f80422f5a4abc0211a3d25460108d189293008468949478042350a49fc02117e524f60108d48926b008469b490d8042353a485c02118a923a60108b9691bf008462d48d780423132468c02118c5232e0108a92917700845b748b9804234ca45ac0211a5922c60108d3a914b008456448a180422d7244cc0211a152216010895e910300845bf487980422d9243bc021170521ce0108b0a90db00845ba486780422ac242ac0211831213e0108cc49097008465c484780423322422c021165d20d60108c9a903300846384815804231aa3fac02118111fa60108c808fcb008464547e380422f823eec02117d11e2e0108bee8ed300845e64759804229f23abc02117511d3e0108c968e87008464f473780422a92389c02119251c260108a6a8e0b008467446e980422efa371c02119dd1b460108cdc8d5300846a646a180422fda33fc0211a4d19960108d468cc30084517465d804234fa32cc02115cd195e0108ce488c30084685919f0d2a33342308d068c97090c67f462587de2c942f78efa8c47389c0f88f0c820302f40a681008c3319448aa8356865719a419541c98f120722306cf79009e208a303c6270d391646322881904e515ae1f280e1044e1f940e289b887f34da438486330e1214243288fff07f209741308dc300f64a0c12443eb87d651ec2018867050510fe356934e868f107c6d742d580e2127a117c56b26f90516010810b0da200bc6cb84af222e486c6c092b710ea21dc09e8145087e46e44478e9d009602f41178fa90d5247dc13d82d1057a0b541a3924d0fea14543a485908b071944a62453b80420a2c5f08d37004220c467e423b81ea26ca115c22b0475147e303897287b31bc4a0043c382b65a421dfc65b0e850a2e14583d92db60efc37d8c35132a34221dfc60d17950a2e1ec80d92db60a2c37d802107aa160c5cb428b804230dc4ca8d0a81b35b6c1ec83bf01b21bec1ec83bf01b20f54145881528d22e441e1853a85170f641df82d105162e4c38c86090a3e18b45c896c52c761f3c44c428b87b20efca3480d9883a186406c864f0b5620543388603132a30c43d186ed0e2e04e447c88fb0c4630b206cc2d1132a30cc06c87190c12147c316828b186118663048619102a2f1c37687172c9a04e447c88fb1786188e3e687cf0892243230cc2d117921c6428f862d178e58ec7b188d68a3f1cb43b69114877f0efc4188b99087a403c1df43d987b2147cb6d86fb0c1b26645ca45d38ba65c3400a46058152)))) (q (q (ReplayFast.packedGroup 6 0x50d2184c443021e0d8cac7430598e65aa45d043018e2e2ec217dc7150e2e3052155c93718b908ee5da871f17e107160d881b3188906666bd8d5503e2361a0b8cd991aaa36442328d8682c31cdc1e5967282a34f3c3cf4111903e4f4cb5540dd81320f7c4e840b78696008c0cc843100720c9cb7581d31ba20edc10f862b1d1d0266adc897280c307bc4e1404d8f161a6c35040118022018404c853b2852071406e8061013210940f48011009a044409e82d1016e05c40a88161019225bc0e082a3044e08ec8c48e368477359483d87671bb905c617d8664816f01840f480b7038a03740308099084a07a40268111055605440b080c905461f5471b4151885e0384092856502a221fc0b8821f0452009caed91bb231241ea0e2c0dd085e018404c842503d20044026811101c205a40b5812b024a03b4139887f2b66087c1bd81c52376505c155823b0a8638dc82984a324c612ec72342ab916a195c389956712a103762178061013207a4026811101c2168c29f88f7138225b443f8d95001e0d344268655043e0dfc0bd924326ba0c0427c406181c2044402681e9007a04743dc85a300c210bc19c801101ba21fc10f822906020aac9d595db2e510aae96584f9041a359401382ab038a08ea180c87f085e139cb35820d0df256ccb7e837e81bb01340f4803d023a1ee42d18061259610bc19c812509321a0c2e880c905de0b8c15180dd282e0eb413a42fb8fba242c3308947116a0efc32b42a38fca1fd4abe8756841b03b4bb241e9815204763dc811881cb15fc38a83d88023013407080e5069e047405188a31e5216ec01e801109361e14300411d809a039411387b902390396026811101c2197c07680e5007a066cac9827f1b9a533a072c0e1009a197c05180ed03a604440b887b9138e04ca04cc86f04e203c421981e90489013604c804d01c9063e47488d10cf6237a072c7b91a45013604c8425009a4b2c1f287b9047603940c789172bea0c04812418f81321ee405486ff139e428a072c3e50132038497e80b711460844a9495ed2e1e04ac36f96ee816f02dc37f86d90b46551c0b440b7a8521ee4a0b90a30b46273a04cc03d06720f943dc80b70132505c8c485a301c90266026803d25960f9405b8215305e08ec10e87b9031e083408c809909b60a8c0b1936d00fe5c3c13942a3807a1ee405b821d25960854c17820d023201341f2823b0132139c10d811101c204940a782fb2eca56ca106c111007a0f9405b821b031e013410a821d0f720bc4177827f05020d9c0b181b9046a5c3c18286410c8e16f4317848706d613e431a83090f6102de01e87b907ca4b2c19c804d0222038405b8211041a20fc0c78061132608ec1518125029e56cc46183058f7257d417d8301850248443d842fb885e0e0c17c92f90df206ac183840d0f690a8e3dc803d085e03840b182ef0232026417d86b10d5e13dc1c1807b2b6508ee41a87570fea1fa429587e4831f1ee411d40b7807a1ee4070818f016e08ee2d18118831f04940a9818e816f1ee405b80a9023102de01e83e500c21ee402680e1016e0a8c17d86b1047613da17dc6f92422588a17cc42f2c050a8e05b84fd047712640c7c87f044102de37f89cf2216444c7ab8e8b098a2514485404d8222038402681d103a6084410a81c704e602dc4e0816b02c20c7c095818f2376162c37f82b92e861c4a0c7c211038e0744106823a82e310bc1d8827f27965d9205bc0e1009a197c0e381d104e608541088111007a5d943dc81190b46125423d80b70fee449c39386f92dfa54e2026c0e1031e013401e833907ca162c3dc811d0442240443f411d8c56046637f80e5939e3fca026c11d031e04440b88221009a12742ae8565063e039432a848c809b063c0b88221009a168c08885fb0b763de408c82a30606054423942a383564dec0c9c2b9054d04662fd85bb0bfe0e9c08c82730fd60a8a08cc5ff074e17ec320938f0c92191c11081252dbe0cd42178369023250520b8c04d0b46063c070821b02e20c7c11d812500fe04442d182f905f61db48c4819285f70f9489a82c30b150be60d594af060908ee1398027060652ec02941718b46044400780171e5208ec3b681ab295e064a026c18f0222013400b817105f60be40b085611dc6123410d897c809b063c18f8301044238b42fd804d034a19049c7431f893a15941e84301a31204442d1818f060205c4182cdcd03250c062d1812502c24bec0c942fd8f723fca0c9c9cf1fdd05c608e85a3031e03840c980270762013411091890eda05c20c9cd95023a04442dd81930436064432a85fb0aba19320c9cf29023a168c0c7946104420d548c486bd02e104760c7811101c205ac0b480ed01e204940138d951e5204742dd819305fa518441384050a32166c0b842fd8b76086c32a88a6847716eca308827080a0c020c9c18f02d204ac0b5816d05fa0bec07680e1024a009c08e92ab0b763ca46ca80f10222233c37f871d0caa0aa40c98892831f038405488a31e5200f437f89cf1f2505c64e7909e802309c408886550022038445185bb0146197c0b882190bf61574246417182b616ec051809d28c2209c20283c30609004607088a30dfe004410c818f139e1db44e390b480230384051865f114616ec2fd80110e5e4bf2008c11101c2028c32f88a30b7617ec11182710caa) (ReplayFast.packedGroup 6 0x1bc4210857f0e2a53ba239c0052db6502c02e869506f21694001833908e615f437f826f201e07046194473af720cd21bccc01171e3124378833480bb502c002800306725b6c34a85a500ba311c61187d918a101761218cd717b634a41bc84430e2a23cc46c9017226e0172176c43d2e7208fc02ec0c902fe222c0b14019891e0042002d6db000a017400880190cda18a4a05860305da11946278d39085a16cc9b3806711f2140444b85c308da11bc27181dc85db0bb402e8011003219b431686ff00060ce4378830e866b15fc38a833485db001402e8011003219b4314940b0c062e8464493672db610b42d988f91802225c03385c30a0211b423784e3190d001600283392db600be1f495a8800b01743768011281618a4145842f06b218b402e80190cd219b437f800303de0b4409e847d099a4e140e0851501ea058c002802f071a0bb4a558d5e805f15bc03b8473093d00167b28ecf1cf200bc00244cd802218b402e80190cda1bfc001849b9c3a3f5425d8fb888fb0044316805d003219b437f800306720c3a239d6fd0dc2568449842ed885e47c413e838d05ca0bb2187ce1d1faa12bc25d8fc91f7235949c2895480bb004431686290672017404996db08f61bbc30195b507be23b202ec0110c5a1bfc314940b0c0634bc6428d2b17b65b6c37785b3061e311c6d4882d2b3234340bf801f07ca198a00cc33900ba359400885a52fc25b6c31686ff000611cc00c86ff08fa230c642447d8dfe3fcc45f847b98060a7e1c995a880bb00442d2829f2fc20ce431686ff000607bc09e85730f920174239c0110c5a1bfc314940b00064e140e0895505160c12238c8a908e212ec2518e6e88e3398c25790c2812703646a2405d8a963fcc7e88fc31c4e017401880932f3e1f5a234c9bf0da2110c46b411b9de2046c2ad430f97b634ac4188cf6853f190c33a42718c8619c2074d45927ed000e008815f02a63bc40ac80a904e2028c04e83390dfe11a49fb8671043a0864239829f08f635cc00180e90eda0c147f782b31f5903a613880a902be05640a98ef1002211a49fb8671043a08642398339013a028c37f829f08f60bd4109847101d20c3a23dc6ff0aaa025c6948c4917ba34c414a851f1d2e36a467c8d0f0cc6007a14fd423270a478ca678681060a0a7c15644738022057c23486710426086410e93f704e20a2c21780e1061d11c66b98dcd07010c3e051809d114656cc18744698152057c0a9801108d2028c04e8669269a25ac07087a9270e197ca2c44698152027433b86750c521d7a232c629084b2f8c06c8bf483bb34d4212801b0d5207741e8846517e211c46a5847319d611ec09683e107863174210846888f711cc67584711a96109400d843b2a5e256442e4473884211c46a58425003655e48cf8c5c88e33e04690842500360f8429e889b025a10f44668c5c88cb1094af9801a884f107cabc41dd884a006c0ee81bd18b9106e20f885883bb106c212801b0d5252649578ef11a4206a40ee811b06d22fc43f98651063604b2212c4251a9634d4213846502723482232d14f1e9e3172213c3df1931109611c812d1a6a1c0c7c08d2084730d6411c8d34883703646a54239825a1aa420d823917e2194406c94711a95106e354861917e2106c62e914f0ec6348220dc3d50d5218645f8841b087a26bc2284239825a08e414596a1086e10f4a498c5c875f315c20f87a30c3a23e43e697b90f390cce20f88d10c0657cc59186290c5a318462b85b30f4604e481088f9188a1dd444b87cd24f2147c2e1879d0cda04b425c83e51f45044e20f87a3083e10f4b2040d984865b6c08984650266036409c8c4481b32e642e680d90c12112420f87a311f21f3444b916902fe0ccc0e785b30b8623f43e888f3113a0f94a5a83af0eea1edc8e48c0b2576570a1d7c1a9070e18242d99021002a17843ca83df075e1b1425386cd0b4a4adc7bd433387ca088c956862d0eea315c1998c0a8267044cb6d8b2317321854b1981871012225c8b44113884a119421281330c0604f411c811308e218b42d9813d0472044c0c1812d281611ccb6d8c1b18ae109c62e447392962612238d6db1645109609e823902261092099c13328921196b6d88d0826704f411c8113289204ca212c4251e9e11861ef8baa884b04cc0c189990259060e4208117003504ce35088770f7203444d4944d25961aa406488470e16467437140d188421ee44cd812d07aa04cc3b685b30c12149c8108de90306019c06891190eee1dec47c8985042a225c3548f590b86141428181b708e1044e1ec8113301e2342089c3d907a210941f0940b0ca21184b7d8249278205fc06485b718360aac0898c5c88c310c4305812c884b603c5cc43f3831204b21ecd6db07a32b841e88f8115ad0f461e88a95255e072c5369499010a260c1ec8a7f0ff2250a1ecc98d15c10f461218ae0878710c49e085831de20e2495743ada14e424c85143ab8b4a1e6c1c2438f8e2e10ac21c83c722b90de6694867b17b5065e1bc86510922065c3de437f885a59ca1bdcf6109990da620f91a686c7335c09c8cce86bf4f541f988e286ab2ebc1aa982315f50d561aa8b87089e524c5d9914f0b8d0d561218bae869f0534426434d846a0e3c1d589a0866b44fc6bb4331ad2a26dc48443279c3e3aa409f8eea86471a04b31431f8c9e)) (q (ReplayFast.packedGroup 6 0x702010c0050032057c34a940b00060ce4010802f00bb10842be956c805f1a5400d802f083e25ec1ee841f00ba217422b91c7087a2fea02ec807135a44b41008fd2805f547c1ee956f17350086497800480330014497800502be05640a9803d00fe00bc19c804d00321b4437483dd00423a42026c3390eae061c08e4019800a057c0ac8153007a01fc017804d11621f8c46b801911721c540c388d88033110c0af815902a600f403f87e3005e006440589348033057c0ac8153007a01fc3f1842d005e02049729835206e00644f288b5054a0cea026c003000a057c0ac8153007a01fc017842f06720f74010805d009a1dcc0388d6500c6125400c89e501620ab4022855523c20b9409340639d2224fa026c33900420f74748804c80bb0ce402e806280ff10bc070938f048a0c34038934c80c700841ee804d29ae107c42e8daf227a063a02ec33900420f7489894d710b644dcb5e8e9111d100be0a9800306720b4409e801b10ee221445d89a5226221cc0179835110224bc1df89b8805f211443b801b02a605640af886d0de20bf400cc5090aea5ec4bfc8554800b000c19c80050032006c34a859f01ea21b443b88bb134a2114378843b29961c3c7a3983301ca0c3a00cc00500060ce400c802f02fe017403185a50d2a0e140e0967b00fe5b6c37f826f025e57dc1b88954825f2e8c6018c85087a48aa03fcd652576491a031c0050dfe0ce4017817f00ba5b6c08e8019000a018c1b8807f12aa0a6c99b92bb07421eda08ec7e50eae0084915407f805e0174001967a80bb0064017805d06e20014a05806280bb0014a05805d00c71bfc03087b9139e42da02ec0f1005e038400c830d024a058c9c786430c820654b0b940b022e10bc00280030672017412d85b500c6359499b85790c365052031c07f0ac65ba42068449060e2734a6382a70c3e3d5476b8f4d1c5e0c4440c405d805e038400c830d022e0014b95940b00f201ec37f8192805f00440f5802f0031014e37f826e805f10bc001802f05de0b8413f836700a6058c0dc8235208e105a029c00500a500be002802f00a7169408e402f800a00bc33b8118805f10bc00280030dfe0fb499687b912aa0d2c1d18695070a0e0c0e086451b9a09bc1798097191d0066001803d28160062002c003000a00f4a058695003600660d083ef03d500464c4801103e207fc79b40119c3607d47044005800600144e187b9085e168c19c96db0022032407882e305de0a8c4968db71f624d0ca0b401193861ee42d181631f620fb4a85856f0fed00162d180032eea1a5433b801b0d4e5b6c0178499000a058c2b7801103ce495c224954903d50046bba85a30cee001434a802f092e08ac19c8d650932000c00d86450c8210bc00881eb07da0d2c71883bb07060b1c413825900a50046bba85a30cee001434a802f092e08ac24c842f01c2000c00c8011060e013c45584fe800b03b400240198b461a54bba802f092e08ac19c8d652db61a9c001801b28160b8c00c8162805f1fdc9234019881a168c24b856f0f6e1dd400c83bd06ea00bc02e8c4f18020dfc5c7405da7aa50ec310842d11ca23ac8818bdd17be2254097403387e24f52017c42127a90066b9091b72ac50046322842f003e55641f687ad248e125c11c40058c8a10bc2d180e105c6053c0ae80332699000e002805d00225dd4008864f003200bc14a842f00ba16b4002800301c2018c07284f704da083424c822b23a256cc43f838281cb1ac496a9211248d018eb9984fd2756126443f822904420f944c995b300bf490c1c1402f80320014008805d0b5a502c00183390d2a1a9c145876d005e5ccc27e93ab1aca0aa46438ba1180232240318c72805f000c002805d00221a9c02f844928165dd41458695005e16b437396090df21ab435884f7093216440b1856f0f6e1dd40728bdf191233ec69893d70cf5039607291870a4e23e40bf87cd04520ef43cb40e599f21824764405f800a000c02f83e7044d017e002801100ba5dd407080190b5a000c4c98ef5004e05cc02f402f8022123c002801100ba16b4a058003067200bc5e08c2b19be107c1f4847c805f001402e800301ca0a540178d39191a313c1cd856b1a2900be19c802e852b0044353805c847308ac1838dcd2e9d08ae9d5828113690396002805d0022502c096869504721a9c14584251a72313c031c65b04550176002800300ba004434a81dd00c634bc646846f0dfe0a5430e90d5270a12047bc847f1c5e002c1ce82290d024702031c0050022018c1d582ed0672000c002805d0022018c1f480e501b23182176c06300ba0044a05842480c7018c02e8011281600140018339285607740e082ed17d62eac23786ff0de6187486a42ed92d20fa40728c0b07be0eba072c41f08ae216c42e9137100e169417640638672000c002805d0022502c14596e1285604b403183e90dfe16941378f7904520ef44ad4063992a315c0318bea80bb004400280032816017434a85a506f20cd45d080e517b90cd634a84730dda0cd2239cc870de21bfc137861d03821db4888437986f200142d2805d2816000c21e8473083e11f622b885b10ba44dc40382ec88e710f434a84730dfe09bc80781c1179111ce210857f0e2a53ac8ae88fb077a1f3c11487551ef21b9c1374379800a1a5402e940b2db60de42398b851726) (q (ReplayFast.packedGroup 6 0x3e8c7af81451c2503861f785a502b2054c3c08063076a00bc02284e90905018e26e935100e20edc05885ed1d9900be8da801b07ae0fbc2d2813d1f3e3ddc7d084931d3a00bc7d140318342017c1c58efd1e0a37fc77f80312f3a1b1490d8875056a464c77b8d6d13ca039202fc4711152248ca35405780321694a0580212db60014001833905a204f408c812f00c6162402f805701da1054171809701c23aa47eb8f6b1f7603c425086ff1301038600d85a5012e064c0ee866906960d6409e81270dfe036c250816325ba22b43a48593111a46e40ba87a901c105d67de8aef1ed9049e2d2809703260d2c0ee85a5027a1bbc7ea8f691d4e3ee43a48fed01e2126c25187a90e7e12840a987811f925db41dd40f1a05e164a076c0210032046403180570006162400d8005085e1694a05830702b203b40a780f106ea049c71841719e76065470f41278ba2527c0cc40f1869610bc1c1844902ea067a02bc2e105020dcc31a801f04f2192402b405f8032018c2c493ab0032018c2c48021069610bc00180f101da0b8c02f8db91c6103c609781710f5205c400280190b4a25e40028171003216940b1812501e217ac26794d881e300642d28163024a008408c8171074e001441089552db64ba4031842f060e000c2c4801b01e2502c19c85710c8e0704413860d0326189c09341c1ae2a54e20b8c063085e0c1c20a840d000a04bc00180190cd200841a585a52db60ce40b8419583e23c1a0c7cf3903e23c120b8c7b701c2058c3c0933f0775038609287c90ada0eec326929f02f60792031c005003204bc33485a500420e1c00182d105ee0b9417880e10a12138c979872300c6208400f827905a6058c6aa8d8f1b52005494086c30d4a452c6c840e18006006c17282f7000a00841a5842f00321694a058dcd01c205c420b8d7d1b3a368c6b38523032505c62248020825f008421780190b4a19d4322812f05ca38c2097c003003228cc00d85a50cea191408c80212816001409781dd089249e48eb903b074e18cc7fd8fdd0e9a3fcc0c984f3125904be00c8a330b4a19d40028ffb1fba14842928fc31d5e0704267814f2699049e093815c823303c401080190b4a502cb6d8003067204bc0c78fb081e30064a058003077a03c408c81710035064e643898d1749063e1a5842f089209d431a878904f21ea4b28897f2cf6495cb0e417187c20572097c11900420d2c21782f11b9a0df208cc0190b4a008419c80f523e2193c979872304f209d2078c3bd00321694002800301e203d428484e323e2018c41082f124e503c600183e3003503869d583830d6e377a026ce011c0a12e47034019804200f4b6d800500060ce43dc89c300323ec402680e107424cdc22e404d8006013442240198c6e0062070c7b901c200f4002813d023224b47c388bf0942168c17782f105023fcc7ee8eaf1ff6412c29289bd1fa103860028339027a057c0ac81530f021ee408c8fdd1f0e3abc25084dd09d23f447e1802f8a4626f200cd617085e03c4122819503720062010c021000627141f695dc804300bc010800300365b6c0028339281603841f6812f0c4e1bfc0ae83e11f4e11ec14f97b882bb57cc5d0412f82ba05c45d08c01025e32220b8c3c7024d05765cf8c7f17fe04be1c9880a824f049c20f812f12e22fea097d4a11b5e217431f8c9c824f2e9cc068b84823b054c9a6873d26b5039617782f112e9038600280e101b6000c1f683390b4a505c15685a501c20014001802f00420ce4a0b83ed02b2036c07284e91ae6025a072c2ad1ae646ec04b40e180060fb419c85a5282e2424002802f06721694a0b800307da038401082ef05e2025a070c821275638a2017c00500060ce42cf80f5282e00bc8da91f101c20fb4410806305e238a2017c02f0672167ca0b8003134a21144898878805f44c4b6d802f009a0386b6d80030a1203d42cf8005067228cc8da91f10c9e0b9417a806301c211e4267899f04fa15c43d696b281c3167c0b1812523e246d435b83ed0c9e505c2848823001e4a1c0b8864d00fe15c4345863280ff4df4b8840638a12167c0a984e9008a47d4058402f8672167ca0b80f5000a000c017806307960ce42cf941722625b6c0028603000601fc0fd86e880ff11a41e5807f11ae10b4728407f87963a42031c3390b3e505c89880f52db60014001802f138a11a44a48e9112bd00be8da91f107da0bc4484915305590086b6d80050c06000c00d8021005e018c03f89571a1e502c3138bd51a2e107c477407fadb600bc03183390b16000c00d802100fe07ec382407f800a5b6c01780630672162c001801b0042502c31383ed0dfe01fc6248b930afa3a4203fc01b004206bc79793e72bed018e001801b190e30143a78c7d2816106c5d2402f8006006c01096db03ce00bc03f940b00c634745ea8347187d01fe46f980d1279018e00196db003601fc0f3806280ff1c340d78c5880c7006c010848a805f000c00d96db067222e46438cd91a1e31242d281af051e505c795402180420f741e58d0e8043321c1e38c7c803301fc0b14005800a24bc00c802100061a5400d800502be054c4b5940b02b20ce439991790d2a240c0178be317722e3c38a879f088623cc47d91370f9e482c3a88bdf0afe1a9c5ed402f885a00bc47e87d12c6100be216867b0f4a0734387809709a6) (ReplayFast.packedGroup 6 0x44f406683d11b8224ec57141bb957206ec67042bda7ee193cb708c50856b167415e40cd85a603347c0826c819b0334121890a819b525c43684212db6242c170872f10da09b421c83c7056a21b413683c7084259b442e913d23fe1c3c066865d1b820182170d579128d0b4eadc8658858f4484892878d22310af69b4865104620af428483eb07f10af6284859d2ece0fe215ace9104f90a9e1b18ce2854b5b6c56c42a38a8a2014547404d809a0a8c78c84c71e350a8e26084bb1e410a86008801a853f0a7c439818d11410a7e0c481870ed106ee21e813d143a09f429480610c3206ec00d429b8baa3f3214ac3cf06be1e6213ecbdb04fa56a421c843d04da52645c8427d97ce09f4c118b0484fb1f7414a8beb04fa2e448a7813904d9008e13696db00450a567c0826d052a453c1218b90849b1e24aec862903a609342b180e8852b3e041368b0507c20a54a4c8f4f17210a565828be7301e5b6c5c84291887a108422b899510ba201c89e94b51b8235dc06497e71979008e121802284fb196c21e842114ee112c34d913b17762f9408585ce830b502c024c8410091008e0348c53030a09f4a05802284fb06140348b9104fa1bec618427d88420f94217946d10ba471c22b8c23086e56c41a6802a830b01a4609818518260a445c8891b1805061661883d50b29022e09e861929b62e42034c27d18a62c6c91c885d227a022c0348c1281172c6c91c885d227a3704628885f1002201c147808b2ade308a045ca8d1636300c05983dd011635548b18c31030a2e44aab817f0c2a0822147c28f17220f04609800318061bfc8fc428fa8161dac609427d84fa0a3c14a86a3087a216c42e9137227a5d7c6e08be71a7a502c65f81170e2e42ec6804295887a2c140c1940b16ae5b2c59d428f884200e432d980f0036299489d844b0216173c5a4427d84fa00e4213801b051b26447df427d887a591409e827d12a62dcc59d865b0006365434c8b4922c626645ab427d8f4210f4210913d1b820f846d797e91a7909b6686826d048630f2136d6db1a1a254413695a9087a45442f98c3c84db2b3c68b8d1b29fa32bc4a8869b2d1210f48a88bd3069230f2135d5f317b5096ebdb8fe4847f0e9441f91b100f2598426b416182c2072e465897301ba3d3a0b0d19f12e626ac21d81cb10ce05843ac841f01ba114442e8807083e58ccb46823f0e1222940bf88488397058412d80dd03961c24a4c95910109072e0b081cb04b603744b987591de2042c8cf89ab08760af4394885b10ba20ec40383132d1a0a34b9088a482c325cc3ac841f01ba4abc0d481611c061c2212dc25b07da058639b89b301ba25cc3ac826b10b6262c042877f1de2042c1cb816084d725cc4d984392405096e8a7875912e6107c06e8709255e06a470142598ca24d84124960500d60982122c07710fe419a0bac5ad02e908e6216885708a508ae210842b1095078695780731de107561de889a80c322c40308f810cfd034628881e107f90186030812d01a222c41ea840080c30184adc83d110ee1c0c48680d9116104461ed812c81a322c406895b907a1034608888d103aa08ac43b87b923ae2434068828a8457044446883bd084236bc397890c83ab0444468842107ca1ee443b957923ae2432088d2af07525582030c8b12b7201841ec8f4f11a103c6280811081cb111ca7d825f03aa220a05bc3e5016d038604e826a80c7018c07280e101e239b2106cf3303e23bfa0bac62d02ea02a41a7816884031db414c41ff8b4a059a0a8c60302a107ee0fd87170e2a319a0fdc1dd0e3e31b20fac8150eae24143a740d3833e146c0698bdc839b5a245ed41c18cce4a7a04cd5b90131067e06a80d706a90266b6d8099114a25cc1e8819f12ce370447f8865233e1a244d5419f813222944c587092d0e1d6411985090ca60624310915728a505868cf89aa81330584466898b013256e4b6d870913660f441c7886682c356e415096db119a262c38489b307a21d642168160833b0f1c7484099adb602620cac42f032a0c0a0ccc42f00060ec413f8195833a0bfa0c9d1b1065a1eda0bac0a90b5a05aa0a2c6ef11da56d2097cbdd17b61bbc4a04127a16642bc2928ec682333d5c74581f11e4903c607284ad1d01039603180e1098612ac73740e1898e13144954063930e545426484b321d1015e7ea87491fd500c63208670805f0f844604021885e161200cc03b25ed001622486108007000c00c85a50062001400d80f50c9e4bca002c05700060fbc00c85a500425b6c002833901c203940ac81530f02018c9a68577005e19d43d4933f076d039607080570032502c00180ed03420f5c018868107de0ce4942958b2bed038602b80192816000c07681a107ae00c434083ef000a0ce437f84f30d664a14ac589088063015c00183ef0032502c01096db000a0ce401886ff09ce13cc37c92c30c4e450436a801b076e03b476683308063015c00180190b4a502c01096db000a0ce409e80e101ca03c427c803081e3000c02b801901ca450400d8339000a5b6c010940b01c235941eb83ef034203b49428e290bda3b3414440ed83421892072c33900060014b6d80210032502c02b80e107de1694076858901ca1c8c6b2878305a503b61f7801b08fe0f5c31381a1090e3b3494240e5871a0ed41968ebb07de38a45928f771f42))))) (q (q (q (ReplayFast.packedGroup 6 0xd262508592800312840004023897e008a1a3c6f100450cf62608022867712f401143398b02008a19ac61d00450cc62c68022863712ec01143138972008a044c08900450c462628022861f184c011430d896a008a184c4b300450c1e258802285ff12bc01142fd895a008a17cc4ab00450bce254802285e3129c01142ef894a008a176c4a300450b96264802285c7131c01142e18986008a169c6f300450b3e376802281d318a4074411d82be04720a2c3df02890af69d6837a85731acc17c419783de0f5a0c8c191032d0aaea748d94854f04f430c42a58bea1d82151c65126c2010447842a1896e008a14ac12d2d522f8a115c22b137e45c4148c9c923fd0a3e19e800306850a3630f8022828738747ea81431dd109f62e9846a84ef58442e4408d811a008a137c72d05463aa4136c2fb05550066922801884d71b5c117c22f093d08a61f08ada831b2e840c68c7283d708a40f5801a84ab088415041ff801e005c05841f9859e3e2a0e6c26f09fe008a029c0530045072e1179710838715fc011416f87c605ba049c0931f2506ee8f68199993a0364646416f87c232320b0c09703ba051e7ca81471f25016684780591f29051e3a68f8e8283027491e404d804601349318360826f008c13b8fc282631adc8f141138386121c079816a81ff10f422a402f805e0f8c1ef83cd16c100be0178b26806b235446e400982de00d4004408f811e008a031c4fd00c6008a02fc4f900be008a06ec2b9004502de237802280af03fc02b80b701fe015c38481cb119a210c06e89732c6a1dd4ab040b7816e058207fc973136610e406e889a81e3188414a4057914a05844b983570a7a1c22011c02300ae09f4089826d0ec633dc078826b16d103c601180ff15b203c469588b500ae09f43148f29285634a46978715120a566480b8cb302fe03240018199037207fa089c02301e234ac02b827d04d65aa45b4870319ed03fe01180571a5e22d40788d2b027a28440e68d290a121674327827d29b632cc216826b2d521e8c5b48cf711fa18a4a4987d1243e090406491b525e6208c0228141001a002c98e87b702760dac6a891df08bd03c601188b501e2015c13e8d2f0e2a19ec48281cd202e23cc6598ad9054a032489b8003285216946238cd7088651fca8240f1804603c4694402ba2c200aa078c023116a015c13e80e78d2a180c21687a30b6623e447e88970fa2170c120846d2291024e7c7874b1f2d015e011809300ae5cb445a40d791ce253a049c023116a015c2ce8391196608c498d85b1056a311c56c861916d228440498615019a335c08783092b9e41d2066c5090b3a1d1498e838d0aea04dc98a4093804622d402b859d072232cc6978231263616c4284861916d2194c695848d0c42593447c88970b8611b48da80c901ce247c3078cd680af008c697802300ae22d2045c3e32ce501a6396858e80af19440118d2900ae335c0349463196610cc04580ff188d022e011805719ae34a403494631966161c04598150fd901a6011805719ae34a40458ad9281632cc396842b239623ec2d28837019a50da02bc023011601a456c940b0e5a16943a28fd71fea1d2c37f805680d308c404580231a52467c623813d0c32006c0498131086619448978249019203dc0348137050e0c6c0bb8cf701e21932034c651046201a40458023233e311c09e86190036024c89780d70c0619c440182f72f3255cc64240d7804634a42c380d70cda54ac7eb40d79f220bdc7f04093804634a42c3813d19661cb406b842b239641e447988fb11c21ccc89b87f1110e0fec905814b028e207c01c810b0a0218ec2bc857504aa5e2c0fc8fe08117008c38a8d2880d3510c32886730c0608c40118a1115b219d43da87b30c321d142b3855f0eea006c66b8ef10c9a311c2d885e7021e41d401c402380d2022cb6d80230126370447f8865238e14a461140938126022cb6d802300b9033606493611ef2025a049c0930842044c21d845710ba09f449d80cc8227024c13e808b2db6008c066828d1845024e066972d011755bc01180cd01162d2430c827d0126308c14681ba8127008c0458b49089e453ca4982a68117008c06680690486308c91c885d227a3704670898d056a09f2034c0232ade339a011c023019a01a4147802280d316740494023811610f408982910046203413e4023819a044c011808b087a107430c82bd007201a4136957b29ed01a6045980f00d10af6011853101250a460118113011610f4b2283d08127022c21e81132c8a0f44a7e81dc8047022c21e81130522008cb2281dc80470af4066808b087a044c327802327ee59145bb4023819a0b4c1e48023012501a6066808b049e01a45bb42d39e9e022a15ec1bd01150a46045843d3056044a147c5a50199022e089919f18ae022c066829104fa1f1cb228c51087216ac01182bd051e2c6a148c0cd052223fc432845907aa0f840c18c308523472c4a78c51022e30c2045c113019a467c62b8a8d01160b4a089c291233e044c13e8243019a04f430c82d3b0462c6a089d19f0226300c089919f019a0a4462b968918a22644ada4291a33e03341488243151a502c609429184fa107c8cf82d310ba0a44b4d8a8c8523467c148942918250a4613e80cd28520a4466042d384fa0b4c170942919810b86169919f285203341488c1285a7) (ReplayFast.packedGroup 6 0xa6c70c429f87de1bfc72b4187923207bc7b0829f0752023453982bd0756061caeb83f2875324641d483ab83860fca0c3c18706a90af600182bc87533ad414f8e18864f4404875976d1ea10a7e75a8087075238740f7829f064e19b41d48eb51c4d0c9e1d48eb5275a3d840f7829f0b4a29cc1f983ab0ac6159419387471c410eae75a8e1b060e385a1d4c1ef053e02342d28a7283f307e474343a5a2260b8c882439d873a436c882831b1d090e761ce90d3062239a21cec2a1004639fa1abce1d06ae386a008c39d0e5e193c381801b0dfe0e9423f8f791d6a5cbc35d801107520a621d2c39d0e5e1bfc133439d8e5e19a4333839d1fba0c4c1d1c6ff1fe50e867ee831b1c4d0e7639786690cce193c7e18fdd010e3ad47f982e31c4d0e0e9d68eb502d50dee1f0963484cf0dec335838304cd0e6e7528e9f06763a9a1bfc37f07363ee41768fc887370c4c17e8fb28733548c01e95b6872f0f941a5896508060b2a1c9c08d040d0e4619d82ef21f10e3e2188e3086ff3f147da82f11fa9026604c827dab725b6c02b409980360264284844f0466193c98d827d1de245bc1bf828281330264327850904661c84957438b96320e2cab78b1287172c6401c931d0eea2c3c1ef902084d701dc135437f8c66193c23c85bf236a1544342873a86fb2dc4a8f83df1661068e161844522c6068a1bcd47525e6478c0b542d185a2108c93d4361a362119a14ec28726360e342de829c86bf3a2c19d8e6886af0cec70a434f9d0a3a2c1838e74869b00547d287910f1e3f7a182c66d1d150a6e7ea833d1f6909a6134829a85f739cc1768e7c8537385470e82f11c2d09be9a8826e85230a540278764851338242ec8e1684d309a47dc82f31f9109a6186833d1f65000600082690fb509f634a801a84df49a41db4269911e0d22133cfb906fa3f7a131c2632ade328a131d19f182a10f444d83df18cd07de7d58e2103ee3cf212bc1870bb508ae36e856f093e0896bb18162842316949ad93fa840334540d78c4e83f339e42928dfa83eb3ae40d685472329062e146808f0ffd02ee2d084950e0d009632d843d045a10849b385db00ce16cc30488f311fa062c2f1913704d21f44a7a8257296a02ec012851d0fc100ae222802a80c3169431688892ee900f601e820100c20f9433c821103f2000c4e4872d0f7207d41ef90b880c308440fc8003052223fc43280612db6006c112841d1386528404587f4844b08440fc8003109e0184b6d87150d2e2152108c00303f2272439682108403080411296db11ad089610082252db60f12112c00303f2080403096db05f626fca59420183f2000c39689c9040208463f280610f721bbc89187e72239080600181f9049e0ffc11541f983f20c2c14741f9adb607e495a89a683f3090c0fc4151843e08841de815083f3253436841e983860b3c3aa41b7885a10ac1aa41b58b4245d2084d2af02123d2c77882a51db50406314828a81c30b3c1e840b98e5a1db40fd911480cb0d5c05c81b500ca087410b815b1e0a3f7c0ad85c11fde5e347dc40b983d2084410e8379015206d40328211043a00e405c801504c64abc10083e50efe1e345ff8c3b028a311205cc211255e029c0f48211043a085c05c84d909a609c433b80310f520d7c2ba828703f102e69a382250152019407081e9043a02e4a9d966907ce1a7439381b730221ea43d5810108224d2c8cb8f98844b08dc11a8376820310bc20b95172a1e0a3c0808398836f041413740b983d2087405c81b50d1d02e61f280a90072084410e925f017106d60f48211043a1bfc05484df09e200c42fd803904fa4bbc05ccfe505363cfa032c22500ca07a410e86951d6901961bf822501c207a410e80b9052a019403893871bc21a5413881010ae902e611286fe80cb0dfc11280e103d2084410e829500e249a424f868100ca028c2d2838506c204741458289069a0c12032c2950772005401c82630706159403285d706763cc2032c071015e00a41dc801524d23cdc7738f7d069e3a940da81b70172099c3e28064852b0a547e48fdf05de3ee21bfc2250dfe07a410e86951d6a0dec0f48225043a1a5475a86ff07163f7c7dc82ef05423f241bf8fd4871707a4112821d0d2a3ad414a837f07070e0c189833b1fa50e0e7db82e11f690dfe10b821d1ad207a410887710cd615742b1955103f30a3c0fc437d85423f521bdcfe91f860cec7f94295852a0c1c19d8fb2852b3f1c1788fb684c73f7c2eb8f38844b02a41bd803901c207a410e869d04c60f441128a790a5229d2112c2430d3a093c56d867b11e623e489b8897044a0f947c18ac084c7090c1de821d03d20384054837b0072098c34e837d2d120a5474b83e51a290df674b8d0f2d520f9467c42638cb60df4bba85a10cee190c131810b0aea4d343d4874509be0a3c8f4437d8d3a2f745f185870b4218247e9437b83d2084410e83798dea5dd21bac587115d0766bba85a103b10dce1b9837521a20bbc881437585f20bb486c4373a1ea431c15090ec86c74e1c1b14367a1be0a848884363823e25aa1b0c09d015216941c280312e1e228c08f875e86bf5c3c9ab83e682b70b4c1678c0a81c307a430c82170ca209242029361043a056c06f803101c10d5e10892ae869f49a477288c4869b16bc43d82e1054242020f4d5b903d2015a04ac4a10129)) (q (ReplayFast.packedGroup 6 0x17b47e44009802200341f1803d0c4e1bfc0068011011e0d1c099800903de3fcc3348037025e1ff40a7829f00be127405f414f801a07bc01e815903fe0a8a097c6ff001a023c1a381330c06000c70e8fd51d6a070c0978927196900de01e86270dfe00441a3800d011e00dc0a781591abe1dcc27686ce806f00f40958773236a4bcc4ce4009807a189c37f8011068e0034047830b0c0607bc001813d07ba04cc01b815108b2387442f815302b207fc9dd964b10023ba47538f691e0a081c132800882a300340f78117130a0a7c435930e806f003400883dd007a189c37f8347011e0c2c301813d08b23874430885f02a6056475a883310023ba47538fb905760824103803704ca2442099c03d02be0c12008c03d0c4e1bfc16780110cda3fca008c011007a189c16786ff0266442a008c03d0c4e0b3c05c86ff001a07bc2bd8133216e0fb41f780110ce904ce195803c81b32eac06c8c0a823b32ec6468be302de10a40c540d9887a3a42063cfb906360a6a05fc651049502e600683e1077a01440f7828f005e065c644844506961e24aef95d880c30f84006405180a20034b6d8003017201845c781b704ad018605c80bf00a2108400696db00c2022c5c240bf801a07bc09940b9801a603c0288003036e00342e680b9084a022c5d040b980a2000c0db8257001901864c6800c80a302e406380510bfa2612028c061025a02fc006805112c21c5c32d822d007a18540018cf90e5a53ac47988f911f6225c3e781e90b5a1db4296910c818f018416880bf80a2018400680030172603c652405180c2014406c96db001a108405c808b17f902e6305800c80a30144030c061007a160c0bf961122d5018608b96db000609b401e858302fe045c00685b70755014600696db0006313c60890ab185d005e6448ba1122a31ca006c00d129a0a3a006c03d0036003406380170b4a014408e8003017205640e6804b020e007403081d32831018608e8051017205640019271039a012c147844500c2041c05f823700c610d48e6971324ee0a2c00182a9009902e6147812b02c602a41e080b880c305641df405180c21bfa00bc301002d01365d08c73191231944148c86802f006c063800d002e00f431480510516085410781cf02b618b400186ff02a2017c02692692eb2063434082851c51054601e862d02a1005e00d800d018e056c01e862d002e1bfc02f87fd02a311fc7b086bb007a18a414583ab1fed01ee03d82ed05fe39a203dce750636432203cc07b21da39f417990d0802f00f431686ff007a01e432882310c5a18a4934815104364d84124814f0806101c4cb86e1093e005ca23864d0ad20cdc1474151807a01e4328800306a618b431486c124d2056c1154079807a18b431486c124d2056c001828b02a201e424f86810dc21dbc14283b704360134154818c82b7019404e821302b6060c22482ca830705642088351284a228a0adc15902b60d44b3288a282b700f4316862902a6084c03281d51d6e4962063c00d007a006c001834b07ca056c0af80a9013a031c314821304323ad41cb81d502471bfc1bf40c7813a057c0ac8153007a000c0188271018e228c43f8122818f0f941a580c7073e10342038741041658da0adc01b001a00f40c181ed07ca00f411381cf03d621fc0e9815b0b5a5cbc1b182258dfe03720adc3e5007a089c0e781eb10fe09c431c83e5044e07ac0cd81d300c2056a0f6c01b001a0f9401e862d0c525cbc1a586ff051e09a40eac44524d2515492c415ba4d2000c0a8849f03da1b8408f895d076d054603b822480f3000c01e92630b4a0e42028c20f0a5e4d82006c3c5003601e4006803d0c5218b430196db000605441d5815b0e3e014405b85b30bc501463d3805118d1056e00d800d00f20f140a883ab2db60e540ea41518436087401e8629042a18b4301815b00060f340db815105a6343c2ef9525113d0b4e2d980b70d95054664482d302a10f361de843d2965056e10d821d007a085431696db02b605421e2c079007a060c1f3400d878a0032029c053079a0c1c1868e82879b39c417290f2801b01e401e801b079a169400640539d0e443c18490f8801b5b6c032800d0902014a1e6c01b00c300f4030828e801b00340058993044221fc1f343cb893e1b843d84391801604940f642fb9c4e3f0c1798fd082e705cc86b82e521b905ce19e8023221d0476a24803c817300f408e838480f3006c1e280790152057c14786ff1d6a0dfc1dc931c80f3006c1e2803d00f218b40b986ff2db600f405c85a500bd05ce01e85a5051e006c03c81731baa0a3c00d803d078a01e4316800305f604aca2181ec85f7006c1e28079051e00f431692690dfe5b6c05c80030cd204ac0f6818306a608ae71481fb0e5a1db48718e8d063644320f6c16304565da20b9c03d0c5a087cbb693170dba135a05cc4811ef226c203dc07b218e0bfc733407b86360bea03cc01b044e0f14b6d81eb02e607b403c807b079600f4001865103060d4c1e686ff0ffa38a4396876d03f602e41c890e2879b00f4328890e879700f411396db03d605cc0f68073000624e42d28162878f036464e43c5803600f42d283c1851e00f444493f6877f089c0f581cd02e6537a1d8c3dd03150ebe1868e188603169401e423b84760d5438c83008757000c1d4c50d19761c5c38f81dc857b) (q (ReplayFast.packedGroup 6 0x99a06fc0df06f9062e1118065044104e609c907f067a392a09cc2e50676391206fc39901be006c2d5800301260e6409c80df003616ac0018146830f0c4488741398732006c2d5864f000604e4979947502d60e642d580451b9e0ed4092942b003213a40c841398732006c2a6818b0346061c03881390321068e1cc801b01be153400185ab0345062e1cc801b01be15340ce80030b56062c0d1d2c700bd067634a8398827b000c09e8f5d1f1e3e2c70887d31ee9065e0c88071030d00ee1cc8509027200ea0c8c3990d2a06148da8187029a4e1c9c5403b873216ac327803b232a155c08b9422831f0e642d5800301e605ac4c2864f28ea1a542d48184831b13a40c5c4dd030f0e643279475029a0ed20c2c3990b56193c00186eb076a05341bc40df8732006c06f81870b56000c0b591530732006c8da80df8732006c2d5864f0ce206141cc8003003616ac0b4864f024a04e419082350c66139c26d8551071a1ab406f4187873250ac00d41858732006c06d942a83070e642ce8773064a0e320c0d1f1073105be2d28398819f033c1cc4165a8260e620b1cc490e2a313a0b0c6750731057e364839882b7272c1cc4159873210cca094049873210cc3288049049104be04b812f0069037627d80dc81ef1fbc1cc40498732012407b912e80930e64a058049046210cc0d14155835622aa0a9d1fb1b2a0b9a0a8c0031f39045e0018045022d053e2219824818b031405e91988273193c0f941338d6e48ca097c1c3012e0f42094d10921a20cec8814127849a1cba028cf1700a10476172802321c1015e1af8e84806b2b6c55083df006a3d3c547403595b6015c01a8ad1229e006c0938ac50786047453c4127806a2b448a7801b255e077c3058038806b113c01a801b292604e401c40358872067453c8439070e015c30c803511350476b438ac5069608cc114844907a225dc556916303b62aec9a5843b047104261198108822f012c0b5411380ae00940428aab0226296c30c835508421e8cb5488ff154e219438186871551044e5558025010a10841f087a311fe2194bf2853d29422aa455388cd15050096555805702262a0cc078a5b0c3200941aa411382262a9c08b842100ae0f0c1aa825714b5045e8a781391551044e02b81130c32182c52d411390620d5207fc44129fd03ae1a882ca801b000c0b580eb02d208842488077001903e605b863c81bf0dac001843f230a03d48a08479263605942de81b881b322cc24340cf83b25b3c407406180c2033c08b9522819f0b7c030c2b500c2033c0c2865107ee06449b0824901d6037c17581be819f0184adc812900ad018613e83c300361db41f781971f5900f601e8060818f000c0aa814d017f15540b040b9800605aa04dc09b017243e4176910681730c4c17890ea8137437486282fd219d025e198833903b9023e0018f8e80a3025c028408b88064f82044c28d1c35018603090ce80d34e043194061a1d60bcc73d405184c632d201ec03d05da0bfc732403da18a0c6c7384037869650a42178003089236540b581671c6256bc0358037050209fc0028279248209d41b5938d0b7a218a01bc003060610bc6ca8e31058a05ac0b3806b2852502c224803710e2165c0ca86b710fe010400d80b100261f2435388bd007a5b3c00191fb01260f1c0ae403d800605ac0b3806b016200f43348f9c807b49ac3d4800323f6024c0dd40378006193c2d58379285500461bf866d0529003627b80630d62044a004c00d2db60022006d6db0ca24e3c001800d0b565bec0798985022e50ac20c816b02fe180c10c8081002220bc01b8c1701fe2cfa01bc82f0e2e00dc07f809b16b500de04d8c34802332dc67d82d9191100360068651271e03e4034400d817e210400185a526d223dc31940098ca24e3c0018cc7001204b408b81dd0e5a1c7c7ca40099a722664630400380a2000c0048011196e10ac0068d3901163222008c0112db601440048003182e10740068c610116301a008c43d00c2226a004c009007a0e1401e85a511120a3a004c03d0b4a003401b8011001200f4313800d2db6000c0448117023a036421083b104862e62044c01109aa002400681ef03420fcc00681ef07de3bea008c00d002200de1f180b88023000c396801080530af40148e1506263872008c037002208c400681ef011210c41f695d91c620c641474089806e00340f783ee80530b8c06340118052004404b80c90006022422c885d100e44f4b9c91cb06a90226004803d0c4e0034001811c805300240ee40118012077401e862708fe3d8409393851ef20d643fe86810d3e120401493ad1d6a021c004800d000604bc0088f650266023c04481f104f620748dc88c7029e1f0476780cf220d053e3018327019e3a542f68eca819f099416b8355019e06043dd41339d6a3862008c03d0c4e003400882e305fa04cc2f68df50a4a05c2099cdf90a4a39c2008c03d0c4e003400881f8825f00f43138f011e0a0b8c6ff4127807a189c3fe847f0d763de475a8087001a061c0938f0505c6388a093c1871ef23c0201bc009007a189c0068037010e3ad47bc8f61275a077409381331caa382c186812e82670b8c6fb85251cb100de00481dd007a189c0998e13006e3e8a099c1591f463e7c2918e9c825f17b4856400980120a3a01bc31b1f3d00467ea818f05fe) (ReplayFast.packedGroup 6 0xb8473d8e8d042f077c33e41cb83be4c5c7bc825482e308bc2f682171ef205c40e54217845e17946d5830082e705cc1128217045f1b046d5820a842f085c17185ed045e05f47eb422f9ef205c2112c173042e0b8c172910103be3de44c7421785ca0b8c10b910103be19f488a42179b56072c10b82218bca0c0210bcdab0396082e0c0830100964bdc3428681105616fa0e5c01b03f21b020bec1cf04e905ce373817305c6433c0e790e4827f13a475a413d80e2064203ac16f000601d48454139a70a1acc02f4129a1f60b8c73a411d87de22f41f640cf819e05bc00182c50705033e37f80ce814f0d5c053833d05ca3eda02bc057023a444c19e90da82473f4409182f1061a39a2091ce8b05e6438208cc08111920b8c08c40c18a420c4c84d4007839e048c2bb800302d201c42ba8167018200fc0138007004604a40838139003607e410c8213093e05f4b8788270d021014a194139839e15dc001816900e2059c01f81ef016104a60e78003024615dc0b4807126a24c3c09e4123839e048c37f837f039e049608b84808247070c00181231b2a4d72091c1290246047c09281c3039e000c0118649262a09ac06886810272003c241813d020e031c0b5413d83865a0412441398386192409281ca825304940e181cf0252191c324817700fe15c2094cf790386073c00180230272053409441399ef2047c09280b9008e009c11a935d0271048e092812282731bfc02f41238046073c09c812309021bfc0e78003004601640ee80b7027a3ed41718e14827b000c84041398006053418193ab02531bfc05f41238006003c3a941218426193494f817b26f2048426540f78552005a070ca85037a2ada011cf61004501d684282f120f9008e03a8023039e048a03ac1ab0e5a01d409780230386073c6d180d12fba1c9c35a8fd881a301dc11740758dfe122401181c3039e1c3c0018d9501c250a40b38169007e0b5405093510bca193427687b701a210dc03a802f01265854a598cde81c304941174023a98e37347b081290046006c7b0828d01ee03847ef833d1c350386070855d1ec204e41928dcd00e24c5414c41399b3a369c19d8da881c33d8414a40239ec2008c0e6813d01d2037603881ab093d033e1338220814f082c1ab402382de1cb401186ff019e073ca5d80dd0aca0bdc37f83570736029c105813f01c1008e37f80cf039e52ec09c9081212a008c72640cf82de1bfc0e780cf042e02cc0328dcd054a0d72067c217039e1afc37f829501660194244855d01420c941198413081e515406742178166019435f86ff039e088ca2e80710529082e7ef80231f7104f609e832a822b000c9ce811502d1033e0368993015d029e7708ee706763ba2050c1f90142029c1058031019e0d1426f85f925de3f32067c1f90142029c10581d50dfe099a050c20b03f201c405086ff0529029e0fc8065019e010411180a7042e17dc37f834c842f029c37f8065014e07e414840cf841607e40d180af09e2033a105c20b03f2068c0cd80651f41082e23a81f90346066c7e4879303f2068c0cd8045042e3c7c10585fb0062139494890f4842f07e40d1819b008a01940bf959f04fa0adc87a419b808a01c4a9b413d83360b8409e419b83360be415090c28337433417790e8827b0cac183833b217d04ce7c7813d1f1614847ca40198dfe125400c40518606014200cc1f9006217e400c86b1259d00660fc8019033659ac0328132833707e401885f903b63ca407482cd0dfe0ddc27b401983f2066c01885fb04160064099c4f7044900663588018825304a41b382e106264362074c2390372055411c8133067e07e40e68217041603a499481f911e90d160fc80ce826708e40dc8155026607e41a2806526520d32099c34500ca07e41118239037204cc0aa834709ea0dca1a3c5f706b90d160fc823903720d147b096ad068a08e435b81b91ec207e401884d1259e17e21a2c1f9047206e40e686ad0356572c37b433f809e46f205ec96d017a05a219cc00306890cae19590cb21820bf486a432b8656439c17890fe86570bb418990f0818b03141cc4327867e0e6218fc31f07310c964b18398806f00dc1cc400980120e6205dc0bb07310046008839884cf099c1cc410182020e620fac1f5073108461088398853b0a741cc41b5836a0e62066c0cd0731039e0738398863318641cc430b8c0e0e620d6c1ad07310c169248398838307041cc40cb81960e62180d31b0731096612c839882eb05d41cc40e981d20e6200cc01907310bae2c48398806300c41cc42dfa8920e62138c27107310b66232839885af4fe41cc42d387860e62168c96b07310b2e2c18398858b50ac1cc42a7854e0e6215ed1ed07310aee4dd8398856b1a9c1cc42a38ffa0e62041c08307310a7e3fd83988537208c1cc4285871a0e62140c3b5073109f634e839884f7492c1cc4279a3de0e6213aca33073109a6bba839884cb4e2c1cc424d90820e6211cd3f7073108ae9e0839884534d841cc4227a6d20e62110c3850731083e935839883ff46d41cc41f98c520e620f9c627073107b6316839883d7169c1cc41e98b420e620efc59d0731076e33b839883b319cc1cc41d58ce20e620e9c66f0731073e3368398838719a41cc41bf8cce0e620ddc651073106e63278398834718141cc942b0152000c0b786710706)))) (q (q (ReplayFast.packedGroup 6 0xc0d1816f02d2042c00580c0809b001c067816f007709c4018869103b5006600381a3000605bc06780bd02d225b41c48073007604d418580e9038e032c00c865f04e6045c3b680750752013203ac76d000e05cc1de80cf000625b4064807508c608ec7fb4075800e09b4026d11521c61704793403b800e05bc138803b23a24be4a58403b800e05cc01d83e5049a033c001896d034605bc0b4838903aa06e40688155132624e483382030d66538a01dc0070346000c0b9823f019e25b41f396970a5e0dbc4b7828b065e0132005c16f0006424446d90a8800f07b437f800b000e07e42b181cf00e9001e00581cf000e07b403d8e26801700ec0f6800703f2003c01486c10016368c1718d54807707b400381f91faa00ec0978da9001e002c014409d84ea1ea414240078426001a03ad50b039e06fc2ae856300e901ee7f9830d1fa101d63d881030f0d001e00381ed03f201ec03a813f008a1bacad6828080eb07b4032801100e207b40fc800700ca0874057803f03fe04bc0cb400780ca068c054809d03f2064403a9387000d01d603280a903461bfc03a801080cb467403281a3007605bc7ee4065826e06e495780a1018e076c03285632bfa06d40bb406581424abc09b80c703b6019411181e928ba5804038960e818f06e40f681bf027e031a09bc0a103b2083c0b095fd034e1ec4a8593512a7604da0d3c563034d04de8f181ed026d02860fc80a105ae122438041a7834e04da063c1850dfe58041bf82d50dba031a0d3c1df027d065e0e78fa3273a0ee43df8fd4830b1bfc01441779d6a0a520bac6852ce905ce0018175019d0026004803882cb05dcba3922d008e07fa0a0c0031f11013e0dd823102de0894027816510fa091cbe3826080830964020977f2f0a097209ec5e903c904a65c28c05120a2fe208ac1072ec6470a06fc90714e903460f681a301bd028e0828047000602f4083400f801e045203fc6ff05020a140078fd5075e4692007c0a305fe0b8c7e4400b8372082c2a4942301a2003c005807e822b3f141d78fd4820339a417190e081e736e411240ef838a34940d78c60809f012c027822881bb06ec15180dd0451038e0dc816081bb012c29c92f71b7e1a1483440d18a6e3d82063d35b02c1028e70e82fd1c2d026e051812901360bfc74540a3a21643bc1868e7e81370bf4094407982de000c0b4816700a301c4499403d8aaa014201dc1ed0dfe00f403c81f903da05bc001809b013a086405180c7270a0e0c948942323c626141c0868100764b5c71c812d190632741b28baa818f07b40fc809b01ba031c0f681f90136027407180d1270e001c10840e383f207b40cb40dd82de03740d582d506fd03760b7813d06fd026e0b781ed03f2000c05c81690136017c03b9387093e1b843d887b7000e103c07a83230471026e0f681f900f200f40b7800302d2045ca1180dd01361a04aa38e37033103760b7811725ed03460b7837e807b07b437f807903da05bc001803d270a0e0c08b9291284601d405c81690136032407980e306de040410f974f2e1621fa03ac1ed030900f603c807503f207b40b7803d042609bc1bf403d83f207b40b78003017205a402f926900ee414c24f86e1076e0dbc4b781ab03f600f203cc00303da05bc03c8383043a05a40fc86ff00be01dc2b78007079501e60b7821d017203bc07a81ed01a24e14a25807881a305bc10e80b901ea06e4001816903da03749558d950dfe017c19180d081bb05bc10e80b901de086c4c280c903da01e49cc809b01ba04060fc828b05b204b448a8d3881bb07b40b7821d01721cac10d8985000605a408580c9042a0ef40fc83e520c6097c16c80c108c60cca060cd151a72069c627407982de0c7a03ac1ed03f201d403c831305da3f2403dc1ed0dfd01e6236816f000604540a0831f270e016406081dc80eb07b4189831b02de07e4001807b00ea0454726407582de01ec0f6846d00f201ec0b78075017203d494d407b80ea07b423681f9032d01d60f6802306260c6c23681f902de01d4745811500f501d60f6802303f201d406e831305da43ea03ac1ed298d00ee05a807500761bfc04dc03d0e9a05bc00180591c9a0bfc9639086807701d40b78003049201640b4856f00be02d49c2816f0006092402c8075007607e405c816907060324079832d0202392400b403b82de000c05a863300760e0a03ac22f00ea36ac05a816f0006092404d817300b1092605a86fe80eb01d4117c0b5030b3ad401d818483e300ec3194075816a05bc00186ff00b201d43a69081075a375c17681c303e2421a03ac0b50dfe01d20f8c07109da4e1a03ac16f0006016403a8dd302e701c49c383ad038613b205ac00303da0fbc05a8f8882e33cb40f88ef881bf000c15d405383da037a01ec053045e05c40b9803c845f014c0b8822f1ce239ec17e8e86845f08bc17182ff21f108be883830d21d5014e0b88e1f0dfe014c0e7911d061a43f2112c1bf1ef2013c2a0853327421934342818702ee07e42df4187809e05dc478974682e305c437f8e1f067a3faa0c0c1b903be50d20b8cdab02e2089411781df03020c7c02582392732061a11cc1df063e14240dc937d041508be0b8822f0cfa021c88d422f82e21bfc86e4187830e441a112c1711cca3a1c0b9c6b108fe1ac4242818082e305cc73281711d06) (q (ReplayFast.packedGroup 6 0x1d247d4401d82de001400b805302aa000c0b4812b0f921124b0586b30d6204ca008c03b000605bc002816902561f2400b816b00b6002c029801b002223dcb6d81e71d9a495c0f28115089205e4b0586af0d664c2401883ef2e2d005e001816f000a05a4095816b0076016c0058053002223dcb6d87c9002e079c76681e5022a112411a817900f200840019742802f00ec001816f000a05a409587c900b6002c00b8449003a04743d4974302de000c0498198803b000c0b7816902561f240058053003638dcb9080ec802f002c00b400580160014224801787da0072002c017007600a4008816f02561f2408f809f029a00140058053000600f41f683ef023a00dc3d4872d00b201c40cc93ab23f500f6008800311ee03ac00e4017805200440b7814d00a6000c27984df09d605540ba8305002e0daa014c005001600a43a287ad0f52489408e83b7003b002c0178140800b004401d816f00b6002c029800311ee5b6c0f3925703ca11241a8801d046a00140b3802912521d143d4922500f20ecc1f782e726124be40a9802182de00ec00181470331001601d800b0022000c47b96db03ca08d40f3844924ae029402d8053003605340c9803d038613cc27481210a1e15b4002956b00e21ae4974872d1b9a38e401080ec807b004401d96db0016079c2248193029a000c47b81e5046a0d4492b80a500b6014c00d803d008a137c2b7956b00be01c439681fd032a0ab4076407182de000c05f403d802200ecb6d800b03ce11240c9814d0256000c47b81e5046a0d440b78053060a1ea41d983bd07de00dc3968925201201c4275803c80e300ec02d81b72db6002c0f384490326042c00181a900a6006c8fd812900e2057201dc01102de07cc01d406980a6004400581a1016a095202dc011000623dc0b781bb044e092c05a40538006063c008816f001601a40b2827d0106014c47b81b906f20c840bd805a80d3000c0344083831a004203cc16d26a501a66ca830080cb05bc047405380a60042014c00302de05a4008840905a1004637f80cf005205440e1802700ca002c00880790bca36149ae402982de00a4032c06502de0492032c0cf001607c202fc5f725cd015e0a8805700ca02cc02bc057000e017c04183a300ae017c0df80070c061b9c04381231ac601a2043c33d053d020e079808302fa006a041c6231e85017e02b805f0dce026c71380070dce0cf417190d31bce021c0038082810f0884319405f80be3a2c0718087074239a202fcfdd00be022c18d8fc28117038c043405f8636015c003810100be020e00d8f790231017e02b80070c6637c4110809a80af015c1ce805f0106022c88583111d15022e17282e11cfd020e1ce805f074a3a1202fc1d30372021a02bc6ff00ae020c889805f1d0a0c340e590f681071bfc041808b069e0b9418490fa8117072c02b40838dfe015c02fc217058d013e0038041009e001c02081cf000e1bfc27081e1255e0b4c02f80dd03ae4712027c15f009e06ec118938105f501f66d08da905fa368a03dc17f059501c6a50843d2b05016e0b88e10809b3f7c7f1874b1fa5012e4349676807f03bc7974027800e18ca00cc02700324b540ef81b9007e133c0ea403f801a009c00c804d03be14240dc81d5007e18cc9c28d5726f900fe03880448033009c0ef81b923ce0064038803f009613740ea404b8162002c05740198096013400c89548097077c0dc8181004e1b5c35686fd03a9009e142800d004e0604086807a804f003414081df033a01f40258d710172009c0c18342804f0a04006819d00fa09d40ef804b050a2084013804d0a1238dc7158ebb03ea0ba43d69008809706744108281001a01f402681df0a12012c00182eb03ea38aa025c027033a077c0dc93410096016c140829d001a01f402683432e85016e140800d033a01f402681df037211dc09c863300b60d0c715407d83be06e404881312681009e0ef81b90502055c3879341046a08dc0c0804b004e0754035804d1aaa364403f8d61055e139c23b8eb31f2501ee14081df0372479c048805e80eb07fc267829a809b01d40268d6500fa4b3498e404d80ea013496a804d00ea1b940c086ad0dfa0672026c08b00f601d403e81df0372013402291e7007e02840558083015d02860ef81b900ea01f402291e7007e002c0ce84dd016101160cd84d3008a002c058408b80ea4fcc00c404d809a3d7415882b31c9901ee03a8d6500fa077c95d831d25c901360268f5c80eb0a041968284809b5a4c7214047851a0e4a018c1a10bde3c2200cc1810a8e07fa00bc6b300790036003819c8017001c0d1816f000605a4067896d0016018c0e6954f05be032405e803103aa06e49d59243001a005c0e48739051603da00bc00702de07540dc800d07ce05ca006c007019e000c4b681a302de05a40058063039a553c16f80bd020e490c9d58d710489002e00381a3000605bc06780bd02d225b400c818b008e002c43f807704f6080a005c007019e000c4b680190316011c08d804d02fe05bc0d1800d01920a2c005870f0f3e23f43e8823d178a149c5ef400b800e00640c5816f0346033c006800312da011c0d282350062002c18080a280170134003816f0346033c00c800d051605cc0c59349000625b402380c902d203d4045876d040615bc3db800b074e0cbc00b400b800e) (ReplayFast.packedGroup 6 0x8b4127964d0f46461c3cf8cbb083204b4387806303ba013c03e8021003e0214004865b009216cc4098851112a5892042c49503e61e242fc936d011217fa010c097004101f63cf964d19761c3c03181dd0e361c443d183f107ea28841278cb1040200cc3ba877d0ef24c7441c8cdf11a601cc39a80ff102e20f418a404980ea603ca7b8253010e34540858cdf0e8a01241328cbb2396077203ad80f11e644dca7b920b04a6021c68a83fb0216337c3a2804904ca32ec03e81dc80a31bfc011c2cf01563f52007c00f048657cc00d803b285e0282007c08d03be093c006819d014a01d437f800f0502008c140819d03be061404a80a90a9a0b3c0288238801f026c2b7800e80eb067428481df050a0994042809d00e902963a2931d050a099437085eb2eed028e07d847903fd023615a80e70071012e160850700960b6a028cd55011a0df2011c0a50045011e21780a2802b08c41858014804701440ff400180460002020c0470001000e0018040812f025c00040af80060e2a056c375000102ae19880008153050c000408d811a000201cc0030071029600180ac8147000ca6640a19bda000204fd5bd00010276001971a8137000caff40959bfa0002048cedd0001023e15f800081175a2400040898006476a043d58f000102160018de4810753cc000407fa9b6000203ec8e1000101ee001853480f305240004073821e0002035c0d5000101a62c3800080ab052c000405380060d02008c00100222f02027c57b03d2008201ac00b2aaa2ce2010c4ef004100b6041822880530004001808d0166389c70c81cf011100961188061002b00540ce40018006000419a860900490006001802907a2000401a802d14ea19ec47d888711f2225c0278003005200b40298ac1004a000c01483d1000200d453a81e30cf5014e001802900aa298c1e88001006a00b453a867b11f21f340018007000200d41e880290e2a2a74377815700d22b34224834b00a642540aa909680d3000ca1e83d080ab000c01483d1000200d40168a750cf623ec44388f9112e013c00182b500f20212016c003000200d401483d10e2a06ec18c801b005a1e7c47c88fb112e221c02782bd010a5b0c8b5807b1581013e0018001006a0f4438a812f01f100b630182690519008605b828d004100a600180010052006c1e8803530423702014c003005a453c014919f062d00a6001802d0052262c0428003005a453c1e88609028a2a6a016c00306320f440008035005a14a4537402d8006000401a83d10f8e044c6e088ff10ca56d451b91c7005a013c28b89991531013e00183d1000200d46e088ff10ca471c5428999156500b6001802d00562a5a016c003153500a61e480030842000401a942107a1009615a803880430a7c7da40178dce02ec167400180020672002c0030009000628481b90002009c00b8233253e4aba00bc0030002009c0ef800707a2005411b86ff00fa36a46d185eb093a0b8c189874d263a04ec00b8d751b390056001802703be142400381b906024df4a3d80cd2bfe0082000c00303be00940f98509000e021c045931d000215cc26781810e1e005434b838a802b55bc0274001800600940458015263a077c0dc816103e602142848019000e1454b68808f050a1eb401682ab0276493c0f2830108b603140618069059201fc274841724aa00a417a8001041a1764796402d83be0064043851500aa01cc03582c900520d2444887df012a00b4289408f80065c6c24c924f00e9022e00181b903be00940b081f3010a001c30180870eea1ea4972810b084257141bd838a804b001c04c86ab000607cc04285090372009422797ef05250096001919f00c2021c23c81ff0302032407d870f004a000c1f083690c6229c2043c00300322a72019c3cf0065020e001891c80ff19040c34079885a095a038c17b027901a60dc855880cb07ac7ff406383be579a02fc1f324f9016e3ae93a680b3000c18c405380064d2a027c00301c101162ed83f1289d00ce01980f0807f000c06980df0069008e0018be30e2a008c5e887030072011447f879e8047013c01f8be30e2a1454001844117c63a5c3cf803911e644dc011403f80062f8c38a8515007d013e0018b8f131600e48a78bd117c6001c0274045800e206c0228b8f229e2f44027c7150efe182400a8fe526523f82022c0030e2a1454a7b958f17a22ee4015803f820a1cb40cf8ea88047001c381802303520744128810b021e2ee43a282c3089a4c741b0833680470ad402b86ff059e008c7f5403d83d25ab201dc003006a0a9c5ee842d26ce23f43e8824101920774a6d8cb52d5233e4217959902fe001c64386ef00763f7c7f797c51b9a3ee49d594cc807710bc00387e70572582c12d840b01b100de00382cf066a00c67ef83d31fc900a6014809d002900a600180290062355401c81df00c614240dc82890c9a00bc00e922680630a1436981df0a1200a4017819d09ce22ac0d6402f804e0672014c19d0043077c0f9807e803b1a4c342800702f614240ef857300e604f41418479035a35fc0ff401780060994140850903be06e42ab855325e60db40568d550b724c4a008c4210895002e38b8b38800b07cc027400382a205bc01d805b0016014c00d96db000600140b5801702aa0044034801d005e0fb401f92850b8a1d9c90881f700ca))) (q (ReplayFast.packedGroup 5 0x1419c800b052e024403b83290509003e218948b01c6001611881eb039e009c02b822b00f60702001c01100c20044001857b05a6089c0028039001e1cb48cf80531f2a182c65340038022000c0028039001e004c0dd82d302121db40e7872d0c16329c88640038022004c0ad801103de000c15180190dfe029a00cc005004d004e0308011abe6003c1aa80110ed657cc007835500260044310964d11f2225c00c806917ba0c2c01c85b30b8611b4b3781ff12422ee200cd5f306aa593447d87cf0e2e1d44add95f30c420d542a783cf17a2035c5e287172c9a23ec3e787510e661fc447c8897119a00e4b38807900aa042c132803e8027004405582cf0f950046af98be307c25504b26400f801e0f8400880130d560102009c8011e25004600981b901460d6a007c013064e1884007830b2be6007c5f1400f864e57cc5f18013007200443058019004e003a00ccbc5085e028c0724013b04657cc1938be317ba1c543cf88fb0f9e02b45d04011abe62f443bf81b30065003e167828d0061002e118838e8003093c00081bb04620164007800b002206c400c82690026008c1808071244e126400e401380b21cc4284806503621734118824f00260c0402d8f3e8027495c00984990501006600885cd00b2093c00c802502b200b2012c1b100470b2c3b68f3e803300440bf8044802306ec008400b801e00040dd800b00230af4004400b8486000402c8011001e006459c842b001608c400d83010b62145401a860900ce23e447d8897106e170c047846d03fe032402582dc803308c402c801b060216c4aab806301fa05fc38781ff08da09da007c00100b200a4012801a800300440078001006e008c0f48039301e00645ee80690e2a204200cc019174100de15a80010053008c008401f8dfe0b3c00f8ff2804702ac0f78028803f0b3c7ef81cf00450006008800f0002007c3a28037003617740174037856a00da017c1df00a1007e00780110002007c0f480390e8a4c741218b03000e182402692ef1fc9007e01c830f003e00bc00d401f859e001c01840018002006c00c8af88003090c5dc801f0072021c409913d001a2f7400096ab1789007e15a82cf001a00ec00086c701050046007801f06fa01645f1803d0072004402c8be3263a11843ba803d007201648108be2807b01645f1812700433e045ec401f801e007c0de8be2803f06f4310801f11e623e403a8801112e1f3401c8021086610c465d812d0222153c0c485990f86185c10487750b62017c19e4021a26e1884127801503ba00840f98049241a0804103879d01021b9c01e4049ad4a1e2466f827900e6053a00fc6210462) (q (ReplayFast.packedGroup 4 0xa3c7c84005800e000e0008003013100060018001000a2c6402c8b8f189e0024624842d01061bbc600400980060004002800d163100160018001000a016400d8015015d001600080051732108400480830dde2e12004c0030002001457b8007033a2e4a002c0010006001400d837d015e0ad4017400580020024005800d00fe022c37d82631866003c3a2931d089a00aca9d96690086458400283950e4e0a1c1e4827f20e20324023400f80160034045805c8017002401c80e70002077404f880710ba56d460540098002049c006800903ba31140358439079241c2004cf81000b00040458c3e8007608c00080050006312462781630f3e23ec3e780ad1801001600080032be600140048b8b0a7a2e3a004d8230002000c0028621185e313c30583db0312172c30b800908da005a002c001000657cc00580052a3e2e3a002d1310009002e0008005000657cc1f08204800b000400195f3000a0d545c7876b173100160ce8001291610c40018005001e0a5c165822b02fe002c036806f00220d2c19c972107760dc406d87a923f6024c60540118192000c31095f30022000400c400b800210c411580c9059605fc00195f30016004c00cc021189d004e310801180220024185801e8023000400180110a26499c608401187ea176a005c4312916) (ReplayFast.packedGroup 0 0x50002262c00140058002001401c919f0c12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34940 : (runProg 6 (evenMask 217) (s34940,get4 s34940 0) p34940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h42 h60 h62 h64 h80 h84 h96 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s34940 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,(R (R (R Z7486 u16 16) u58 58) u80 80),(R u1 Z3 1)⟩,⟨Z581,(R Z4470 u96 96),Z581,Z581⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5197 u84 84) u96 96),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2241 u111 111),Z6754,(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z141,Z3661,(R Z7646 u24 24),Z141⟩,⟨Z927,(R Z4768 u84 84),Z927,Z927⟩,⟨(R Z1760 u106 106),(R Z5358 u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2506 113),Z6863,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z295,Z3881,Z7798,Z295⟩,⟨Z1143,Z4909,Z1143,Z1143⟩,⟨Z1871,Z5611,Z1871,Z1871⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z7194 u16 16) u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z460,(R Z4147 u96 96),Z460,Z460⟩,⟨Z1357,(R Z5043 u120 120),Z1357,Z1357⟩,⟨Z2043,(R Z6186 u24 24),Z2043,Z2043⟩,⟨(R u127 Z3037 127),(R (R Z7418 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R (R Z7509 u24 24) u58 58),(R u65 Z30 65)⟩,⟨(R Z613 u80 80),(R (R Z4537 u96 96) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5224 u96 96),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u60 (R u42 Z2258 42) 60),(R (R Z6789 u16 16) u80 80),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩⟩,⟨⟨Z176,Z3719,(R Z7676 u24 24),Z176⟩,⟨(R Z986 u84 84),(R Z4790 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1818,(R Z5420 u96 96),Z1818,Z1818⟩,⟨(R u49 Z2523 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z331,Z4011,(R (R Z7841 u58 58) u64 64),Z331⟩,⟨Z1182,Z4932,Z1182,Z1182⟩,⟨Z1936,(R Z5676 u120 120),Z1936,Z1936⟩,⟨Z2757,Z7266,Z2757,Z2757⟩⟩,⟨⟨(R Z508 u106 106),Z4203,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1391,(R (R Z5077 u84 84) u96 96),Z1391,Z1391⟩,⟨(R u103 Z2061 103),(R (R Z6314 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R Z7435 u16 16) u80 80),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,Z7537,(R u65 Z63 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4603,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1565 29),Z5252,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2314 109),(R Z6817 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3769,Z7734,(R u65 Z227 65)⟩,⟨(R u29 Z1051 29),(R Z4827 u96 96),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1834,(R Z5469 u120 120),Z1834,Z1834⟩,⟨(R u49 Z2576 49),(R Z6956 u58 58),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z357,(R Z4058 u84 84),Z357,Z357⟩,⟨(R (R Z1251 u96 96) u120 120),(R Z4962 u120 120),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨Z1963,(R Z5757 u120 120),Z1963,Z1963⟩,⟨(R u127 Z2831 127),(R (R Z7305 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z538,(R Z4254 u84 84),Z538,Z538⟩,⟨Z1416,(R Z5111 u120 120),Z1416,Z1416⟩,⟨(R u42 Z2151 42),Z6378,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3320,(R (R Z7451 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3617,Z7579,(R u1 Z100 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4739,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5299 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6841,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z276,Z3854,(R Z7758 u64 64),Z276⟩,⟨Z1122,(R (R Z4855 u96 96) u120 120),Z1122,Z1122⟩,⟨Z1855,Z5542,Z1855,Z1855⟩,⟨(R u113 Z2615 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4103,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1321,(R Z4991 u96 96),Z1321,Z1321⟩,⟨(R u103 Z2007 103),(R Z6018 u58 58),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2933 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z558,Z4351,Z558,Z558⟩,⟨(R u60 Z1432 60),(R Z5143 u96 96),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2213,Z6546,Z2213,Z2213⟩,⟨Z3372,(R (R Z7469 u16 16) u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3454,Z7490,(R u1 Z18 1)⟩,⟨(R Z591 u16 16),Z4494,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5203 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 (R u42 Z2245 42) 60),(R (R Z6764 u16 16) u80 80),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩⟩,⟨⟨Z150,Z3677,(R Z7655 u24 24),Z150⟩,⟨(R Z933 u84 84),Z4772,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1765,(R (R Z5367 u84 84) u96 96),Z1765,Z1765⟩,⟨(R u113 Z2510 113),(R Z6871 u58 58),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z299,Z3980,(R Z7805 u58 58),Z299⟩,⟨Z1147,Z4915,Z1147,Z1147⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5639 u120 120),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2714 113),(R (R (R Z7199 u16 16) u58 58) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u42 Z475 42),Z4155,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1362,Z5059,Z1362,Z1362⟩,⟨Z2047,Z6237,Z2047,Z2047⟩,⟨(R u127 Z3044 127),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z7515,Z35⟩,⟨(R Z617 u80 80),Z4556,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1508 29),Z5230,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2275,Z6793,Z2275,Z2275⟩⟩,⟨⟨Z185,Z3737,(R (R Z7682 u24 24) u58 58),Z185⟩,⟨Z993,Z4801,Z993,Z993⟩,⟨Z1822,Z5438,Z1822,Z1822⟩,⟨(R u49 Z2529 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z335 103),Z4025,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1190,(R (R Z4941 u84 84) u96 96),Z1190,Z1190⟩,⟨(R Z1945 u46 46),(R Z5708 u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7293 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z512,Z4213,Z512,Z512⟩,⟨Z1396,(R Z5083 u84 84),Z1396,Z1396⟩,⟨Z2069,(R (R Z6326 u16 16) u80 80),Z2069,Z2069⟩,⟨(R u127 Z3242 127),(R (R Z7439 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,Z7550,(R u65 Z67 65)⟩,⟨(R Z720 u80 80),Z4676,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5259 u96 96),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2324 109),(R Z6821 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z247,Z3799,(R Z7740 u64 64),Z247⟩,⟨(R u93 Z1082 93),Z4833,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,(R Z5499 u120 120),Z1838,Z1838⟩,⟨(R u49 Z2587 49),Z6994,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4069,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1261 29),Z4969,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1967,Z5802,Z1967,Z1967⟩,⟨Z2843,Z7314,Z2843,Z2843⟩⟩,⟨⟨Z543,(R (R Z4270 u84 84) u96 96),Z543,Z543⟩,⟨(R u60 Z1420 60),Z5118,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z6422,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨Z3328,(R (R Z7455 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,Z7618,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4745,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5321 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2473,(R Z6847 u64 64),Z2473,Z2473⟩⟩,⟨⟨Z283,Z3861,Z7770,Z283⟩,⟨Z1128,(R Z4864 u120 120),Z1128,Z1128⟩,⟨Z1859,Z5554,Z1859,Z1859⟩,⟨(R u60 Z2633 60),(R (R Z7076 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4108 u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1336,(R Z5002 u96 96),Z1336,Z1336⟩,⟨(R u103 Z2015 103),(R Z6054 u24 24),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7405 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z562,Z4384,Z562,Z562⟩,⟨(R (R Z1462 u96 96) u124 124),Z5152,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2219,Z6630,Z2219,Z2219⟩,⟨Z3384,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,Z7495,(R u65 Z22 65)⟩,⟨Z599,(R Z4514 u96 96),Z599,Z599⟩,⟨(R u93 Z1493 93),(R Z5211 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2249,(R (R (R Z6781 u16 16) u24 24) u80 80),Z2249,Z2249⟩⟩,⟨⟨Z162,Z3696,(R (R Z7664 u24 24) u58 58),Z162⟩,⟨Z957,Z4778,Z957,Z957⟩,⟨Z1789,(R Z5376 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2514 113),Z6903,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z314,(R Z3986 u84 84),(R Z7820 u58 58),Z314⟩,⟨Z1167,Z4922,Z1167,Z1167⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5657 u96 96),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 Z2742 62),Z7208,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z486,Z4170,Z486,Z486⟩,⟨Z1370,Z5063,Z1370,Z1370⟩,⟨(R Z2051 u39 39),(R (R Z6298 u16 16) u80 80),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u60 Z3062 60),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3510,(R Z7521 u64 64),(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4572,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),Z5237,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6800,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩⟩,⟨⟨(R Z191 u84 84),Z3759,(R Z7715 u58 58),(R Z191 u84 84)⟩,⟨Z1003,Z4808,Z1003,Z1003⟩,⟨Z1826,(R Z5450 u120 120),Z1826,Z1826⟩,⟨(R u113 Z2551 113),Z6946,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4032,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1197,(R (R Z4948 u84 84) u120 120),Z1197,Z1197⟩,⟨(R Z1950 u46 46),(R Z5719 u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7297 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z519,Z4219,Z519,Z519⟩,⟨Z1407,Z5093,Z1407,Z1407⟩,⟨Z2083,(R (R Z6341 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3593,(R Z7567 u24 24),(R u65 Z71 65)⟩,⟨(R Z745 u16 16),(R Z4694 u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5268,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2359 109),(R (R Z6826 u24 24) u58 58),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z259,Z3820,(R Z7745 u58 58),Z259⟩,⟨Z1095,Z4840,Z1095,Z1095⟩,⟨Z1847,Z5523,Z1847,Z1847⟩,⟨(R u49 Z2591 49),Z7017,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z383,(R Z4079 u96 96),Z383,Z383⟩,⟨(R u93 Z1292 93),(R Z4975 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1971,Z5954,Z1971,Z1971⟩,⟨(R (R Z2864 u24 24) u64 64),Z7372,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z547,(R Z4294 u84 84),Z547,Z547⟩,⟨Z1424,(R Z5127 u96 96),Z1424,Z1424⟩,⟨Z2194,(R Z6458 u24 24),Z2194,Z2194⟩,⟨Z3337,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R Z7633 u24 24),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4754,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u42 Z1729 42),(R Z5335 u84 84),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R (R Z2483 u80 80) u111 111),Z6851,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z287,Z3868,Z7776,Z287⟩,⟨Z1134,Z4889,Z1134,Z1134⟩,⟨Z1863,(R Z5587 u96 96),Z1863,Z1863⟩,⟨Z2647,Z7088,Z2647,Z2647⟩⟩,⟨⟨Z429,Z4130,Z429,Z429⟩,⟨Z1347,(R (R Z5008 u96 96) u120 120),Z1347,Z1347⟩,⟨(R (R u103 Z2024 103) u111 111),Z6114,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7409 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z567,Z4422,Z567,Z567⟩,⟨(R u29 Z1468 29),(R Z5161 u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2229,(R Z6670 u64 64),Z2229,Z2229⟩,⟨Z3395,(R (R Z7477 u16 16) u80 80),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,(R Z7503 u24 24),(R u65 Z26 65)⟩,⟨Z606,(R Z4519 u96 96),Z606,Z606⟩,⟨Z1500,Z5217,Z1500,Z1500⟩,⟨(R u60 (R u42 Z2254 42) 60),(R (R Z6785 u16 16) u80 80),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩⟩,⟨⟨Z166,Z3712,(R Z7671 u24 24),Z166⟩,⟨Z979,(R Z4786 u84 84),Z979,Z979⟩,⟨(R u103 Z1798 103),(R (R Z5386 u84 84) u120 120),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2518 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3998,(R (R Z7831 u58 58) u64 64),(R Z325 u39 39)⟩,⟨Z1178,(R Z4926 u96 96),Z1178,Z1178⟩,⟨Z1928,Z5667,Z1928,Z1928⟩,⟨Z2750,Z7249,Z2750,Z2750⟩⟩,⟨⟨Z497,(R Z4176 u120 120),Z497,Z497⟩,⟨Z1383,(R Z5069 u120 120),Z1383,Z1383⟩,⟨(R Z2055 u39 39),(R (R Z6306 u16 16) u80 80),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R (R (R Z7431 u16 16) u24 24) u58 58) u80 80),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3533,Z7526,(R u1 Z43 1)⟩,⟨Z671,Z4598,Z671,Z671⟩,⟨(R u29 Z1554 29),(R Z5243 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2302 45),Z6807,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3763,(R Z7726 u64 64),(R u1 Z195 1)⟩,⟨(R Z1014 u24 24),Z4816,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1830,(R Z5459 u96 96),Z1830,Z1830⟩,⟨(R u113 Z2555 113),Z6952,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4051,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1230,(R Z4955 u96 96),Z1230,Z1230⟩,⟨Z1957,(R (R Z5739 u96 96) u120 120),Z1957,Z1957⟩,⟨(R (R Z2812 u39 39) u63 63),(R (R Z7301 u16 16) u80 80),(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨Z531,Z4235,Z531,Z531⟩,⟨Z1411,(R Z5104 u96 96),Z1411,Z1411⟩,⟨(R u109 Z2121 109),Z6350,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),(R (R Z7447 u16 16) u80 80),(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,(R Z7572 u24 24),(R u1 Z90 1)⟩,⟨Z767,(R Z4735 u84 84),Z767,Z767⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5279,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2386 45),Z6834,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z267,Z3829,(R Z7751 u58 58),Z267⟩,⟨(R Z1117 u24 24),(R Z4849 u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1851,(R Z5533 u96 96),Z1851,Z1851⟩,⟨(R u113 Z2605 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z391,Z4086,Z391,Z391⟩,⟨Z1307,Z4982,Z1307,Z1307⟩,⟨Z1975,Z5978,Z1975,Z1975⟩,⟨(R (R Z2916 u58 58) u61 61),(R (R Z7396 u58 58) u64 64),(R (R Z2916 u58 58) u61 61),(R (R Z2916 u58 58) u61 61)⟩⟩,⟨⟨Z554,Z4322,Z554,Z554⟩,⟨(R u60 Z1428 60),(R Z5134 u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2209,Z6494,Z2209,Z2209⟩,⟨Z3352,(R (R (R Z7465 u16 16) u58 58) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3647,(R Z7641 u24 24),(R u65 Z128 65)⟩,⟨Z906,Z4759,Z906,Z906⟩,⟨Z1751,(R (R Z5352 u84 84) u96 96),Z1751,Z1751⟩,⟨(R u49 Z2490 49),Z6857,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z291,Z3876,Z7782,Z291⟩,⟨Z1139,(R Z4905 u84 84),Z1139,Z1139⟩,⟨Z1867,(R Z5599 u96 96),Z1867,Z1867⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z7190 u16 16) u24 24) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4139,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,Z5023,Z1353,Z1353⟩,⟨(R (R u103 Z2029 103) u111 111),Z6146,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u60 Z3003 60),(R (R Z7414 u16 16) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z574,Z4434,Z574,Z574⟩,⟨(R u29 Z1473 29),(R Z5193 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2236 u111 111),Z6722,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3422,(R (R Z7481 u16 16) u80 80),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,(R (R (R (R Z7487 u16 16) u58 58) u64 64) u80 80),(R u1 Z4 1)⟩,⟨Z585,Z4475,Z585,Z585⟩,⟨(R u93 Z1484 93),(R Z5198 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2242,Z6755,Z2242,Z2242⟩⟩,⟨⟨Z146,Z3671,(R Z7647 u24 24),Z146⟩,⟨(R Z930 u84 84),Z4769,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1761,(R (R Z5359 u84 84) u120 120),Z1761,Z1761⟩,⟨(R u113 Z2507 113),Z6864,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z296,Z3975,(R Z7800 u58 58),Z296⟩,⟨Z1144,(R Z4910 u96 96),Z1144,Z1144⟩,⟨(R u45 Z1879 45),Z5619,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2681,(R (R Z7195 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u42 Z469 42),Z4151,(R u42 Z469 42),(R u42 Z469 42)⟩,⟨Z1358,(R Z5047 u120 120),Z1358,Z1358⟩,⟨Z2044,Z6190,Z2044,Z2044⟩,⟨(R u127 Z3038 127),(R (R Z7419 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R Z7510 u24 24),(R u65 Z31 65)⟩,⟨(R Z614 u80 80),(R (R Z4538 u96 96) u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1505 29),Z5225,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2259 60),(R (R (R Z6790 u16 16) u58 58) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z178,Z3722,(R (R Z7677 u24 24) u64 64),Z178⟩,⟨Z988,(R Z4793 u84 84),Z988,Z988⟩,⟨Z1819,Z5422,Z1819,Z1819⟩,⟨(R u49 Z2525 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z332,Z4012,(R (R Z7847 u58 58) u64 64),Z332⟩,⟨Z1183,(R Z4933 u120 120),Z1183,Z1183⟩,⟨Z1937,Z5693,Z1937,Z1937⟩,⟨Z2770,(R Z7271 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R Z509 u106 106),Z4207,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1392,(R Z5078 u84 84),Z1392,Z1392⟩,⟨(R u103 Z2063 103),(R (R Z6318 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7436 u16 16) u80 80),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3570,(R Z7538 u64 64),(R u65 Z64 65)⟩,⟨Z714,Z4604,Z714,Z714⟩,⟨(R u29 Z1567 29),Z5253,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2315 109),(R Z6818 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3773,Z7735,(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),Z4828,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1835,Z5475,Z1835,Z1835⟩,⟨(R u49 Z2577 49),Z6957,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z360,Z4062,Z360,Z360⟩,⟨(R (R (R Z1252 u84 84) u96 96) u120 120),Z4966,(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩,⟨Z1964,Z5774,Z1964,Z1964⟩,⟨(R u103 Z2832 103),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z539,(R Z4258 u84 84),Z539,Z539⟩,⟨(R u60 Z1417 60),Z5115,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),Z6386,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨Z3321,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3618,Z7582,(R u1 Z101 1)⟩,⟨Z830,(R Z4740 u96 96),Z830,Z830⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5303 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6842,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z277,Z3858,(R Z7760 u58 58),Z277⟩,⟨Z1124,Z4859,Z1124,Z1124⟩,⟨Z1856,Z5545,Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4104,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1329 u58 58),Z4993,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u103 Z2009 103),(R Z6026 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2934 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z559,(R Z4354 u120 120),Z559,Z559⟩,⟨(R u60 Z1433 60),(R (R Z5144 u96 96) u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2214,Z6578,Z2214,Z2214⟩,⟨Z3373,(R (R Z7470 u16 16) u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,Z7491,(R u65 Z19 65)⟩,⟨Z593,Z4495,Z593,Z593⟩,⟨(R u93 Z1489 93),(R (R Z5204 u84 84) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u42 Z2246 42),Z6771,(R u42 Z2246 42),(R u42 Z2246 42)⟩⟩,⟨⟨Z158,Z3689,(R Z7661 u24 24),Z158⟩,⟨Z934,(R Z4773 u96 96),Z934,Z934⟩,⟨(R Z1786 u39 39),(R (R Z5368 u84 84) u96 96),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2511 113),(R Z6873 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z300,Z3982,(R Z7807 u64 64),Z300⟩,⟨Z1148,Z4916,Z1148,Z1148⟩,⟨(R u109 Z1905 109),(R Z5643 u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u42 Z477 42),Z4156,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1365,Z5060,Z1365,Z1365⟩,⟨Z2048,Z6238,Z2048,Z2048⟩,⟨(R Z3049 u124 124),(R (R (R Z7424 u16 16) u24 24) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,Z7516,(R u1 Z36 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4567,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5231 u120 120),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2277,(R Z6794 u24 24),Z2277,Z2277⟩⟩,⟨⟨(R Z188 u84 84),Z3739,(R (R (R Z7686 u24 24) u58 58) u64 64),(R Z188 u84 84)⟩,⟨Z997,(R Z4802 u96 96),Z997,Z997⟩,⟨Z1823,(R Z5439 u120 120),Z1823,Z1823⟩,⟨(R u49 Z2532 49),(R (R (R Z6943 u16 16) u58 58) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z336 103),Z4027,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1192,(R Z4942 u84 84),Z1192,Z1192⟩,⟨(R Z1946 u46 46),(R Z5711 u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2783 u120 120),(R (R Z7294 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z513,Z4215,Z513,Z513⟩,⟨Z1401,(R (R Z5084 u84 84) u120 120),Z1401,Z1401⟩,⟨Z2071,(R (R Z6330 u16 16) u80 80),Z2071,Z2071⟩,⟨(R u127 Z3244 127),(R (R Z7440 u16 16) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,(R Z7551 u64 64),(R u65 Z68 65)⟩,⟨(R Z721 u80 80),(R Z4679 u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1593 93),(R Z5262 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2326 109),(R Z6822 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z250,Z3800,Z7741,Z250⟩,⟨(R u93 Z1083 93),(R Z4834 u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1839,(R Z5510 u96 96),Z1839,Z1839⟩,⟨(R u49 Z2588 49),Z7001,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4071,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1281 93),Z4970,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1968,(R Z5803 u120 120),Z1968,Z1968⟩,⟨Z2846,Z7318,Z2846,Z2846⟩⟩,⟨⟨Z544,(R Z4274 u84 84),Z544,Z544⟩,⟨Z1421,Z5121,Z1421,Z1421⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z6426,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨Z3331,(R (R Z7456 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,(R Z7620 u58 58),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4746,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5322 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2475,Z6848,Z2475,Z2475⟩⟩,⟨⟨Z284,Z3863,Z7771,Z284⟩,⟨Z1131,Z4870,Z1131,Z1131⟩,⟨Z1860,(R Z5555 u120 120),Z1860,Z1860⟩,⟨(R u60 Z2637 60),(R (R Z7077 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z405 u80 80),Z4122,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1342,(R Z5003 u96 96),Z1342,Z1342⟩,⟨(R u103 Z2016 103),Z6070,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7406 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z563,Z4386,Z563,Z563⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5153 u120 120),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2223,(R Z6649 u64 64),Z2223,Z2223⟩,⟨Z3385,(R (R Z7474 u16 16) u80 80),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R Z7498 u58 58),(R u65 Z23 65)⟩,⟨Z600,(R Z4515 u96 96),Z600,Z600⟩,⟨(R u93 Z1494 93),Z5212,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 Z2250 60),(R (R Z6782 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z163,Z3707,(R (R Z7666 u24 24) u64 64),Z163⟩,⟨Z959,Z4779,Z959,Z959⟩,⟨(R Z1791 u39 39),(R Z5377 u84 84),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2515 113),Z6918,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z317,Z3990,(R Z7822 u64 64),Z317⟩,⟨(R Z1169 u24 24),Z4923,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z1917 109),(R Z5658 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2744,Z7209,Z2744,Z2744⟩⟩,⟨⟨Z488,Z4171,Z488,Z488⟩,⟨Z1375,Z5064,Z1375,Z1375⟩,⟨(R Z2052 u39 39),(R (R (R Z6301 u16 16) u24 24) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u60 Z3072 60),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3512,Z7522,(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4574 u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),Z5238,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6803 u58 58),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨(R Z192 u84 84),Z3760,Z7718,(R Z192 u84 84)⟩,⟨Z1004,Z4813,Z1004,Z1004⟩,⟨Z1827,(R Z5454 u96 96),Z1827,Z1827⟩,⟨(R u113 Z2552 113),Z6948,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z343,(R Z4034 u120 120),Z343,Z343⟩,⟨Z1198,Z4952,Z1198,Z1198⟩,⟨Z1951,(R Z5720 u96 96),Z1951,Z1951⟩,⟨Z2787,(R (R Z7298 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z522,Z4220,Z522,Z522⟩,⟨Z1408,Z5096,Z1408,Z1408⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z6342 u16 16) u80 80),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7444 u16 16) u80 80),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨Z87,Z3594,(R Z7568 u24 24),Z87⟩,⟨(R Z746 u16 16),(R Z4695 u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5271,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2364 109),(R (R Z6828 u24 24) u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z261,Z3821,(R Z7747 u64 64),Z261⟩,⟨Z1102,Z4843,Z1102,Z1102⟩,⟨Z1848,Z5526,Z1848,Z1848⟩,⟨(R u113 Z2602 113),(R Z7021 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z385,Z4081,Z385,Z385⟩,⟨(R u93 Z1293 93),Z4979,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1972,Z5958,Z1972,Z1972⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7376 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4298 u84 84) u120 120),Z548,Z548⟩,⟨Z1425,Z5128,Z1425,Z1425⟩,⟨Z2197,(R Z6462 u24 24),Z2197,Z2197⟩,⟨Z3339,(R (R Z7461 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3642,(R Z7635 u24 24),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4755,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u42 Z1730 42),(R (R Z5341 u84 84) u96 96),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z6853 u58 58),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z288,Z3873,Z7777,Z288⟩,⟨Z1135,(R Z4890 u120 120),Z1135,Z1135⟩,⟨Z1864,Z5593,Z1864,Z1864⟩,⟨(R u60 Z2648 60),(R (R Z7173 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4134,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,Z5015,Z1348,Z1348⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z6122 u24 24),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z568,(R Z4425 u96 96),Z568,Z568⟩,⟨(R u29 Z1469 29),Z5178,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2230,(R Z6690 u58 58),Z2230,Z2230⟩,⟨Z3399,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R Z7505 u24 24),(R u65 Z27 65)⟩,⟨Z607,(R Z4531 u96 96),Z607,Z607⟩,⟨(R u29 Z1501 29),(R Z5218 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u42 Z2255 42),(R (R Z6786 u16 16) u80 80),(R u42 Z2255 42),(R u42 Z2255 42)⟩⟩,⟨⟨Z167,Z3715,(R Z7673 u24 24),Z167⟩,⟨(R Z983 u84 84),(R Z4787 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u103 Z1808 103),(R Z5403 u84 84),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2519 113),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z328,Z4002,(R Z7834 u58 58),Z328⟩,⟨Z1179,Z4927,Z1179,Z1179⟩,⟨Z1930,(R Z5668 u120 120),Z1930,Z1930⟩,⟨(R u62 Z2751 62),Z7251,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z499,(R Z4190 u84 84),Z499,Z499⟩,⟨Z1384,(R Z5074 u84 84),Z1384,Z1384⟩,⟨(R u103 Z2057 103),(R (R Z6309 u16 16) u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7432 u16 16) u24 24) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3536,Z7527,(R u1 Z44 1)⟩,⟨(R Z692 u16 16),Z4599,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5247 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2303 45),Z6811,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3764,(R Z7730 u58 58),(R u1 Z207 1)⟩,⟨(R Z1015 u24 24),Z4817,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1831,(R (R Z5460 u96 96) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2556 113),Z6953,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z347,Z4054,Z347,Z347⟩,⟨(R (R Z1248 u84 84) u96 96),Z4956,(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨Z1960,(R (R Z5743 u96 96) u120 120),Z1960,Z1960⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R Z7302 u16 16) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z533,(R Z4238 u120 120),Z533,Z533⟩,⟨Z1412,Z5105,Z1412,Z1412⟩,⟨(R u109 Z2122 109),Z6358,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3317,(R (R Z7448 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R Z7573 u24 24),(R u1 Z91 1)⟩,⟨(R Z771 u80 80),Z4736,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5280,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2395 45),(R Z6838 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z269,Z3830,(R Z7753 u64 64),Z269⟩,⟨(R Z1118 u24 24),(R Z4850 u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1852,(R Z5536 u96 96),Z1852,Z1852⟩,⟨(R u113 Z2612 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z392,Z4088,Z392,Z392⟩,⟨Z1309,Z4985,Z1309,Z1309⟩,⟨Z1976,Z5986,Z1976,Z1976⟩,⟨(R u113 Z2921 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z555,(R Z4326 u96 96),Z555,Z555⟩,⟨(R u60 Z1429 60),(R Z5138 u96 96),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2210,Z6506,Z2210,Z2210⟩,⟨Z3353,(R (R Z7466 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,(R Z7643 u24 24),(R u65 Z129 65)⟩,⟨Z907,Z4762,Z907,Z907⟩,⟨Z1754,(R Z5353 u84 84),Z1754,Z1754⟩,⟨(R u49 Z2494 49),Z6858,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z292,Z3877,(R Z7786 u64 64),Z292⟩,⟨Z1140,Z4906,Z1140,Z1140⟩,⟨Z1868,(R Z5602 u96 96),Z1868,Z1868⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7191 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4142,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,Z5024,Z1354,Z1354⟩,⟨Z2030,(R (R Z6174 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u60 Z3007 60),(R (R Z7415 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z575,Z4451,Z575,Z575⟩,⟨(R u29 Z1474 29),(R Z5194 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2237 u111 111),Z6725,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3424,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3451,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z8 1)⟩,⟨(R Z588 u16 16),Z4478,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5199 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u42 Z2243 42),Z6756,(R u42 Z2243 42),(R u42 Z2243 42)⟩⟩,⟨⟨Z147,Z3672,(R Z7652 u24 24),Z147⟩,⟨(R Z931 u84 84),Z4770,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1762 u106 106),(R (R Z5363 u84 84) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2508 113),(R Z6868 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z297,Z3976,(R Z7802 u64 64),Z297⟩,⟨Z1145,Z4911,Z1145,Z1145⟩,⟨(R u45 Z1880 45),Z5620,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2682 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z471,Z4152,Z471,Z471⟩,⟨Z1359,(R Z5057 u84 84),Z1359,Z1359⟩,⟨Z2045,Z6210,Z2045,Z2045⟩,⟨(R u127 Z3042 127),(R (R Z7421 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,(R (R Z7511 u24 24) u64 64),(R u65 Z32 65)⟩,⟨Z615,(R (R Z4539 u96 96) u120 120),Z615,Z615⟩,⟨(R u29 Z1506 29),Z5226,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u60 Z2261 60),(R (R Z6791 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z180,Z3733,(R (R Z7679 u24 24) u58 58),Z180⟩,⟨Z991,(R Z4794 u84 84),Z991,Z991⟩,⟨Z1820,(R Z5432 u96 96),Z1820,Z1820⟩,⟨(R u49 Z2526 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4014,(R (R Z7852 u58 58) u64 64),(R u103 Z333 103)⟩,⟨Z1184,(R Z4939 u84 84),Z1184,Z1184⟩,⟨Z1940,(R Z5694 u120 120),Z1940,Z1940⟩,⟨Z2779,(R Z7282 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R Z510 u106 106),(R Z4210 u96 96),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1394,(R Z5079 u84 84),Z1394,Z1394⟩,⟨(R u103 Z2065 103),(R (R Z6321 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7437 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,Z7546,(R u65 Z65 65)⟩,⟨(R Z718 u80 80),Z4674,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5254 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2317 109),(R Z6819 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,Z7736,(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),Z4829,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1836,Z5476,Z1836,Z1836⟩,⟨(R u49 Z2578 49),(R Z6958 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z366,Z4063,Z366,Z366⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),Z4967,(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨Z1965,(R Z5775 u120 120),Z1965,Z1965⟩,⟨(R u127 (R u103 Z2833 103) 127),(R Z7308 u24 24),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z541,(R Z4262 u84 84),Z541,Z541⟩,⟨Z1418,(R Z5116 u96 96),Z1418,Z1418⟩,⟨(R (R u42 Z2158 42) u46 46),Z6406,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨Z3325,(R (R Z7453 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3619,(R Z7587 u64 64),(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4741,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5316 u84 84) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6843,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z281,Z3859,(R Z7762 u64 64),Z281⟩,⟨Z1125,Z4862,Z1125,Z1125⟩,⟨Z1857,Z5546,Z1857,Z1857⟩,⟨(R u113 Z2617 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z402,(R Z4106 u120 120),Z402,Z402⟩,⟨(R Z1330 u58 58),Z4997,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u103 Z2010 103),Z6030,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2939 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z560,Z4374,Z560,Z560⟩,⟨Z1442,Z5148,Z1442,Z1442⟩,⟨Z2217,Z6606,Z2217,Z2217⟩,⟨Z3375,(R (R (R Z7471 u16 16) u58 58) u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,Z7492,(R u65 Z20 65)⟩,⟨Z594,Z4496,Z594,Z594⟩,⟨(R u93 Z1490 93),Z5208,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2247,(R (R Z6779 u16 16) u80 80),Z2247,Z2247⟩⟩,⟨⟨Z159,Z3690,(R Z7662 u24 24),Z159⟩,⟨Z936,Z4774,Z936,Z936⟩,⟨(R Z1787 u39 39),(R (R (R Z5369 u84 84) u96 96) u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2512 113),(R Z6875 u58 58),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z302,Z3983,(R Z7809 u58 58),Z302⟩,⟨Z1160,(R Z4917 u120 120),Z1160,Z1160⟩,⟨(R u109 Z1906 109),(R Z5653 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2731 u125 125),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u42 Z478 42),Z4166,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1368,Z5061,Z1368,Z1368⟩,⟨Z2049,Z6270,Z2049,Z2049⟩,⟨(R u60 Z3060 60),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,(R Z7519 u58 58),(R u1 Z37 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4568,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5235,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2286,Z6795,Z2286,Z2286⟩⟩,⟨⟨Z189,Z3756,Z7697,Z189⟩,⟨Z998,Z4804,Z998,Z998⟩,⟨Z1824,(R Z5443 u96 96),Z1824,Z1824⟩,⟨(R u113 Z2549 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z340,Z4028,Z340,Z340⟩,⟨Z1193,(R Z4946 u84 84),Z1193,Z1193⟩,⟨(R Z1948 u46 46),(R Z5712 u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R (R Z7295 u16 16) u24 24) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z516,Z4216,Z516,Z516⟩,⟨Z1404,Z5090,Z1404,Z1404⟩,⟨Z2074,(R (R (R Z6337 u16 16) u58 58) u80 80),Z2074,Z2074⟩,⟨(R u127 Z3246 127),(R (R (R Z7441 u16 16) u58 58) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R Z7554 u58 58),(R u65 Z69 65)⟩,⟨Z722,(R Z4680 u120 120),Z722,Z722⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5263 u96 96),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z6823 u24 24),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z255,Z3813,Z7742,Z255⟩,⟨(R u93 Z1088 93),(R Z4838 u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1845,(R Z5517 u120 120),Z1845,Z1845⟩,⟨(R u49 Z2589 49),Z7009,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z380,Z4075,Z380,Z380⟩,⟨(R u93 Z1286 93),Z4973,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1969,(R Z5807 u120 120),Z1969,Z1969⟩,⟨Z2852,Z7325,Z2852,Z2852⟩⟩,⟨⟨Z545,(R Z4275 u84 84),Z545,Z545⟩,⟨(R u60 Z1422 60),Z5122,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2189,Z6434,Z2189,Z2189⟩,⟨Z3333,(R (R (R Z7458 u16 16) u58 58) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,(R Z7622 u64 64),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4747 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,(R (R Z5323 u84 84) u120 120),Z1712,Z1712⟩,⟨Z2478,Z6849,Z2478,Z2478⟩⟩,⟨⟨Z285,Z3864,(R Z7773 u58 58),Z285⟩,⟨Z1132,Z4871,Z1132,Z1132⟩,⟨Z1861,(R Z5573 u120 120),Z1861,Z1861⟩,⟨(R u60 Z2645 60),(R (R Z7080 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z406,Z4123,Z406,Z406⟩,⟨Z1344,(R Z5006 u96 96),Z1344,Z1344⟩,⟨(R u103 Z2019 103),Z6078,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7407 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z564,Z4403,Z564,Z564⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),Z5159,(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨Z2224,Z6658,Z2224,Z2224⟩,⟨Z3392,(R (R Z7475 u16 16) u80 80),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R Z7500 u64 64),(R u65 Z24 65)⟩,⟨Z601,(R Z4516 u96 96),Z601,Z601⟩,⟨(R u93 Z1496 93),Z5213,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 Z2252 60),(R (R Z6783 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z164,Z3708,(R Z7667 u24 24),Z164⟩,⟨Z960,(R Z4780 u120 120),Z960,Z960⟩,⟨(R u103 Z1796 103),(R (R Z5378 u84 84) u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2516 113),Z6924,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3991,(R Z7824 u58 58),(R Z322 u39 39)⟩,⟨(R Z1172 u24 24),Z4924,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1924,(R (R Z5659 u96 96) u120 120),Z1924,Z1924⟩,⟨(R u62 Z2748 62),Z7240,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z491,(R Z4174 u120 120),Z491,Z491⟩,⟨Z1380,Z5067,Z1380,Z1380⟩,⟨(R Z2053 u39 39),(R (R (R Z6302 u16 16) u24 24) u80 80),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R (R Z7429 u16 16) u24 24) u80 80),(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,Z7524,(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4575 u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1552 u96 96) u126 126),Z5241,(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨(R Z2293 u124 124),(R Z6805 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R Z193 u84 84),Z3761,(R Z7720 u58 58),(R Z193 u84 84)⟩,⟨Z1005,Z4814,Z1005,Z1005⟩,⟨Z1828,(R Z5455 u96 96),Z1828,Z1828⟩,⟨(R u113 Z2553 113),Z6949,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4035 u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1199,Z4953,Z1199,Z1199⟩,⟨Z1954,(R (R Z5721 u96 96) u120 120),Z1954,Z1954⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R Z7299 u16 16) u80 80),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z525,Z4231,Z525,Z525⟩,⟨Z1409,(R Z5098 u120 120),Z1409,Z1409⟩,⟨(R u45 (R u42 Z2089 42) 45),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R Z7445 u16 16) u80 80),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3595,(R Z7570 u24 24),Z88⟩,⟨(R Z747 u16 16),Z4733,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5272,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6831,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z262,Z3823,Z7748,Z262⟩,⟨Z1113,Z4844,Z1113,Z1113⟩,⟨Z1849,(R Z5528 u120 120),Z1849,Z1849⟩,⟨(R u113 Z2603 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z386,Z4083,Z386,Z386⟩,⟨(R u93 Z1299 93),(R Z4980 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1973,(R (R Z5970 u16 16) u80 80),Z1973,Z1973⟩,⟨(R (R Z2866 u24 24) u64 64),Z7379,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z550,Z4318,Z550,Z550⟩,⟨(R u60 Z1426 60),Z5129,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2198,(R Z6466 u24 24),Z2198,Z2198⟩,⟨Z3341,(R (R Z7462 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R Z7636 u24 24),(R u65 Z126 65)⟩,⟨Z894,(R Z4757 u96 96),Z894,Z894⟩,⟨Z1735,(R Z5347 u84 84),Z1735,Z1735⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z6855 u64 64),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z289,Z3874,(R Z7779 u58 58),Z289⟩,⟨Z1136,(R Z4894 u120 120),Z1136,Z1136⟩,⟨Z1865,(R Z5594 u120 120),Z1865,Z1865⟩,⟨Z2651,Z7180,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z440 65),Z4135,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,Z5016,Z1349,Z1349⟩,⟨(R (R u103 Z2027 103) u111 111),Z6126,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2999,(R (R (R Z7411 u16 16) u24 24) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z569,(R Z4426 u96 96),Z569,Z569⟩,⟨(R u29 Z1470 29),(R Z5179 u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2231,(R (R Z6716 u16 16) u80 80),Z2231,Z2231⟩,⟨Z3408,(R (R Z7479 u16 16) u80 80),Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3488,(R Z7506 u24 24),(R u65 Z28 65)⟩,⟨Z611,(R Z4534 u96 96),Z611,Z611⟩,⟨(R u29 Z1502 29),Z5222,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 (R u42 Z2256 42) 60),(R (R Z6787 u16 16) u80 80),(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩⟩,⟨⟨Z172,Z3716,(R Z7674 u24 24),Z172⟩,⟨(R Z984 u84 84),(R (R Z4788 u84 84) u96 96),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 Z1809 103),(R (R Z5404 u84 84) u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2521 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z329,(R Z4006 u96 96),(R Z7836 u64 64),Z329⟩,⟨Z1180,Z4928,Z1180,Z1180⟩,⟨Z1931,Z5674,Z1931,Z1931⟩,⟨Z2753,Z7257,Z2753,Z2753⟩⟩,⟨⟨Z502,Z4194,Z502,Z502⟩,⟨Z1385,(R Z5075 u84 84),Z1385,Z1385⟩,⟨(R u103 Z2058 103),(R (R Z6310 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3540,Z7532,(R u1 Z45 1)⟩,⟨(R (R Z693 u16 16) u46 46),Z4600,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u29 Z1556 29),Z5248,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2306 45),Z6812,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R (R Z7731 u58 58) u64 64),(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),Z4820,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,Z5464,Z1832,Z1832⟩,⟨(R u113 Z2557 113),Z6954,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z353,Z4055,Z353,Z353⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),Z4957,(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨Z1961,Z5755,Z1961,Z1961⟩,⟨(R u103 Z2829 103),(R (R Z7303 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z534,(R Z4239 u120 120),Z534,Z534⟩,⟨Z1413,Z5106,Z1413,Z1413⟩,⟨(R u109 Z2128 109),Z6362,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3318,(R (R Z7449 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R (R Z7575 u24 24) u58 58),(R u1 Z92 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4737,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5281 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2435,Z6839,Z2435,Z2435⟩⟩,⟨⟨Z270,Z3831,Z7754,Z270⟩,⟨(R Z1119 u24 24),(R Z4853 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1853,(R Z5537 u96 96),Z1853,Z1853⟩,⟨(R u113 Z2613 113),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z395,Z4099,Z395,Z395⟩,⟨Z1315,Z4986,Z1315,Z1315⟩,⟨(R u103 Z2004 103),Z5998,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2927 113),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z556,(R Z4327 u96 96),Z556,Z556⟩,⟨Z1430,(R Z5139 u96 96),Z1430,Z1430⟩,⟨Z2211,Z6510,Z2211,Z2211⟩,⟨Z3357,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R Z7644 u24 24),(R u65 Z130 65)⟩,⟨Z908,Z4763,Z908,Z908⟩,⟨Z1757,(R Z5354 u84 84),Z1757,Z1757⟩,⟨(R u49 Z2497 49),(R Z6860 u58 58),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z293,Z3878,(R Z7790 u64 64),Z293⟩,⟨Z1141,Z4907,Z1141,Z1141⟩,⟨Z1869,(R Z5603 u96 96),Z1869,Z1869⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7192 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z455,Z4143,Z455,Z455⟩,⟨Z1355,(R Z5025 u120 120),Z1355,Z1355⟩,⟨Z2041,Z6178,Z2041,Z2041⟩,⟨(R u60 Z3008 60),(R (R Z7416 u16 16) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z579,Z4452,Z579,Z579⟩,⟨(R u29 Z1475 29),(R Z5195 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2238 u111 111),(R (R Z6733 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3427,(R (R Z7484 u16 16) u80 80),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3452,(R Z7489 u24 24),(R u1 Z12 1)⟩,⟨(R Z590 u16 16),Z4491,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5202 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u42 Z2244 42),Z6758,(R u42 Z2244 42),(R u42 Z2244 42)⟩⟩,⟨⟨Z148,Z3675,(R Z7654 u24 24),Z148⟩,⟨(R Z932 u84 84),Z4771,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1763 u106 106),(R (R Z5364 u84 84) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2509 113),Z6869,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z298,Z3979,Z7803,Z298⟩,⟨Z1146,Z4912,Z1146,Z1146⟩,⟨(R Z1894 u39 39),(R Z5621 u120 120),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2708 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u42 Z472 42),Z4154,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1360,Z5058,Z1360,Z1360⟩,⟨Z2046,(R (R Z6234 u16 16) u80 80),Z2046,Z2046⟩,⟨(R u127 Z3043 127),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,Z7512,(R u65 Z34 65)⟩,⟨(R Z616 u80 80),Z4555,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5229,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2273,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2273,Z2273⟩⟩,⟨⟨Z182,Z3735,(R (R Z7681 u24 24) u64 64),Z182⟩,⟨Z992,Z4800,Z992,Z992⟩,⟨Z1821,Z5434,Z1821,Z1821⟩,⟨(R u49 Z2528 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z334,Z4015,Z334,Z334⟩,⟨Z1187,(R Z4940 u84 84),Z1187,Z1187⟩,⟨Z1943,(R Z5698 u120 120),Z1943,Z1943⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7284 u58 58),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4211 u96 96),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1395,(R Z5082 u84 84),Z1395,Z1395⟩,⟨Z2067,(R (R Z6322 u16 16) u80 80),Z2067,Z2067⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R (R Z7438 u16 16) u80 80),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,Z7548,(R u65 Z66 65)⟩,⟨(R Z719 u80 80),Z4675,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5258 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2322 109),(R Z6820 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z244,Z3794,(R Z7738 u58 58),Z244⟩,⟨(R u93 Z1077 93),Z4832,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,(R Z5495 u120 120),Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z6986,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4067,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1255 29),(R Z4968 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1966,(R Z5779 u120 120),Z1966,Z1966⟩,⟨Z2841,Z7309,Z2841,Z2841⟩⟩,⟨⟨Z542,(R Z4266 u84 84),Z542,Z542⟩,⟨Z1419,Z5117,Z1419,Z1419⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z6410,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨Z3327,(R (R Z7454 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,Z7612,(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4742,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5318 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2472,(R Z6845 u58 58),Z2472,Z2472⟩⟩,⟨⟨Z282,Z3860,Z7769,Z282⟩,⟨Z1127,Z4863,Z1127,Z1127⟩,⟨Z1858,(R Z5547 u120 120),Z1858,Z1858⟩,⟨Z2628,(R (R Z7075 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z403 u80 80),(R Z4107 u120 120),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1335,(R Z4998 u120 120),Z1335,Z1335⟩,⟨(R u103 Z2013 103),(R (R Z6042 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2942 u125 125),(R (R Z7404 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z561,(R Z4378 u96 96),Z561,Z561⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z5151,(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨Z2218,(R Z6626 u64 64),Z2218,Z2218⟩,⟨Z3382,(R (R Z7472 u16 16) u80 80),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,Z7494,(R u65 Z21 65)⟩,⟨Z595,(R Z4498 u120 120),Z595,Z595⟩,⟨(R u93 Z1491 93),Z5209,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2248 60),(R (R Z6780 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z161,Z3691,(R Z7663 u24 24),Z161⟩,⟨Z941,Z4775,Z941,Z941⟩,⟨(R Z1788 u39 39),(R Z5373 u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2513 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z308,Z3984,Z7818,Z308⟩,⟨Z1165,(R Z4921 u84 84),Z1165,Z1165⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5654 u96 96),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2734,Z7205,Z2734,Z2734⟩⟩,⟨⟨Z480,Z4167,Z480,Z480⟩,⟨Z1369,(R Z5062 u96 96),Z1369,Z1369⟩,⟨Z2050,(R (R Z6294 u16 16) u80 80),Z2050,Z2050⟩,⟨(R u60 Z3061 60),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3508,Z7520,(R u1 Z38 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4569,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1531 93),(R Z5236 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6799,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩⟩,⟨⟨(R Z190 u84 84),Z3758,Z7706,(R Z190 u84 84)⟩,⟨Z999,Z4807,Z999,Z999⟩,⟨Z1825,Z5444,Z1825,Z1825⟩,⟨(R u113 Z2550 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4031,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1195,(R Z4947 u84 84),Z1195,Z1195⟩,⟨(R Z1949 u46 46),(R (R Z5713 u96 96) u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2785 u126 126),(R (R Z7296 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z518,Z4218,Z518,Z518⟩,⟨Z1406,(R Z5091 u96 96),Z1406,Z1406⟩,⟨(R Z2082 u120 120),(R (R (R Z6338 u16 16) u58 58) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 Z3255 127),(R (R Z7442 u16 16) u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R Z7556 u64 64),(R u65 Z70 65)⟩,⟨Z724,(R Z4693 u120 120),Z724,Z724⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5264 u96 96) u120 120),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2357 109),(R Z6824 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z256,Z3818,Z7743,Z256⟩,⟨Z1091,Z4839,Z1091,Z1091⟩,⟨Z1846,Z5522,Z1846,Z1846⟩,⟨(R u49 Z2590 49),Z7010,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z382,(R Z4078 u96 96),Z382,Z382⟩,⟨(R u93 Z1287 93),Z4974,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1970,(R Z5853 u120 120),Z1970,Z1970⟩,⟨(R (R Z2862 u24 24) u64 64),Z7345,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z546,(R Z4278 u84 84),Z546,Z546⟩,⟨(R u60 Z1423 60),(R Z5123 u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2191,(R Z6450 u24 24),Z2191,Z2191⟩,⟨Z3335,(R (R Z7459 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R Z7626 u64 64),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4751,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u42 Z1723 42),(R (R Z5329 u84 84) u96 96),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R Z2482 u111 111),Z6850,(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z286,Z3866,(R Z7775 u64 64),Z286⟩,⟨Z1133,(R Z4872 u120 120),Z1133,Z1133⟩,⟨Z1862,(R Z5577 u120 120),Z1862,Z1862⟩,⟨(R u60 Z2646 60),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4126 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1346,(R Z5007 u96 96),Z1346,Z1346⟩,⟨(R u103 Z2022 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z7408 u16 16) u58 58) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z565,(R Z4406 u120 120),Z565,Z565⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),Z5160,(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨Z2225,Z6666,Z2225,Z2225⟩,⟨Z3393,(R (R (R Z7476 u16 16) u58 58) u80 80),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R Z7501 u24 24),(R u65 Z25 65)⟩,⟨Z605,(R Z4518 u96 96),Z605,Z605⟩,⟨(R (R u93 Z1499 93) u125 125),Z5216,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u42 Z2253 42),(R (R Z6784 u16 16) u80 80),(R u42 Z2253 42),(R u42 Z2253 42)⟩⟩,⟨⟨Z165,Z3710,(R Z7668 u24 24),Z165⟩,⟨Z962,(R Z4785 u84 84),Z962,Z962⟩,⟨(R u103 Z1797 103),(R Z5385 u84 84),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2517 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3994,(R Z7830 u58 58),(R Z323 u39 39)⟩,⟨Z1175,Z4925,Z1175,Z1175⟩,⟨Z1925,Z5663,Z1925,Z1925⟩,⟨(R u62 Z2749 62),Z7248,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z496,(R Z4175 u120 120),Z496,Z496⟩,⟨Z1382,Z5068,Z1382,Z1382⟩,⟨(R Z2054 u39 39),(R (R Z6305 u16 16) u80 80),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R (R Z7430 u16 16) u24 24) u80 80),(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,Z7525,(R u1 Z42 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4576 u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,Z5242,Z1553,Z1553⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6806 u24 24),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩⟩,⟨⟨Z194,Z3762,(R Z7722 u64 64),Z194⟩,⟨Z1009,(R Z4815 u96 96),Z1009,Z1009⟩,⟨Z1829,(R Z5458 u96 96),Z1829,Z1829⟩,⟨(R u113 Z2554 113),Z6950,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4050,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1200,Z4954,Z1200,Z1200⟩,⟨Z1956,(R Z5738 u96 96),Z1956,Z1956⟩,⟨(R Z2810 u39 39),(R (R Z7300 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z530,Z4232,Z530,Z530⟩,⟨Z1410,Z5103,Z1410,Z1410⟩,⟨(R u45 Z2096 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7446 u16 16) u80 80),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3596,(R Z7571 u24 24),(R u1 Z89 1)⟩,⟨(R Z748 u16 16),Z4734,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5273 u120 120),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2383 45),Z6833,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z263,Z3827,Z7749,Z263⟩,⟨Z1114,(R Z4845 u120 120),Z1114,Z1114⟩,⟨Z1850,(R Z5532 u96 96),Z1850,Z1850⟩,⟨(R u113 Z2604 113),Z7061,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z389,Z4084,Z389,Z389⟩,⟨Z1304,Z4981,Z1304,Z1304⟩,⟨Z1974,Z5974,Z1974,Z1974⟩,⟨Z2893,(R Z7387 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z551,Z4319,Z551,Z551⟩,⟨Z1427,Z5133,Z1427,Z1427⟩,⟨Z2199,(R Z6470 u24 24),Z2199,Z2199⟩,⟨Z3351,(R (R Z7463 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3645,(R Z7637 u24 24),(R u65 Z127 65)⟩,⟨Z904,Z4758,Z904,Z904⟩,⟨Z1750,(R (R Z5348 u84 84) u120 120),Z1750,Z1750⟩,⟨(R (R Z2486 u80 80) u111 111),Z6856,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z290,Z3875,(R Z7781 u64 64),Z290⟩,⟨Z1137,Z4904,Z1137,Z1137⟩,⟨Z1866,(R Z5598 u96 96),Z1866,Z1866⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7188 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4138,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1351,(R Z5017 u120 120),Z1351,Z1351⟩,⟨(R (R u103 Z2028 103) u111 111),Z6138,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u60 Z3002 60),(R (R Z7412 u16 16) u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z573,(R Z4427 u96 96),Z573,Z573⟩,⟨(R u29 Z1471 29),(R Z5183 u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2235,Z6720,Z2235,Z2235⟩,⟨Z3413,(R (R (R Z7480 u16 16) u58 58) u80 80),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3489,(R Z7507 u24 24),(R u65 Z29 65)⟩,⟨(R Z612 u80 80),(R Z4535 u96 96),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1503 29),Z5223,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u42 Z2257 42),(R (R Z6788 u16 16) u80 80),(R u42 Z2257 42),(R u42 Z2257 42)⟩⟩,⟨⟨Z174,Z3718,(R (R Z7675 u24 24) u58 58),Z174⟩,⟨(R Z985 u84 84),(R Z4789 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1815,(R (R Z5408 u84 84) u120 120),Z1815,Z1815⟩,⟨Z2522,(R (R Z6936 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u103 Z330 103),(R Z4007 u96 96),(R Z7840 u58 58),(R u103 Z330 103)⟩,⟨Z1181,Z4931,Z1181,Z1181⟩,⟨Z1934,Z5675,Z1934,Z1934⟩,⟨(R u62 Z2754 62),Z7258,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z507 u106 106),Z4195,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1388,(R Z5076 u84 84),Z1388,Z1388⟩,⟨(R u103 Z2060 103),(R (R Z6313 u16 16) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7434 u16 16) u80 80),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3542,Z7533,(R u65 Z62 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z4602,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1564 29),Z5249,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z6815 u58 58),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩⟩,⟨⟨(R u65 Z226 65),Z3767,Z7733,(R u65 Z226 65)⟩,⟨(R u29 Z1050 29),Z4821,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1833,Z5467,Z1833,Z1833⟩,⟨(R u113 Z2558 113),Z6955,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z354,Z4056,Z354,Z354⟩,⟨(R (R Z1250 u84 84) u120 120),Z4960,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1962,Z5756,Z1962,Z1962⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R (R Z7304 u16 16) u58 58) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z536,(R Z4240 u120 120),Z536,Z536⟩,⟨Z1414,Z5110,Z1414,Z1414⟩,⟨(R Z2133 u106 106),Z6374,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3319,(R (R (R Z7450 u16 16) u58 58) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3616,(R (R Z7577 u24 24) u64 64),(R u1 Z99 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4738,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5298,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6840,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨Z275,Z3841,(R Z7756 u58 58),Z275⟩,⟨(R Z1121 u24 24),(R Z4854 u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1854,(R (R Z5538 u96 96) u120 120),Z1854,Z1854⟩,⟨(R u113 Z2614 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z398,Z4101,Z398,Z398⟩,⟨Z1318,(R Z4987 u120 120),Z1318,Z1318⟩,⟨(R u103 Z2006 103),Z6006,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2928 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z557,Z4334,Z557,Z557⟩,⟨(R u60 Z1431 60),(R Z5142 u96 96),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2212,Z6518,Z2212,Z2212⟩,⟨Z3359,(R (R Z7468 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z139,Z3656,(R Z7645 u24 24),Z139⟩,⟨Z926,(R Z4764 u120 120),Z926,Z926⟩,⟨(R Z1759 u106 106),(R Z5357 u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2505 49),(R Z6862 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z294,Z3879,Z7797,Z294⟩,⟨Z1142,Z4908,Z1142,Z1142⟩,⟨Z1870,(R (R Z5604 u96 96) u120 120),Z1870,Z1870⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z7193 u16 16) u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z459,(R Z4146 u96 96),Z459,Z459⟩,⟨Z1356,Z5042,Z1356,Z1356⟩,⟨Z2042,Z6182,Z2042,Z2042⟩,⟨(R u60 Z3009 60),(R (R Z7417 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z580,(R Z4454 u120 120),Z580,Z580⟩,⟨(R u29 Z1477 29),(R Z5196 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2240 u111 111),(R (R Z6749 u16 16) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3433,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34940 ok34940)
