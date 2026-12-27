import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s38322 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 972854491231944716) (lf 57349)) (node (lf 1302683) (lf 900815587818102830) (lf 8560262128882793775160) (lf 1302683)) (node (lf 1564851) (lf 7896107275837910876200) (lf 1564851) (lf 1564851)) (node (lf 119311441666201) (lf 16846258284) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 40133852209159) (lf 3391797) (lf 82473304375316) (lf 40133852209159)) (node (lf 26940786663461) (lf 7895891089861657165840) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377247941) (lf 1008905279020580916) (lf 125908377247941) (lf 125908377247941)) (node (lf 106994141370981130044981282) (lf 891813891691561016) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 918828891648401540) (lf 3375457) (lf 13153894448) (lf 918828891648401540)) (node (lf 90673421238059478307651620) (lf 7822338300747308433424) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551710733) (lf 1062934733338279944) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976939) (lf 17181925622) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190661) (lf 918813493921603600) (lf 8707691955289546227748) (lf 99516071190661)) (node (lf 93091568025198314593337380) (lf 7379454321087469649950) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007239381) (lf 1130485979774369812) (lf 134705007239381) (lf 134705007239381)) (node (lf 8389566549) (lf 8560172030501967134728) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1597587) (lf 3244303) (lf 8560262104693537964044) (lf 1597587)) (node (lf 999886538786652302) (lf 1008911876090232867) (lf 8707908145663846449220) (lf 999886538786652302)) (node (lf 4094074925) (lf 8264952087519248678956) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 891802896575283236) (lf 2056413) (lf 2056413))) (node (node (lf 110511187370119) (lf 3375425) (lf 17181081620) (lf 110511187370119)) (node (lf 31339370061833) (lf 6420223621556246741008) (lf 31339370061833) (lf 31339370061833)) (node (lf 1035937878814244998) (lf 9298113881832055013440) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315726437) (lf 1130531062973005892) (lf 7315726437) (lf 7315726437))) (node (node (lf 96217938927759) (lf 3342697) (lf 16510287928) (lf 96217938927759)) (node (lf 61026184060967) (lf 7526983234382605828120) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886822541) (lf 747682759690207244) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484331) (lf 6789041405042750504968) (lf 16980484331) (lf 16980484331))) (node (node (lf 5838675991) (lf 900803493190197272) (lf 1098969576328527910) (lf 5838675991)) (node (lf 9002857885867424645268) (lf 7379508364282998194206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 47834326425623) (lf 1044920335634071572) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577872102) (lf 140753998249992) (lf 16577872102) (lf 16577872102)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 130851414065166) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 112163272900684) (lf 140753998757958) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 1008900880974069804) (lf 1581121) (lf 1581121)) (node (lf 16980353237) (lf 1130512369261789222) (lf 16980353237) (lf 16980353237))) (node (node (lf 7379454317793767399556) (lf 3293511) (lf 91269531746326) (lf 7379454317793767399556)) (node (lf 128104447385737) (lf 7822194185559232315408) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512069) (lf 8265105227498765598796) (lf 13490512069) (lf 13490512069)) (node (lf 16443547845) (lf 1130534361642156102) (lf 16443547845) (lf 16443547845))) (node (node (lf 1225005488064806924) (lf 3424633) (lf 127557845188696) (lf 1225005488064806924)) (node (lf 1071961176664227982) (lf 783709903281045528) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843401) (lf 1130534357749841932) (lf 1843401) (lf 1843401)) (node (lf 7449927727) (lf 107761266884616) (lf 7449927727) (lf 7449927727))) (node (node (lf 963857191877664914) (lf 918821190502998046) (lf 882806686598234160) (lf 963857191877664914)) (node (lf 3825541145) (lf 954849988058923038) (lf 3825541145) (lf 3825541145)) (node (lf 118211661586583) (lf 882790749182656534) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 1153002877862707212) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617434119) (lf 3326247) (lf 140747018207246) (lf 2617434119)) (node (lf 3154452519) (lf 1008923970718318659) (lf 3154452519) (lf 3154452519)) (node (lf 614467) (lf 963865983540903982) (lf 614467) (lf 614467)) (node (lf 14967038111) (lf 108862053597232) (lf 14967038111) (lf 14967038111))) (node (node (lf 42334217707533) (lf 3391829) (lf 107763145932836) (lf 42334217707533)) (node (lf 11745452171) (lf 8264952072126085890064) (lf 11745452171) (lf 11745452171)) (node (lf 15638143177) (lf 16845438984) (lf 15638143177) (lf 15638143177)) (node (lf 16040911047) (lf 1130534363923857512) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161207443) (lf 3473791) (lf 2097398) (lf 14161207443)) (node (lf 11215908654132547092496) (lf 7822320290746845429784) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 46734814781461) (lf 1130504671069667342) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753462198504) (lf 7969741112153366380552) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10330573028832560988168) (lf 878297596391964716) (lf 135254426452016) (lf 10330573028832560988168)) (node (lf 106115288604825) (lf 7527055300772736909352) (lf 106115288604825) (lf 106115288604825)) (node (lf 53332287348761) (lf 16845668388) (lf 53332287348761) (lf 53332287348761)) (node (lf 25636487262) (lf 6125057699778824273932) (lf 25636487262) (lf 25636487262))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 8707691942095406694412) (lf 77978150488493595035746308)) (node (lf 19059081228) (lf 1008901980485607470) (lf 1108019661100711992) (lf 19059081228)) (node (lf 1466539) (lf 1008898681950814248) (lf 1466539) (lf 1466539)) (node (lf 1008925627905638600) (lf 16846323828) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 40134926016521) (lf 3522869) (lf 8559964871516177481748) (lf 40134926016521)) (node (lf 31339370061863) (lf 6346391609265000529936) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670170696942895236) (lf 7527172407557188288576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 1130531062167699512) (lf 1876163) (lf 1876163))) (node (node (lf 43432789811215) (lf 3490145) (lf 15838576688) (lf 43432789811215)) (node (lf 130304812884133) (lf 963849490866487312) (lf 130304812884133) (lf 130304812884133)) (node (lf 1495254455082893324) (lf 1130537656016338952) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16040943819) (lf 6051162634893771505672) (lf 16040943819) (lf 16040943819))) (node (node (lf 810731505810817156) (lf 954842291477438480) (lf 8707755005684329529380) (lf 810731505810817156)) (node (lf 134702591025331) (lf 8264898036627138740254) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771093) (lf 1130493676355878932) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329169461) (lf 8560181037701221892104) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1409359877) (lf 3195157) (lf 1153049057351761932) (lf 1409359877)) (node (lf 303139) (lf 918844280247222339) (lf 1153052359644790852) (lf 303139)) (node (lf 8389107757) (lf 7822284272944942678060) (lf 8389107757) (lf 8389107757)) (node (lf 2056415) (lf 1044925283906158628) (lf 2056415) (lf 2056415))) (node (node (lf 110510650499205) (lf 3506497) (lf 7231952420594004721684) (lf 110510650499205)) (node (lf 89462576903014139050622984) (lf 7527028265980833103888) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 48933166964805) (lf 9298077857433082495048) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693637) (lf 1130534361507938372) (lf 7315693637) (lf 7315693637))) (node (node (lf 711647915559436422) (lf 3309933) (lf 127556503011396) (lf 711647915559436422)) (node (lf 61026049777679) (lf 6641584554839210524696) (lf 61026049777679) (lf 61026049777679)) (node (lf 61029271330887) (lf 1130504670935449612) (lf 61029271330887) (lf 61029271330887)) (node (lf 16980484325) (lf 8559928836122088685576) (lf 16980484325) (lf 16980484325))) (node (node (lf 2080563207) (lf 107212584894488) (lf 1107986674543427622) (lf 2080563207)) (node (lf 3422871575) (lf 7379562407478526738462) (lf 3422871575) (lf 3422871575)) (node (lf 12617996333166656798742) (lf 1071941933398343700) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 135805928259798) (lf 7231763265011608305676) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 11074183301) (lf 3490079) (lf 6125057700878335901710) (lf 11074183301)) (node (lf 125905692598437) (lf 963882483530252364) (lf 1108013066178330712) (lf 125905692598437)) (node (lf 175926223011888) (lf 810743595673223214) (lf 175926223011888) (lf 175926223011888)) (node (lf 6510338135) (lf 1130531060959739942) (lf 6510338135) (lf 6510338135))) (node (node (lf 9597722763) (lf 3375437) (lf 118757322850326) (lf 9597722763)) (node (lf 1044928033423917192) (lf 7084333429808762830864) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14564270279) (lf 1135030259721961550) (lf 14564270279) (lf 14564270279)) (node (lf 1892455) (lf 140754334302278) (lf 1892455) (lf 1892455))) (node (node (lf 9731956877) (lf 3219847) (lf 17181638744) (lf 9731956877)) (node (lf 26941189365777) (lf 7084360455804573614104) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728595) (lf 138005219213324) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 129751499767816) (lf 16040911023) (lf 16040911023))) (node (node (lf 1253401) (lf 963857187447791646) (lf 135252278706224) (lf 1253401)) (node (lf 35737953542169) (lf 9298113863140357341214) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061571270) (lf 972862741730230294) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224719085) (lf 91268860657676) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10134560903) (lf 3391789) (lf 1153022669206519822) (lf 10134560903)) (node (lf 6912598055) (lf 1135030262339436640) (lf 6912598055) (lf 6912598055)) (node (lf 1663171) (lf 8265105211006091182126) (lf 1663171) (lf 1663171)) (node (lf 23623114840) (lf 127553751547952) (lf 23623114840) (lf 23623114840))) (node (node (lf 95117487743115) (lf 3359063) (lf 130852890460196) (lf 95117487743115)) (node (lf 26941055131685) (lf 864770298527350800) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262138234951729288) (lf 1130494775062216712) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 138005219967080) (lf 15503777959) (lf 15503777959))) (node (node (lf 1677893651) (lf 112163272884259) (lf 8560036937906308562980) (lf 1677893651)) (node (lf 942131) (lf 7822338305145354944536) (lf 942131) (lf 942131)) (node (lf 64327403610133) (lf 1130512367651176462) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896691) (lf 828737101985349640) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094462601) (lf 918828887084204067) (lf 1071986461069115440) (lf 101715094462601)) (node (lf 101716906541208) (lf 7084360464600666636328) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510288981) (lf 2056240) (lf 6510288981) (lf 6510288981)) (node (lf 17248821441) (lf 7305649320498383061004) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1335429) (lf 3457291) (lf 7969876222341210996748) (lf 1335429)) (node (lf 1302559) (lf 918841538447507508) (lf 8781541999571487998020) (lf 1302559)) (node (lf 2056363) (lf 9298167911833444024360) (lf 2056363) (lf 2056363)) (node (lf 1008925627771322520) (lf 2097403) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 79791760605864921497911300) (lf 3473719) (lf 101165002326036) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 7379409277394614468624) (lf 57728185999399) (lf 57728185999399)) (node (lf 43435608825863) (lf 8265042170506912530496) (lf 43435608825863) (lf 43435608825863)) (node (lf 1892547) (lf 1130537659237564472) (lf 1892547) (lf 1892547))) (node (node (lf 43433863536647) (lf 3228003) (lf 2097200) (lf 43433863536647)) (node (lf 1062944631225090188) (lf 8265096187314162008080) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980237) (lf 698139315498287116) (lf 13758980237) (lf 13758980237)) (node (lf 68726792478797) (lf 7305541231908302716936) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 954862087049461892) (lf 1008885487810928656) (lf 1153040262869221412) (lf 954862087049461892)) (node (lf 134702591025317) (lf 7822194193255813709854) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406084) (lf 137998641790996) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664461493) (lf 8781623031379431981064) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2483134469) (lf 3424537) (lf 91268994875406) (lf 2483134469)) (node (lf 1351843) (lf 954873077803057219) (lf 9002983994349209714758) (lf 1351843)) (node (lf 16980123837) (lf 900814488709169196) (lf 16980123837) (lf 16980123837)) (node (lf 1728667) (lf 1130537657895387172) (lf 1728667) (lf 1728667))) (node (node (lf 110511187435657) (lf 3195205) (lf 9002839851673342902292) (lf 110511187435657)) (node (lf 101716168335525) (lf 8264898028930557345808) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166964745) (lf 7896161336625625464904) (lf 48933166964745) (lf 48933166964745)) (node (lf 6778560549) (lf 140754334285892) (lf 6778560549) (lf 6778560549))) (node (node (lf 783713206178758790) (lf 3244399) (lf 16510386244) (lf 783713206178758790)) (node (lf 11142328842871013425166) (lf 8264898033328603856920) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 12322848423038629232654) (lf 1130512367516958732) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 15906480301) (lf 7969660047360073564168) (lf 15906480301) (lf 15906480301))) (node (node (lf 118207768879251) (lf 1008913529116033048) (lf 8560262118987189125158) (lf 118207768879251)) (node (lf 1515577) (lf 8265006123018195828766) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 140754333892628) (lf 119311441748119) (lf 119311441748119)) (node (lf 7047159865) (lf 8707502790911056789516) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1105927) (lf 3227941) (lf 1153012773601722382) (lf 1105927)) (node (lf 99517413499013) (lf 1135019264605519939) (lf 1108016364713263192) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 864786791201767470) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6376054863) (lf 1130534359494672422) (lf 6376054863) (lf 6376054863))) (node (node (lf 13624500363) (lf 3490125) (lf 7305658333195195957270) (lf 13624500363)) (node (lf 3154485291) (lf 7895990169053459496976) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125705) (lf 698134917183275016) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927751) (lf 1071975468972752984) (lf 7449927751) (lf 7449927751))) (node (node (lf 1204243) (lf 3441021) (lf 16510681192) (lf 1204243)) (node (lf 35737416605737) (lf 9297969744653746339864) (lf 35737416605737) (lf 35737416605737)) (node (lf 102158438002440724053245970) (lf 698140415144149006) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1958125) (lf 17180983304) (lf 1958125) (lf 1958125))) (node (node (lf 31337759301641) (lf 774711505823563816) (lf 1098986069003108400) (lf 31337759301641)) (node (lf 3825639449) (lf 6641602578033813061672) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061472918) (lf 1130533258909286422) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345131196) (lf 108861046964236) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11208351879) (lf 3506479) (lf 7969885230639977381902) (lf 11208351879)) (node (lf 127004935774343) (lf 6346364587667236257808) (lf 127004935774343) (lf 127004935774343)) (node (lf 42336097181701) (lf 8265006135112823734324) (lf 42336097181701) (lf 42336097181701)) (node (lf 17248821469) (lf 130852286480432) (lf 17248821469) (lf 17248821469))) (node (node (lf 112709673787525) (lf 3211609) (lf 101166210285606) (lf 112709673787525)) (node (lf 59926403964965) (lf 9298023783451228373008) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302214667) (lf 882790748243132424) (lf 5302214667) (lf 5302214667)) (node (lf 7047258153) (lf 1099008061853302892) (lf 7047258153) (lf 7047258153))) (node (node (lf 5704458261) (lf 774698305241579536) (lf 828752495148138532) (lf 5704458261)) (node (lf 1482805) (lf 1008889885857792024) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486623764) (lf 1130531059349127182) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577880243) (lf 135249057415176) (lf 16577880243) (lf 16577880243))) (node (node (lf 119307280490633) (lf 107213927071788) (lf 7305793459875714990136) (lf 119307280490633)) (node (lf 499755) (lf 9297969753449839362088) (lf 499755) (lf 499755)) (node (lf 5973385241) (lf 16845930564) (lf 5973385241) (lf 5973385241)) (node (lf 3195139) (lf 1153011673955860492) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 7969885229540465754124) (lf 1335431)) (node (lf 1288081172555022350) (lf 918839882200670272) (lf 8707836088069808390212) (lf 1288081172555022350)) (node (lf 4362575925) (lf 7822203208151649861676) (lf 4362575925) (lf 4362575925)) (node (lf 190221820510282) (lf 828752501791981604) (lf 190221820510282) (lf 190221820510282))) (node (node (lf 84122371432583) (lf 3473723) (lf 127553281785876) (lf 84122371432583)) (node (lf 57727649128485) (lf 7895918111459421437968) (lf 57727649128485) (lf 57727649128485)) (node (lf 98531217821735768159698950) (lf 1008911876090347584) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990851) (lf 1130512371275055172) (lf 1990851) (lf 1990851))) (node (node (lf 87420906365067) (lf 3178857) (lf 127555697705016) (lf 87420906365067)) (node (lf 1433647) (lf 9298167898639304491024) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 10403020812) (lf 14832738501) (lf 14832738501)) (node (lf 13429788191944845590572) (lf 78074452492296) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2080579607) (lf 878296495538143256) (lf 1153055656032239652) (lf 2080579607)) (node (lf 9002857885867424759972) (lf 783713201815928862) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 891797948303196180) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513849524) (lf 9003074032256896827400) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 4630814725) (lf 3440925) (lf 108861181181966) (lf 4630814725)) (node (lf 1351717) (lf 1008916280780783688) (lf 1108013064970371142) (lf 1351717)) (node (lf 12953575599) (lf 7822338316140471222316) (lf 12953575599) (lf 12953575599)) (node (lf 15101305045) (lf 1130504672680280102) (lf 15101305045) (lf 15101305045))) (node (node (lf 7379382255801213173892) (lf 3342661) (lf 8560172037099036901396) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 7084324422609508073488) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259970569) (lf 9298122893429356281928) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 1130531063107223622) (lf 15638241445) (lf 15638241445))) (node (node (lf 26939175854089) (lf 3506547) (lf 129755660517446) (lf 26939175854089)) (node (lf 855780147877691534) (lf 7527046284777389129752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13758963857) (lf 1130531059214909452) (lf 13758963857) (lf 13758963857)) (node (lf 1957999) (lf 90169080578056) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532435) (lf 864777994370547742) (lf 1153040263003439142) (lf 118208171532435)) (node (lf 466997) (lf 8265042151815214858270) (lf 466997) (lf 466997)) (node (lf 135804250415303) (lf 747682760361295894) (lf 135804250415303) (lf 135804250415303)) (node (lf 206715166064696) (lf 6051198665889813790732) (lf 206715166064696) (lf 206715166064696)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 972855590743572494) (lf 4764803079)) (node (lf 8412490009117514285188) (lf 123158389325902) (lf 1153055660595642472) (lf 8412490009117514285188)) (node (lf 140750441906360) (lf 8265042160611307880494) (lf 140750441906360) (lf 140750441906360)) (node (lf 6375989279) (lf 101165472088112) (lf 6375989279) (lf 6375989279))) (node (node (lf 3020005387) (lf 3457359) (lf 140753998364694) (lf 3020005387)) (node (lf 7181033515) (lf 7527082309176361648144) (lf 7181033515) (lf 7181033515)) (node (lf 13490495625) (lf 698139315229851656) (lf 13490495625) (lf 13490495625)) (node (lf 16577798375) (lf 140754334449752) (lf 16577798375) (lf 16577798375))) (node (node (lf 10134659219) (lf 3359103) (lf 16510730350) (lf 10134659219)) (node (lf 11215908654132681343016) (lf 7822284261949826400280) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16309215443) (lf 738675560569667598) (lf 16309215443) (lf 16309215443)) (node (lf 17248919785) (lf 1153011673687425032) (lf 17248919785) (lf 17248919785))) (node (node (lf 48932092846101) (lf 92364211552291) (lf 1044953867785797680) (lf 48932092846101)) (node (lf 3825541145) (lf 774711500119310376) (lf 3825541145) (lf 3825541145)) (node (lf 48934106603593) (lf 1130537656955863062) (lf 48934106603593) (lf 48934106603593)) (node (lf 25636487262) (lf 130851279847436) (lf 25636487262) (lf 25636487262)))) (node (node (node (lf 13356032135) (lf 3244337) (lf 8781623034677966864398) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 7379382255796850196496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681079912863791333380) (lf 8265042163909842763828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 16846340144) (lf 876645) (lf 876645))) (node (node (lf 918813498284261508) (lf 3473755) (lf 130853024677926) (lf 918813498284261508)) (node (lf 59926672416805) (lf 7896107262643771342864) (lf 59926672416805) (lf 59926672416805)) (node (lf 1053954476615417994) (lf 972862740790706184) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257833) (lf 138005220016238) (lf 15638257833) (lf 15638257833))) (node (node (lf 83418980840614172431630340) (lf 900809545336029200) (lf 1098968476816900132) (lf 83418980840614172431630340)) (node (lf 64325255864357) (lf 9298167903037351002136) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530389) (lf 135250333253646) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566579) (lf 8560117987306438590472) (lf 8389566579) (lf 8389566579))) (node (node (lf 972861642219094152) (lf 1008900885470511148) (lf 1153029269094957112) (lf 972861642219094152)) (node (lf 1548467) (lf 8265006128515753967656) (lf 1548467) (lf 1548467)) (node (lf 123709622509781) (lf 16846094424) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326211) (lf 8707610877302113878028) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 1044912086343614476) (lf 90117)) (node (lf 1269907) (lf 900827139535339566) (lf 1108004267937693752) (lf 1269907)) (node (lf 1564843) (lf 8265042157312772997160) (lf 1564843) (lf 1564843)) (node (lf 123709622493385) (lf 15973179502) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 40133852209157) (lf 3424565) (lf 6124994653782087483412) (lf 40133852209157)) (node (lf 31338833174565) (lf 8264825971336519286800) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172896167502018) (lf 8265096207105371308084) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 1130512370469748792) (lf 1892581) (lf 1892581))) (node (node (lf 1171471) (lf 3408225) (lf 13288128560) (lf 1171471)) (node (lf 90673421238059478307651596) (lf 7896125277042280857616) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551661581) (lf 1130533257969762312) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 5239505895649074839560) (lf 7315742763) (lf 7315742763))) (node (node (lf 117108257235077) (lf 918841536031588368) (lf 1107986674409209892) (lf 117108257235077)) (node (lf 93091568025198314593337364) (lf 7527028273677414498334) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510599237781) (lf 10403086356) (lf 121510599237781) (lf 121510599237781)) (node (lf 8389566517) (lf 8707745983091911983112) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 7158066364012550996100) (lf 3457297) (lf 8707836057283482812428) (lf 7158066364012550996100)) (node (lf 999903581552459926) (lf 1008911880586788928) (lf 8781695121958818873412) (lf 999903581552459926)) (node (lf 499765) (lf 7379562415175108132908) (lf 499765) (lf 499765)) (node (lf 1810587) (lf 1130512369127571492) (lf 1810587) (lf 1810587))) (node (node (lf 110512261111943) (lf 3408193) (lf 9002758786880050085908) (lf 110512261111943)) (node (lf 57728186064937) (lf 6641584550441164013584) (lf 57728186064937) (lf 57728186064937)) (node (lf 8486466154191170060422) (lf 8265105220901695832128) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 1062957274601717828) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938911371) (lf 3178861) (lf 17181376568) (lf 96217938911371)) (node (lf 61026184060943) (lf 711652309242986520) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854107422429315212) (lf 1130494775330652172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726061) (lf 7231763262812585050120) (lf 15906726061) (lf 15906726061))) (node (node (lf 2080563219) (lf 900827138058944536) (lf 135251070681126) (lf 2080563219)) (node (lf 3825623079) (lf 7822230222052832739358) (lf 3825623079) (lf 3825623079)) (node (lf 12617996333166656897094) (lf 1130531059751780372) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 16577872086) (lf 78074720927756) (lf 16577872086) (lf 16577872086)))) (node (node (node (lf 10000375941) (lf 3408159) (lf 134149948997646) (lf 10000375941)) (node (lf 88255274414891845003001860) (lf 954875276826345539) (lf 8707908156658962727000) (lf 88255274414891845003001860)) (node (lf 1441187618913452080) (lf 8265096202707324796972) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16980353229) (lf 972868789379727398) (lf 16980353229) (lf 16980353229))) (node (node (lf 1006739467) (lf 3342663) (lf 10066722838) (lf 1006739467)) (node (lf 128105521160329) (lf 7895981161854204739600) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502125765) (lf 9298167931624653324364) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547813) (lf 1130537660177088582) (lf 16443547813) (lf 16443547813))) (node (node (lf 1225005488064806920) (lf 3449251) (lf 129756868477016) (lf 1225005488064806920)) (node (lf 8781505959233624260750) (lf 7895990173451506008088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1646737) (lf 1098963530625744908) (lf 1646737) (lf 1646737)) (node (lf 7449731119) (lf 108860778528776) (lf 7449731119) (lf 7449731119))) (node (node (lf 963853893275631750) (lf 918841536971112478) (lf 1044936275599491120) (lf 963853893275631750)) (node (lf 466985) (lf 1008893184392675358) (lf 466985) (lf 466985)) (node (lf 135804116164759) (lf 1130511268676403222) (lf 135804116164759) (lf 135804116164759)) (node (lf 208915598835772) (lf 675616913140924428) (lf 208915598835772) (lf 208915598835772)))) (node (node (node (lf 4764917767) (lf 3375401) (lf 7231952417295469838350) (lf 4764917767)) (node (lf 6912548903) (lf 1008923977362178134) (lf 6912548903) (lf 6912548903)) (node (lf 680003) (lf 1008901980485697582) (lf 680003) (lf 680003)) (node (lf 193520556818520) (lf 138001997414448) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 5167489029) (lf 3424597) (lf 108862657576996) (lf 5167489029)) (node (lf 15772016811) (lf 9297969740255699828752) (lf 15772016811) (lf 15772016811)) (node (lf 14564270217) (lf 738675560167014408) (lf 14564270217) (lf 14564270217)) (node (lf 16040911015) (lf 1099005862830047336) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161436819) (lf 3506559) (lf 747687701318516772) (lf 14161436819)) (node (lf 1466419) (lf 8265042148516679974936) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 882790748645785614) (lf 64327135158293) (lf 64327135158293)) (node (lf 1990771) (lf 8560036922513145774088) (lf 1990771) (lf 1990771))) (node (node (lf 10330573028832560971784) (lf 810742495423397932) (lf 140751984590896) (lf 10330573028832560971784)) (node (lf 864792845361676440) (lf 783718699374067752) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 5973401673) (lf 11141341222) (lf 5973401673) (lf 5973401673)) (node (lf 17249050849) (lf 738667307924226060) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1106053) (lf 3227913) (lf 1107986672798597132) (lf 1106053)) (node (lf 19059408916) (lf 1008913530592428078) (lf 140753998643256) (lf 19059408916)) (node (lf 1466523) (lf 8265096200508301541416) (lf 1466523) (lf 1466523)) (node (lf 1008925627905638552) (lf 2015387) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 40134926082057) (lf 3359031) (lf 90169885884436) (lf 40134926082057)) (node (lf 26940786663433) (lf 6420178585559972954128) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172895966150788) (lf 900825483825446976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 1130533261190987832) (lf 1876131) (lf 1876131))) (node (node (lf 43433863553039) (lf 3514795) (lf 15972810800) (lf 43433863553039)) (node (lf 130303739076749) (lf 1008885487811280912) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124496039062568972) (lf 138005219180552) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15772246187) (lf 6124949611188743929864) (lf 15772246187) (lf 15772246187))) (node (node (lf 954846693886673028) (lf 954870333050617872) (lf 8560262117887677497380) (lf 954846693886673028)) (node (lf 134702322573477) (lf 7084324430306089467934) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206597) (lf 747682760227078164) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576213) (lf 1153030365385375752) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 1153051256375050252) (lf 2483101701)) (node (lf 319523) (lf 918844288233209928) (lf 1153055658179723332) (lf 319523)) (node (lf 1024061) (lf 8265006130714777223212) (lf 1024061) (lf 1024061)) (node (lf 1826971) (lf 1062939682415673380) (lf 1826971) (lf 1826971))) (node (node (lf 92919001325701) (lf 3522881) (lf 7305739396888977145876) (lf 92919001325701)) (node (lf 89464347826477860678582308) (lf 756683907470262288) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57729259987013) (lf 954873077803106376) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 1130537660042870852) (lf 7315693605) (lf 7315693605))) (node (node (lf 783705509597364358) (lf 3342701) (lf 129755526299716) (lf 783705509597364358)) (node (lf 11142049619144025096206) (lf 7084306412609045069848) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 52232104501263) (lf 882790748511567884) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906676909) (lf 8781289765007005958152) (lf 15906676909) (lf 15906676909))) (node (node (lf 5838725143) (lf 954846689523949592) (lf 1153022670817132582) (lf 5838725143)) (node (lf 170428060811302) (lf 7527136360068471586846) (lf 170428060811302) (lf 170428060811302)) (node (lf 12617996332616565440534) (lf 1130534358286712852) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7852597337) (lf 7305550241306580729868) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 13221666949) (lf 3522847) (lf 747675606690611214) (lf 13221666949)) (node (lf 99517145063557) (lf 1008918477656555596) (lf 1153049062452035672) (lf 99517145063557)) (node (lf 175926222979120) (lf 8264952088618760306734) (lf 175926222979120) (lf 175926222979120)) (node (lf 6510338127) (lf 1062940781927301158) (lf 6510338127) (lf 6510338127))) (node (node (lf 13624254603) (lf 3391821) (lf 127553416003606) (lf 13624254603)) (node (lf 1044936279962468488) (lf 7379481334988652527632) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15638012103) (lf 8265105231896812109908) (lf 15638012103) (lf 15638012103)) (node (lf 7449944167) (lf 1044953871208480856) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731956873) (lf 3375485) (lf 129757942218856) (lf 9731956873)) (node (lf 35737416622121) (lf 7379508360984463310872) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167571) (lf 140747891376140) (lf 5839167571) (lf 5839167571)) (node (lf 131407344877742) (lf 130851011411976) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13745439023113) (lf 1008893184392585246) (lf 140749836845104) (lf 13745439023113)) (node (lf 4362543157) (lf 8265105202209998159902) (lf 4362543157) (lf 4362543157)) (node (lf 8191327264458147414166) (lf 1130522263792844822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224719069) (lf 9395634188) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11208302727) (lf 3457325) (lf 7305793436785970806798) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 1135030264486920288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 9298167915131978907694) (lf 1728707) (lf 1728707)) (node (lf 15101321433) (lf 138004279394352) (lf 15101321433) (lf 15101321433))) (node (node (lf 112709673787531) (lf 3408215) (lf 16510124068) (lf 112709673787531)) (node (lf 26941055131661) (lf 7822284257551779889168) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 85221278351368) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 140754334580840) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3556941843) (lf 123158389325859) (lf 9002758795676143108132) (lf 3556941843)) (node (lf 12148170899) (lf 7896125281440327368728) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 972862741193359374) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 882780298319101960) (lf 16443662547) (lf 16443662547))) (node (node (lf 119307280507017) (lf 918828892922937388) (lf 140753461166128) (lf 119307280507017)) (node (lf 105565532782744) (lf 7379508369780556333096) (lf 105565532782744) (lf 105565532782744)) (node (lf 53332287332377) (lf 12349300792) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304157438144) (lf 7969732107153134878732) (lf 141304157438144) (lf 141304157438144))))) (node (node (node (node (lf 1597573) (lf 3490059) (lf 8560172032700990390284) (lf 1597573)) (node (lf 157232243326990) (lf 1008905279020490804) (lf 1107994373138202692) (lf 157232243326990)) (node (lf 2056347) (lf 6641611587432091074604) (lf 2056347) (lf 2056347)) (node (lf 778323) (lf 747687708499165220) (lf 778323) (lf 778323))) (node (node (lf 79791760605869319544422404) (lf 3359035) (lf 107762072190996) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 7526983229984559317008) (lf 57727112241161) (lf 57727112241161)) (node (lf 47834057990151) (lf 9298059838636526469184) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892515) (lf 138005219573816) (lf 1892515) (lf 1892515))) (node (node (lf 43433863667727) (lf 3260771) (lf 107764488110136) (lf 43433863667727)) (node (lf 1062952877763674252) (lf 9298113855443775946768) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871749) (lf 1130484879725854732) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792429645) (lf 7969624018563054534664) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 954862087250813060) (lf 1008885487811190800) (lf 9003056033251550101540) (lf 954862087250813060)) (node (lf 134702591025301) (lf 8264916051025648255006) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117540287063797563540) (lf 1130504671472320532) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664330421) (lf 1153040260990173192) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630618117) (lf 3490073) (lf 9529851918) (lf 4630618117)) (node (lf 1368227) (lf 954873085252239432) (lf 1108004268877217862) (lf 1368227)) (node (lf 12685058221) (lf 8265042159511796252716) (lf 12685058221) (lf 12685058221)) (node (lf 2056395) (lf 135250937339940) (lf 2056395) (lf 2056395))) (node (node (lf 110512261177481) (lf 3227973) (lf 1107986673335468052) (lf 110512261177481)) (node (lf 92919941079177) (lf 9297915697060171284496) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 8265096218100487585864) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 972886381565771846) (lf 15906709733) (lf 15906709733))) (node (node (lf 1187857) (lf 3285391) (lf 17181474884) (lf 1187857)) (node (lf 11142328842320922066958) (lf 9297915701458217795608) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12322920488879339945998) (lf 972862741059141644) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104127590573) (lf 82472499068936) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 87421443301511) (lf 1134990677303123992) (lf 8707836071577133973542) (lf 87421443301511)) (node (lf 4362543157) (lf 9298023791147809767454) (lf 4362543157) (lf 4362543157)) (node (lf 122610110881991) (lf 10403102742) (lf 122610110881991) (lf 122610110881991)) (node (lf 206715971502136) (lf 1107963583054069772) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 828740400520232974) (lf 1006706695)) (node (lf 125906229502117) (lf 117653516173379) (lf 1153052360986968152) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 7822284274044454305838) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 778327) (lf 1130537658029604902) (lf 778327) (lf 778327))) (node (node (lf 7453250302387237781643) (lf 3539277) (lf 8560181045397803286550) (lf 7453250302387237781643)) (node (lf 3020251147) (lf 8264925050528321617936) (lf 3020251147) (lf 3020251147)) (node (lf 128106595147913) (lf 1130480481410842632) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 1130534362850115672) (lf 7449927719) (lf 7449927719))) (node (node (lf 1543675923) (lf 3473789) (lf 17181769832) (lf 1543675923)) (node (lf 26941055115281) (lf 7379562404179991855128) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430150867) (lf 1130485979371716622) (lf 14430150867) (lf 14430150867)) (node (lf 17248936169) (lf 738665108900970504) (lf 17248936169) (lf 17248936169))) (node (node (lf 48929945346057) (lf 878296496611885096) (lf 140750642249776) (lf 48929945346057)) (node (lf 35737953443865) (lf 7084324435803647606824) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798001593970114710) (lf 1071941933532561430) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345000124) (lf 118756651761676) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355835527) (lf 3522863) (lf 8560181040999756775438) (lf 13355835527)) (node (lf 127005338427527) (lf 6420151563962208682000) (lf 127005338427527) (lf 127005338427527)) (node (lf 55531042086981) (lf 9298023803242437673012) (lf 55531042086981) (lf 55531042086981)) (node (lf 17248821465) (lf 138004682096688) (lf 17248821465) (lf 17248821465))) (node (node (lf 112711552868493) (lf 3359067) (lf 107763280150566) (lf 112711552868493)) (node (lf 59926403964941) (lf 7527172381168909221904) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772262603) (lf 1130511267736879112) (lf 15772262603) (lf 15772262603)) (node (lf 7047028777) (lf 1130537662727225452) (lf 7047028777) (lf 7047028777))) (node (node (lf 46732801155093) (lf 878296495001272336) (lf 891802890870849572) (lf 46732801155093)) (node (lf 64324987412517) (lf 1134990677303214104) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308436063486509076) (lf 1062934733740933134) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16309182643) (lf 140746615554056) (lf 16309182643) (lf 16309182643))) (node (node (lf 119309428007061) (lf 954857684640227372) (lf 7969876246530466807864) (lf 119309428007061)) (node (lf 417835) (lf 7527136365566029725736) (lf 417835) (lf 417835)) (node (lf 6510288921) (lf 13288824902) (lf 6510288921) (lf 6510288921)) (node (lf 3219847) (lf 747674507178983436) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597575) (lf 3293453) (lf 8707754992490189996044) (lf 1597575)) (node (lf 105014031999119) (lf 105558351306816) (lf 8781623064364780814404) (lf 105014031999119)) (node (lf 4362575917) (lf 8264925065921484406828) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 1130504672546062372) (lf 1827037) (lf 1827037))) (node (node (lf 92918464454791) (lf 3506491) (lf 129752305074196) (lf 92918464454791)) (node (lf 31338833158153) (lf 8264852992934283558928) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023044231) (lf 1135012667535769664) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990819) (lf 972885282054144068) (lf 1990819) (lf 1990819))) (node (node (lf 96216999387275) (lf 3211625) (lf 129754720993336) (lf 96216999387275)) (node (lf 26941189349415) (lf 6420178589958019465240) (lf 26941189349415) (lf 26941189349415)) (node (lf 15906480325) (lf 16845471756) (lf 15906480325) (lf 15906480325)) (node (lf 13429720636300764741676) (lf 6051171642093026263048) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 47830836387863) (lf 878300893584719896) (lf 828753594659766310) (lf 47830836387863)) (node (lf 9002857885867424759956) (lf 7822203200455068467230) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834291348) (lf 1130512368053829652) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1103514964915290292) (lf 1153051256106614792) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 9463472261) (lf 3473693) (lf 118756785979406) (lf 9463472261)) (node (lf 29140078370853) (lf 1135017065582231619) (lf 1153049061244076102) (lf 29140078370853)) (node (lf 12953575583) (lf 7896125292435443646508) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 882796796832153638) (lf 15101305037) (lf 15101305037))) (node (node (lf 7379454313395251101828) (lf 3162439) (lf 9002893894868871446548) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 7379472327789397770256) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745161) (lf 9298167929425630068808) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443613413) (lf 1062958374113345606) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175837705) (lf 3252619) (lf 134153707094086) (lf 26939175837705)) (node (lf 1071961176664260774) (lf 8264916047727113371672) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1843405) (lf 1062934733606715404) (lf 1843405) (lf 1843405)) (node (lf 7449960527) (lf 91268592222216) (lf 7449960527) (lf 7449960527))) (node (node (lf 118208171532423) (lf 900806791724818462) (lf 9003056034351061729318) (lf 118208171532423)) (node (lf 4362543145) (lf 9298059819944828796958) (lf 4362543145) (lf 4362543145)) (node (lf 119311441649815) (lf 85222217875478) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072827) (lf 666609713886167052) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1543626759) (lf 3227943) (lf 1044913185855242254) (lf 1543626759)) (node (lf 8412526037914533249156) (lf 138546787237955) (lf 140753999036520) (lf 8412526037914533249156)) (node (lf 1597507) (lf 9298059828740921819182) (lf 1597507) (lf 1597507)) (node (lf 778271) (lf 138001057775664) (lf 778271) (lf 778271))) (node (node (lf 5167489035) (lf 3539279) (lf 91270471270436) (lf 5167489035)) (node (lf 11745468587) (lf 810727102998806544) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 1130484879457419272) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 1062977065811017832) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013707411) (lf 3383707) (lf 17181818990) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 7896071238244798824472) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134419) (lf 747682759824424974) (lf 14430134419) (lf 14430134419)) (node (lf 1941737) (lf 747672308155727880) (lf 1941737) (lf 1941737))) (node (node (lf 48932092846089) (lf 1008898686447255592) (lf 1062968266563715120) (lf 48932092846089)) (node (lf 106115288703145) (lf 8264916056523206393896) (lf 106115288703145) (lf 106115288703145)) (node (lf 5973401685) (lf 135250333319190) (lf 5973401685) (lf 5973401685)) (node (lf 3129454) (lf 134149814779916) (lf 3129454) (lf 3129454)))) (node (node (node (lf 1122313) (lf 3309873) (lf 1108004265119121422) (lf 1122313)) (node (lf 1035920284480454790) (lf 7526956208386795044880) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681115941660810297348) (lf 9298059832039456702516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 17181925424) (lf 876647) (lf 876647))) (node (node (lf 7527046280383705464964) (lf 3490139) (lf 16510140454) (lf 7527046280383705464964)) (node (lf 59926672416781) (lf 8265042144118633463824) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 1130522262853320712) (lf 1679437) (lf 1679437)) (node (lf 15638241449) (lf 140754334629998) (lf 15638241449) (lf 15638241449))) (node (node (lf 99516071190675) (lf 900799095143686160) (lf 135250936463396) (lf 99516071190675)) (node (lf 64325255864341) (lf 6346436652957855711262) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319301) (lf 138005219229710) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852679253) (lf 1153022668803866632) (lf 7852679253) (lf 7852679253))) (node (node (lf 972878684850667668) (lf 1008900880973979692) (lf 7969885253729721565240) (lf 972878684850667668)) (node (lf 1548459) (lf 9298023796645367906344) (lf 1548459) (lf 1548459)) (node (lf 119311441764553) (lf 15570526312) (lf 119311441764553) (lf 119311441764553)) (node (lf 3350935) (lf 1153012773467504652) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 135249325850636) (lf 90119)) (node (lf 1269899) (lf 918841538044854318) (lf 1153049060304551992) (lf 1269899)) (node (lf 1564827) (lf 9298059825442386935848) (lf 1564827) (lf 1564827)) (node (lf 123709622493337) (lf 16846274670) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 22541666230281) (lf 3473717) (lf 675621311187435540) (lf 22541666230281)) (node (lf 22542605918217) (lf 9297843639466133225488) (lf 22542605918217) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 8265105214304626065460) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 1130522266074546232) (lf 1925349) (lf 1925349))) (node (node (lf 25839664226311) (lf 3440993) (lf 14496235568) (lf 25839664226311)) (node (lf 95119232770189) (lf 8265060158517142978576) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495254455082893380) (lf 1071941932593037320) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16040960235) (lf 5460866824533992112136) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136316053) (lf 79170072240144) (lf 7969876235535350530084) (lf 117110136316053)) (node (lf 93091568025198314593222676) (lf 756691604051656734) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771141) (lf 16845537300) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852564533) (lf 1153029265873731592) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1089541) (lf 3490065) (lf 1153040261258608652) (lf 1089541)) (node (lf 999903581552459918) (lf 1008911876090257472) (lf 1153049061109858372) (lf 999903581552459918)) (node (lf 8389107765) (lf 7527136367765052981292) (lf 8389107765) (lf 8389107765)) (node (lf 1827027) (lf 972867689868099620) (lf 1827027) (lf 1827027))) (node (node (lf 84122371432581) (lf 3440961) (lf 1107976777730670612) (lf 84122371432581)) (node (lf 57727649128457) (lf 7084306408210998558736) (lf 57727649128457) (lf 57727649128457)) (node (lf 1035945575395639430) (lf 9298167925027583557696) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258181) (lf 1130533261996294212) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911367) (lf 3195245) (lf 108864805060676) (lf 96217938911367)) (node (lf 25841409253391) (lf 8264852997332330070040) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556295) (lf 85221546786828) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127639725) (lf 7305550239107557474312) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47830836371475) (lf 918817891968114712) (lf 140748628820006) (lf 47830836371475)) (node (lf 3825623063) (lf 8264952079822667284510) (lf 3825623063) (lf 3825623063)) (node (lf 103366625961301253300994070) (lf 1062934734143586324) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805928259798) (lf 6051171644292049518604) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 11074117765) (lf 3440927) (lf 16509943822) (lf 11074117765)) (node (lf 99517413531813) (lf 954875284275494988) (lf 8781695132953935151192) (lf 99517413531813)) (node (lf 1441187618913452080) (lf 8265105209906579554348) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1135030266232471756) (lf 1130522264866586662) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 5033271307) (lf 3408201) (lf 101165136543766) (lf 5033271307)) (node (lf 828755251310133384) (lf 8264916043329066860560) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128106595147973) (lf 1008922871206674510) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 135253219041350) (lf 15369543845) (lf 15369543845))) (node (node (lf 1225005488064790536) (lf 3539321) (lf 134154915053656) (lf 1225005488064790536)) (node (lf 26941189365801) (lf 8264925054926368129048) (lf 26941189365801) (lf 26941189365801)) (node (lf 1843345) (lf 1130537656284774412) (lf 1843345) (lf 1843345)) (node (lf 13503516619794991923246) (lf 118756383326216) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 963857191877664902) (lf 107212987547678) (lf 1062950674377408560) (lf 963857191877664902)) (node (lf 466969) (lf 1134993975838097438) (lf 466969) (lf 466969)) (node (lf 135804653068487) (lf 891797948437413910) (lf 135804653068487) (lf 135804653068487)) (node (lf 208915598770236) (lf 1153003977374351372) (lf 208915598770236) (lf 208915598770236)))) (node (node (node (lf 4765048839) (lf 3457321) (lf 7305739393590442262542) (lf 4765048839)) (node (lf 56627600613383) (lf 1135024762163740739) (lf 56627600613383) (lf 56627600613383)) (node (lf 1614019) (lf 1135002771931119662) (lf 1614019) (lf 1614019)) (node (lf 193520556818520) (lf 118757658394672) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 5167751181) (lf 3473749) (lf 127554355527716) (lf 5167751181)) (node (lf 15771984011) (lf 7379562399781945344016) (lf 15771984011) (lf 15771984011)) (node (lf 15638012041) (lf 1130493675550572552) (lf 15638012041) (lf 15638012041)) (node (lf 16577781959) (lf 1130537662458789992) (lf 16577781959) (lf 16577781959))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 6789149506826970382372) (lf 7748434236364146507923)) (node (lf 434227) (lf 9298059816646293913624) (lf 434227) (lf 434227)) (node (lf 64327403610181) (lf 1130511268139532302) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679251) (lf 1107976776925364232) (lf 7852679251) (lf 7852679251))) (node (node (lf 84122774184073) (lf 900814488306475052) (lf 1099005860212703280) (lf 84122774184073)) (node (lf 105565532881064) (lf 7822203205952626606120) (lf 105565532881064) (lf 105565532881064)) (node (lf 48934106505241) (lf 16845684774) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249050817) (lf 6789140486433576091660) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 1153022669072302092) (lf 1138821)) (node (lf 19059408908) (lf 1135014320159031342) (lf 7969885260326791331908) (lf 19059408908)) (node (lf 2056371) (lf 9298113868637915480104) (lf 2056371) (lf 2056371)) (node (lf 977398781112287384) (lf 2056438) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 79790579942186610048679940) (lf 3408183) (lf 91269397528596) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 6641539514444890226704) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630279) (lf 7822320312737077985344) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 1071957876786708536) (lf 1925351) (lf 1925351))) (node (node (lf 43432789794827) (lf 3162467) (lf 16375513136) (lf 43432789794827)) (node (lf 846771849111306380) (lf 1134986279256702992) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1495254455082844172) (lf 140754333794312) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 9224444023324234301610) (lf 630578717843881992) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954862087250813074) (lf 963849490866397200) (lf 8707836070477622345764) (lf 954862087250813074)) (node (lf 103916265447589) (lf 7379472335485979164702) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510330671253) (lf 1130494775867523092) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576181) (lf 8560262102494514708488) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630585349) (lf 3211543) (lf 81373390077966) (lf 4630585349)) (node (lf 352291) (lf 109956397858883) (lf 140753998741572) (lf 352291)) (node (lf 12953559221) (lf 9298023798844391161900) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 1130533259848810532) (lf 1728715) (lf 1728715))) (node (node (lf 110511187370117) (lf 3547567) (lf 7969822183543728963604) (lf 110511187370117)) (node (lf 89464347826474012186542088) (lf 7822176171160722800656) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 40136939708425) (lf 1008916274136858696) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 138005219672132) (lf 7852564549) (lf 7852564549))) (node (node (lf 783713206245908618) (lf 3162479) (lf 130855037943876) (lf 783713206245908618)) (node (lf 11142328842871013457958) (lf 7379454317788934766616) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 61028197523471) (lf 1130511268005314572) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980484301) (lf 5534689829625983565832) (lf 16980484301) (lf 16980484301))) (node (node (lf 84023517438318590189256710) (lf 1008889885857439768) (lf 7969876236634862157862) (lf 84023517438318590189256710)) (node (lf 170428060811286) (lf 864777995108745246) (lf 170428060811286) (lf 170428060811286)) (node (lf 119311441748167) (lf 1130537656821645332) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852597305) (lf 7969633027961332547596) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 13221798021) (lf 3178789) (lf 7969741115451901263886) (lf 13221798021)) (node (lf 125906229469349) (lf 1008918473160097859) (lf 8781713147352444665944) (lf 125906229469349)) (node (lf 141300197744825) (lf 7379562416274619760686) (lf 141300197744825) (lf 141300197744825)) (node (lf 794719) (lf 1130533259983028262) (lf 794719) (lf 794719))) (node (node (lf 11476787339) (lf 3440973) (lf 129752439291926) (lf 11476787339)) (node (lf 1044936279962452104) (lf 783705505234534416) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13490512009) (lf 9298167936022699835476) (lf 13490512009) (lf 13490512009)) (node (lf 7047274567) (lf 1130531064315183192) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731940489) (lf 3391869) (lf 130857453863016) (lf 9731940489)) (node (lf 26941189333009) (lf 7527082313574408159256) (lf 26941189333009) (lf 26941189333009)) (node (lf 7718215763) (lf 140754333827084) (lf 7718215763) (lf 7718215763)) (node (lf 16040960233) (lf 134149546344456) (lf 16040960233) (lf 16040960233))) (node (node (lf 31337759301653) (lf 1008913529518686238) (lf 972885277557686320) (lf 31337759301653)) (node (lf 31339638497305) (lf 9298167906335885885470) (lf 31339638497305) (lf 31339638497305)) (node (lf 9076798002144061571222) (lf 1044920335768289302) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224719037) (lf 101164465455116) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13355786375) (lf 3359023) (lf 7969876223440722624526) (lf 13355786375)) (node (lf 96218610196615) (lf 5829855753602429288464) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613893) (lf 7379562419573154644020) (lf 1613893) (lf 1613893)) (node (lf 17248821471) (lf 129752774836272) (lf 17248821471) (lf 17248821471))) (node (node (lf 112711552835723) (lf 3424599) (lf 17181212708) (lf 112711552835723)) (node (lf 59926672416811) (lf 7896071233846752313360) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302231115) (lf 137997836484616) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 1071986464089030764) (lf 1908841) (lf 1908841))) (node (node (lf 5704425491) (lf 684626312694005776) (lf 1107976778804412452) (lf 5704425491)) (node (lf 16308936883) (lf 8265060162915189489688) (lf 16308936883) (lf 16308936883)) (node (lf 12544308436063486623812) (lf 1130522263255973902) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443662515) (lf 972852292208689160) (lf 16443662515) (lf 16443662515))) (node (node (lf 119309428007063) (lf 918841537910636588) (lf 140753863868464) (lf 119309428007063)) (node (lf 864792845361676440) (lf 7822230227550390878248) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 5973385289) (lf 16845832248) (lf 5973385289) (lf 5973385289)) (node (lf 3162371) (lf 8560027917512914272268) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3178765) (lf 8707745985290935238668) (lf 1138823)) (node (lf 157236471259158) (lf 1008913530995081268) (lf 1153030369411907652) (lf 157236471259158)) (node (lf 9224227824150015983770) (lf 7084333445201925619756) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778315) (lf 90170355744804) (lf 778315) (lf 778315))) (node (node (lf 79791760605869320014209030) (lf 3391803) (lf 108861583835156) (lf 79791760605869320014209030)) (node (lf 31339370061861) (lf 711647911196475408) (lf 31339370061861) (lf 31339370061861)) (node (lf 98531217785703672605851654) (lf 918839882334961728) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990891) (lf 140754334187576) (lf 1990891) (lf 1990891))) (node (node (lf 81604190059559036492267526) (lf 3309923) (lf 108863999754296) (lf 81604190059559036492267526)) (node (lf 8707709974640019669132) (lf 8265105194513416765456) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 698140415009931276) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 8559919828922833928200) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237015) (lf 1008913528579162128) (lf 1108013062688669732) (lf 1237015)) (node (lf 134702322458773) (lf 7084333437505344225310) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 882790749048438804) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513980628) (lf 8707908112678497615880) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 2483200005) (lf 3375389) (lf 101164599672846) (lf 2483200005)) (node (lf 1400995) (lf 963880277192015939) (lf 1153040265150922822) (lf 1400995)) (node (lf 16980091061) (lf 9298059827641410191404) (lf 16980091061) (lf 16980091061)) (node (lf 1663131) (lf 91269867372582) (lf 1663131) (lf 1663131))) (node (node (lf 110512261243017) (lf 3260741) (lf 7305793440084505690132) (lf 110512261243017)) (node (lf 128104447402149) (lf 6420241635954756255760) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745221) (lf 9298113886230101524552) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443580645) (lf 1130522267014070342) (lf 16443580645) (lf 16443580645))) (node (node (lf 9346855575561) (lf 3342703) (lf 118760544075846) (lf 9346855575561)) (node (lf 131404458746023) (lf 7084324427007554584600) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644899552838074382) (lf 1130522263121756172) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127393965) (lf 6124994647185017716744) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118208171548823) (lf 774708756708950046) (lf 8781623047872106397734) (lf 118208171548823)) (node (lf 3825639465) (lf 7822320294045380313118) (lf 3825639465) (lf 3825639465)) (node (lf 135804653084887) (lf 16845553686) (lf 135804653084887) (lf 135804653084887)) (node (lf 206715971371064) (lf 1152999579327774732) (lf 206715971371064) (lf 206715971371064)))) (node (node (node (lf 1543577607) (lf 3326245) (lf 882783596853985294) (lf 1543577607)) (node (lf 6641602578041397330052) (lf 117660831105102) (lf 140753998905432) (lf 6641602578041397330052)) (node (lf 140750441922748) (lf 8265006131814288850990) (lf 140750441922748) (lf 140750441922748)) (node (lf 6376054815) (lf 138005219426342) (lf 6376054815) (lf 6376054815))) (node (node (lf 1155085) (lf 3359055) (lf 8707836062781040951318) (lf 1155085)) (node (lf 7181017131) (lf 9297942718657935556624) (lf 7181017131) (lf 7181017131)) (node (lf 14564270277) (lf 698136016694919176) (lf 14564270277) (lf 14564270277)) (node (lf 6912794663) (lf 1130537661385048152) (lf 6912794663) (lf 6912794663))) (node (node (lf 5570207763) (lf 3506557) (lf 16510713964) (lf 5570207763)) (node (lf 35737416605713) (lf 7527136356769936703512) (lf 35737416605713) (lf 35737416605713)) (node (lf 16309199059) (lf 10403037198) (lf 16309199059) (lf 16309199059)) (node (lf 1958121) (lf 6789140484234552836104) (lf 1958121) (lf 1958121))) (node (node (lf 31337759285257) (lf 900827139132686376) (lf 1062958370958917680) (lf 31337759285257)) (node (lf 4362543145) (lf 7379472340983537303592) (lf 4362543145) (lf 4362543145)) (node (lf 1777753) (lf 1130534358420930582) (lf 1777753) (lf 1777753)) (node (lf 9445872513899808129212) (lf 127552744914956) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208417415) (lf 3178801) (lf 8560262105793049591822) (lf 11208417415)) (node (lf 783718705347707014) (lf 6641512492847125954576) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 46734412128261) (lf 900818886755680308) (lf 46734412128261) (lf 46734412128261)) (node (lf 1153045214564942040) (lf 138005084799024) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 112711552835717) (lf 3391835) (lf 108862791794726) (lf 112711552835717)) (node (lf 33538393350181) (lf 900799095546380304) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 891797947497889800) (lf 13758980235) (lf 13758980235)) (node (lf 13282128667113555558440) (lf 140754334613612) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3556941829) (lf 864770297587589136) (lf 972867685371478052) (lf 3556941829)) (node (lf 64324987412501) (lf 7896161310237346398232) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307530437) (lf 1071941932995690510) (lf 119311307530437) (lf 119311307530437)) (node (lf 9224480056519836713138) (lf 7231952413996934955016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119309428007049) (lf 963864884029186092) (lf 8560172056890246201400) (lf 119309428007049)) (node (lf 172627352502314) (lf 864783492666884136) (lf 172627352502314) (lf 172627352502314)) (node (lf 5973286937) (lf 16845946950) (lf 5973286937) (lf 5973286937)) (node (lf 3260675) (lf 7305658327697637818380) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204363) (lf 3162383) (lf 1107994369380106252) (lf 1204363)) (node (lf 122606218043535) (lf 954868679756505152) (lf 9002983993249698086980) (lf 122606218043535)) (node (lf 532541) (lf 7527082324569524437036) (lf 532541) (lf 532541)) (node (lf 1810643) (lf 882795697320525860) (lf 1810643) (lf 1810643))) (node (node (lf 110510650499207) (lf 3522875) (lf 134150351650836) (lf 110510650499207)) (node (lf 57728185999397) (lf 9297870661063897497616) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035945575462789314) (lf 7896161332227578953792) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8929278100447367282850) (lf 1130522266879852612) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 87420906365063) (lf 3228009) (lf 130854232637496) (lf 87420906365063)) (node (lf 61026184060971) (lf 7084261376612771282968) (lf 61026184060971) (lf 61026184060971)) (node (lf 13758931085) (lf 738675560435449868) (lf 13758931085) (lf 13758931085)) (node (lf 13429788191944845393964) (lf 6124958618387998687240) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1677910023) (lf 864774695634100248) (lf 972868784883105830) (lf 1677910023)) (node (lf 9002839869819446395028) (lf 8264925058224903012382) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 972862741596012564) (lf 1761367) (lf 1761367)) (node (lf 1135041811574325428) (lf 1153052355618258952) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 127552879132686) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 1135017070347386952) (lf 1153052359779008582) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 8265060173910305767468) (lf 12819226783) (lf 12819226783)) (node (lf 16980386013) (lf 1130511269750145062) (lf 16980386013) (lf 16980386013))) (node (node (lf 7379454317793297612932) (lf 3211591) (lf 8560181044298291658772) (lf 7379454317793297612932)) (node (lf 101716168319113) (lf 7527046280379342618640) (lf 101716168319113) (lf 101716168319113)) (node (lf 12101460469257547055112) (lf 1008918473160114252) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906676933) (lf 1130533262130511942) (lf 15906676933) (lf 15906676933))) (node (node (lf 10035244958226898321416) (lf 3375481) (lf 16510402630) (lf 10035244958226898321416)) (node (lf 1071952929991475342) (lf 7084333434206809341976) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101173905) (lf 1130533258238197772) (lf 15101173905) (lf 15101173905)) (node (lf 7449960495) (lf 9127198728) (lf 7449960495) (lf 7449960495))) (node (node (lf 711652314142883974) (lf 900806791725080606) (lf 1153049059096592422) (lf 711652314142883974)) (node (lf 4362543129) (lf 7822338308443889827870) (lf 4362543129) (lf 4362543129)) (node (lf 135804250415255) (lf 137998776008726) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056435) (lf 7305577262904345001996) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617368583) (lf 3260711) (lf 1062927584633159694) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 963886874261880899) (lf 140753999134836) (lf 8412526040113556504708)) (node (lf 565315) (lf 8265060175009817395246) (lf 565315) (lf 565315)) (node (lf 15101321431) (lf 107762541953072) (lf 15101321431) (lf 15101321431))) (node (node (lf 3020038157) (lf 3277139) (lf 11006246948) (lf 3020038157)) (node (lf 11611234443) (lf 7822230214356251344912) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 1130485978969063432) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 1130533264412213352) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161191059) (lf 3408255) (lf 16510779508) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 8265006119719660945432) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8929188018558074372242) (lf 1130494775464869902) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2105581) (lf 7231871349203642138632) (lf 2105581) (lf 2105581))) (node (node (lf 10330428896601853558792) (lf 1008913530189774888) (lf 1071975465952673840) (lf 10330428896601853558792)) (node (lf 106115288703129) (lf 7084333443002902364200) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106603545) (lf 138005219295254) (lf 48934106603545) (lf 48934106603545)) (node (lf 3129438) (lf 16509927436) (lf 3129438) (lf 3129438)))) (node (node (node (lf 22541129293831) (lf 3326257) (lf 1153052356020912142) (lf 22541129293831)) (node (lf 1035923583015338118) (lf 684626313432203280) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115943859833552900) (lf 7822338320538517733428) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843843) (lf 882806692436803640) (lf 843843) (lf 843843))) (node (node (lf 918828891648401546) (lf 3539291) (lf 17181229094) (lf 918828891648401546)) (node (lf 59926403915789) (lf 9298059812248247402512) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 1044920334828765192) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638012073) (lf 138005220065396) (lf 15638012073) (lf 15638012073))) (node (node (lf 117108257235091) (lf 900827137522073616) (lf 140748494602276) (lf 117108257235091)) (node (lf 64324987297813) (lf 6420223629252828135454) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 140747891392526) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852679221) (lf 7305793433487435923464) (lf 7852679221) (lf 7852679221))) (node (node (lf 972878684850667656) (lf 1008913530458210348) (lf 8560181064089500958776) (lf 972878684850667656)) (node (lf 1548443) (lf 900812289685913640) (lf 1548443) (lf 1548443)) (node (lf 119311441764505) (lf 16846225512) (lf 119311441764505) (lf 119311441764505)) (node (lf 3449251) (lf 828739301008605196) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548871) (lf 3178761) (lf 140746883989516) (lf 548871)) (node (lf 156134677839884) (lf 963865983540813870) (lf 1108016362565779512) (lf 156134677839884)) (node (lf 2056383) (lf 8265060171711282511912) (lf 2056383) (lf 2056383)) (node (lf 119311307448473) (lf 16375832692) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 40133852274697) (lf 3506485) (lf 7969669061156398088212) (lf 40133852274697)) (node (lf 57727112241189) (lf 6198817656675055681552) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 9298167918430513791028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 1044936279022436408) (lf 1990885) (lf 1990885))) (node (node (lf 25840603766799) (lf 3473761) (lf 15570108464) (lf 25840603766799)) (node (lf 130303739125925) (lf 9298077826646756917264) (lf 130303739125925) (lf 130303739125925)) (node (lf 1495237412451287052) (lf 1130534357481406472) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726091) (lf 76974940848136) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136283269) (lf 107212048023568) (lf 9002893903664964468772) (lf 117110136283269)) (node (lf 101716973740197) (lf 7822176178857304195102) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307415701) (lf 738675560972320788) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852433461) (lf 7969885227341442498568) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 872488965) (lf 3178773) (lf 1108013061078056972) (lf 872488965)) (node (lf 8191210140077751713934) (lf 1008913531800387648) (lf 1153051260133146692) (lf 8191210140077751713934)) (node (lf 499757) (lf 864785691690139692) (lf 499757) (lf 499757)) (node (lf 1827019) (lf 1130522264732368932) (lf 1827019) (lf 1827019))) (node (node (lf 92918464454789) (lf 3473729) (lf 828743699055116308) (lf 92918464454789)) (node (lf 57728185999369) (lf 7379454313390888255504) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 8265060189303468556360) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 1071964473856475204) (lf 7047258149) (lf 7047258149))) (node (node (lf 6420178585566483398790) (lf 3244397) (lf 118760409858116) (lf 6420178585566483398790)) (node (lf 61026049810471) (lf 6420223625954293252120) (lf 61026049810471) (lf 61026049810471)) (node (lf 43435743043599) (lf 828747552983023628) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307900154029) (lf 7969633025762309292040) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5838659603) (lf 918841536568459288) (lf 8560118003799113007142) (lf 5838659603)) (node (lf 3825524759) (lf 9297969747952281223198) (lf 3825524759) (lf 3825524759)) (node (lf 12617996333166656897046) (lf 1130533258775068692) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 16577773782) (lf 639588116121894924) (lf 16577773782) (lf 16577773782)))) (node (node (node (lf 13221601413) (lf 3473695) (lf 17181032462) (lf 13221601413)) (node (lf 95119098552453) (lf 963882476215304259) (lf 9003056061838852423768) (lf 95119098552453)) (node (lf 175926223011896) (lf 9298167914032467279916) (lf 175926223011896) (lf 175926223011896)) (node (lf 1826911) (lf 1044926383417786406) (lf 1826911) (lf 1826911))) (node (node (lf 9814001136676590682123) (lf 3424585) (lf 108861718052886) (lf 9814001136676590682123)) (node (lf 1044936279962468516) (lf 9297933711458680799248) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 110514274869385) (lf 1008923970718318670) (lf 110514274869385) (lf 110514274869385)) (node (lf 9003074085041038983332) (lf 138005219688518) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 79724190736521) (lf 3187075) (lf 16510550104) (lf 79724190736521)) (node (lf 35737416622125) (lf 9297942723055982067736) (lf 35737416622125) (lf 35737416622125)) (node (lf 123158994157712) (lf 135250333237260) (lf 123158994157712) (lf 123158994157712)) (node (lf 16040943791) (lf 127552476479496) (lf 16040943791) (lf 16040943791))) (node (node (lf 963857191810515078) (lf 954849988058832926) (lf 1071957873766367280) (lf 963857191810515078)) (node (lf 35737953542185) (lf 8265096195010743402526) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116066455) (lf 1130512368188047382) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436585663037500) (lf 90169349013516) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 9597689991) (lf 3375405) (lf 1107986672932814862) (lf 9597689991)) (node (lf 3154436103) (lf 1135030259721961507) (lf 3154436103) (lf 3154436103)) (node (lf 1630403) (lf 8265096203806836424750) (lf 1630403) (lf 1630403)) (node (lf 23623114846) (lf 138003205521456) (lf 23623114846) (lf 23623114846))) (node (node (lf 81000834017446539126980612) (lf 3539285) (lf 129753378816036) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 7527136352371890192400) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 747682759421771784) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781927) (lf 135255500742760) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 109964249595939) (lf 7969741127546529169444) (lf 1220629)) (node (lf 7717953587) (lf 918817892102406168) (lf 7717953587) (lf 7717953587)) (node (lf 48933972254741) (lf 891797947900542990) (lf 48933972254741) (lf 48933972254741)) (node (lf 1666395641519685682) (lf 1153012773199069192) (lf 1666395641519685682) (lf 1666395641519685682))) (node (node (lf 101715094462613) (lf 900827139401121836) (lf 140753058463792) (lf 101715094462613)) (node (lf 105565532881048) (lf 8264925063722461151272) (lf 105565532881048) (lf 105565532881048)) (node (lf 5973401625) (lf 1269808) (lf 5973401625) (lf 5973401625)) (node (lf 141304224555201) (lf 7231862344203410636812) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 7305793435686459179020) (lf 1204357)) (node (lf 156134677839884) (lf 900827139937992756) (lf 8560181070686570725444) (lf 156134677839884)) (node (lf 1400987) (lf 8265105207707556298792) (lf 1400987) (lf 1400987)) (node (lf 1008925627905540248) (lf 2097307) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 79791760533807327459983364) (lf 3424567) (lf 9932505108) (lf 79791760533807327459983364)) (node (lf 31338833174537) (lf 7084261372214724771856) (lf 31338833174537) (lf 31338833174537)) (node (lf 47834058006599) (lf 7896107289032050409536) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990887) (lf 1130534360702631992) (lf 1990887) (lf 1990887))) (node (node (lf 43432789794823) (lf 3195235) (lf 2015280) (lf 43432789794823)) (node (lf 1062952877763674276) (lf 7896161305839299887120) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980293) (lf 698136016963354636) (lf 13758980293) (lf 13758980293)) (node (lf 1941613) (lf 7231754255613330292744) (lf 1941613) (lf 1941613))) (node (node (lf 7822230218758660702340) (lf 963877532305375248) (lf 9002983975657512042532) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 7527046288075924013086) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 85222083657748) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461525) (lf 8707836055084459556872) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1409392645) (lf 3408153) (lf 82472901722126) (lf 1409392645)) (node (lf 417827) (lf 109964249645128) (lf 8560262136579375169606) (lf 417827)) (node (lf 12953559213) (lf 7527172396562072010796) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 1071946881670430756) (lf 2056403) (lf 2056403))) (node (node (lf 92919001391241) (lf 3178821) (lf 8560117993903508357140) (lf 92919001391241)) (node (lf 89464347826477860678582280) (lf 7895963147455695224848) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57730333745223) (lf 1135017065582280776) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564517) (lf 140750642962500) (lf 7852564517) (lf 7852564517))) (node (node (lf 783713206245908614) (lf 3211631) (lf 134153572876356) (lf 783713206245908614)) (node (lf 11142328842871013457934) (lf 7895963151853741735960) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12322920488879339946054) (lf 891797947766325260) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16980484269) (lf 81372987424776) (lf 16980484269) (lf 16980484269))) (node (node (lf 87421443301523) (lf 1008889885857701912) (lf 9002893904764476096550) (lf 87421443301523)) (node (lf 170428060712982) (lf 7822284265248361283614) (lf 170428060712982) (lf 170428060712982)) (node (lf 135804250415315) (lf 138005219278868) (lf 135804250415315) (lf 135804250415315)) (node (lf 7852466233) (lf 8559928838321111941132) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 7231862348606289805445) (lf 3195173) (lf 8560036925811680657422) (lf 7231862348606289805445)) (node (lf 125905424130181) (lf 1008918479804039244) (lf 1153051261475323992) (lf 125905424130181)) (node (lf 106115624304824) (lf 7527136368864564609070) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510338079) (lf 1071947981182058534) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624270987) (lf 3457357) (lf 16510009366) (lf 13624270987)) (node (lf 1400875) (lf 7822203192758487072784) (lf 1400875) (lf 1400875)) (node (lf 128107668906183) (lf 9298167937122211463254) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274535) (lf 1130533263338471512) (lf 7047274535) (lf 7047274535))) (node (node (lf 79724123619464) (lf 3416479) (lf 134155988795496) (lf 79724123619464)) (node (lf 35737416622097) (lf 8264952076524132401176) (lf 35737416622097) (lf 35737416622097)) (node (lf 5839151123) (lf 698139315632504846) (lf 5839151123) (lf 5839151123)) (node (lf 17248936173) (lf 16509894664) (lf 17248936173) (lf 17248936173))) (node (node (lf 48929945346069) (lf 1134993975838007326) (lf 1044942872669356080) (lf 48929945346069)) (node (lf 3825639465) (lf 6420241649148895789096) (lf 3825639465) (lf 3825639465)) (node (lf 9076770979996205891734) (lf 1130531059885998102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445872513900345131228) (lf 107761535320076) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10134610055) (lf 3457327) (lf 8560172033800502018062) (lf 10134610055)) (node (lf 127005338443943) (lf 6198790635077291409424) (lf 127005338443943) (lf 127005338443943)) (node (lf 46734412161093) (lf 7822284277342989189172) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305049) (lf 138004547862576) (lf 15101305049) (lf 15101305049))) (node (node (lf 95117487743109) (lf 3490135) (lf 11140464678) (lf 95117487743109)) (node (lf 24741897609229) (lf 8265006115321614434320) (lf 24741897609229) (lf 24741897609229)) (node (lf 7181279307) (lf 1130504670667014152) (lf 7181279307) (lf 7181279307)) (node (lf 7047274537) (lf 1130534364192292972) (lf 7047274537) (lf 7047274537))) (node (node (lf 3556974613) (lf 774708755769425936) (lf 1153012775078117412) (lf 3556974613)) (node (lf 1089970077883973778) (lf 9298077831044803428376) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 12544182333624451366932) (lf 1044920335231418382) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577880275) (lf 1044909887320358920) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094446217) (lf 94568939372588) (lf 17181884464) (lf 101715094446217)) (node (lf 499763) (lf 8264952085320225423400) (lf 499763) (lf 499763)) (node (lf 48933972287513) (lf 13154607172) (lf 48933972287513) (lf 48933972287513)) (node (lf 3187075) (lf 8707601870102859120652) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 1153029266142167052) (lf 1204359)) (node (lf 157236471259150) (lf 900825483422752832) (lf 8560262135479863541828) (lf 157236471259150)) (node (lf 1548349) (lf 7527055302971760164908) (lf 1548349) (lf 1548349)) (node (lf 680011) (lf 137999715532836) (lf 680011) (lf 680011))) (node (node (lf 79791760605869320014209028) (lf 3440955) (lf 118757188632596) (lf 79791760605869320014209028)) (node (lf 26940786647049) (lf 7822131135164449013776) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821732469624815622) (lf 8265060184905422045248) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 891820488761327684) (lf 1925315) (lf 1925315))) (node (node (lf 81605370723237347941498886) (lf 3342691) (lf 118759604551736) (lf 81605370723237347941498886)) (node (lf 1062952877763625100) (lf 9298122862643030704144) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871693) (lf 1130485979237498892) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788191944845590604) (lf 1152998479547695112) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1677910035) (lf 1134986279256612880) (lf 1153049058962374692) (lf 1677910035)) (node (lf 6936804533563976614036) (lf 7379481342685233922078) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 1130511268542185492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135041812513980596) (lf 1153049057083326472) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4630683653) (lf 3391773) (lf 107761669537806) (lf 4630683653)) (node (lf 1466531) (lf 963880284506996808) (lf 8781695123058330501190) (lf 1466531)) (node (lf 16980091053) (lf 918828887218683948) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956932425629850) (lf 137999849750566) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 6198790635083801870468) (lf 3293509) (lf 7969876226739257507860) (lf 6198790635083801870468)) (node (lf 101716168335497) (lf 6641602564839673528336) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166948361) (lf 8265105225299742343240) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241477) (lf 1044943975603830854) (lf 15638241477) (lf 15638241477))) (node (node (lf 26939175854093) (lf 3482023) (lf 127556637229126) (lf 26939175854093)) (node (lf 131403384938639) (lf 7379472332187444281368) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679561) (lf 1044920335097200652) (lf 1679561) (lf 1679561)) (node (lf 9298226494919463764140) (lf 7305586267904576503816) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118207768879239) (lf 878296495940796446) (lf 9002983976757023670310) (lf 118207768879239)) (node (lf 3825639449) (lf 7896107270340352737310) (lf 3825639449) (lf 3825639449)) (node (lf 122610110881943) (lf 738675561106538518) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693417238545760312) (lf 81373255860236) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 891790796242944014) (lf 2617319431)) (node (lf 8412526040113757855906) (lf 123151745400899) (lf 1153051262549065832) (lf 8412526040113757855906)) (node (lf 140750441922744) (lf 900815588220796974) (lf 140750441922744) (lf 140750441922744)) (node (lf 778319) (lf 140754334040102) (lf 778319) (lf 778319))) (node (node (lf 1140957195) (lf 3408207) (lf 1108013061749145622) (lf 1140957195)) (node (lf 3154468875) (lf 7379508356586416799760) (lf 3154468875) (lf 3154468875)) (node (lf 15638012101) (lf 1130481580922486792) (lf 15638012101) (lf 15638012101)) (node (lf 16040927463) (lf 138005219835992) (lf 16040927463) (lf 16040927463))) (node (node (lf 3422740499) (lf 3539325) (lf 17181802604) (lf 3422740499)) (node (lf 35737416572945) (lf 864774696573861912) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295916691) (lf 16845488142) (lf 14295916691) (lf 14295916691)) (node (lf 2105583) (lf 1107975677413720072) (lf 2105583) (lf 2105583))) (node (node (lf 48929945329673) (lf 918841537642201128) (lf 140750776483888) (lf 48929945329673)) (node (lf 4362543129) (lf 7527046293573482151976) (lf 4362543129) (lf 4362543129)) (node (lf 53332287348821) (lf 1098963531296833558) (lf 53332287348821) (lf 53332287348821)) (node (lf 9335178535360133824700) (lf 129751768203276) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355901063) (lf 3211569) (lf 8707836058382994440206) (lf 13355901063)) (node (lf 1035923583082487970) (lf 7084234350616960499728) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 97926681115943860034904130) (lf 7822320306140008218676) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843877) (lf 16510050352) (lf 843877) (lf 843877))) (node (node (lf 774698310208405636) (lf 3440987) (lf 127554489745446) (lf 774698310208405636)) (node (lf 26941055082509) (lf 7822320286348798918672) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772246155) (lf 1130512367248523272) (lf 15772246155) (lf 15772246155)) (node (lf 15638257865) (lf 1130537662861443182) (lf 15638257865) (lf 15638257865))) (node (node (lf 5704687637) (lf 864770297789153296) (lf 1044925280483147812) (lf 5704687637)) (node (lf 31339638464533) (lf 8265105198911463276568) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771155) (lf 1130534357884059662) (lf 134704738771155) (lf 134704738771155)) (node (lf 2007157) (lf 7305739390291907379208) (lf 2007157) (lf 2007157))) (node (node (lf 828746454143238280) (lf 1008900880973791267) (lf 1107993272821252152) (lf 828746454143238280)) (node (lf 1564861) (lf 7822284270745919422504) (lf 1564861) (lf 1564861)) (node (lf 103971162662587912732344344) (lf 14496784472) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3293443) (lf 8560036924712169029644) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597579) (lf 3211535) (lf 1153030365653811212) (lf 1597579)) (node (lf 855771350710796430) (lf 963875879145463872) (lf 1153040265016705092) (lf 855771350710796430)) (node (lf 8389140541) (lf 7822230229749414133804) (lf 8389140541) (lf 8389140541)) (node (lf 1810635) (lf 1130511269615927332) (lf 1810635) (lf 1810635))) (node (node (lf 92919001325703) (lf 3350935) (lf 16509992980) (lf 92919001325703)) (node (lf 57727112224777) (lf 6346436645261274316816) (lf 57727112224777) (lf 57727112224777)) (node (lf 963880284776317062) (lf 8265096213702441074752) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876069) (lf 1044942876092203076) (lf 1876069) (lf 1876069))) (node (node (lf 96216999387271) (lf 3309929) (lf 134152767569976) (lf 96216999387271)) (node (lf 26941189316623) (lf 7379409281792660979736) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906480269) (lf 1130493675819008012) (lf 15906480269) (lf 15906480269)) (node (lf 13429788191944442740780) (lf 639585917098639368) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 47830433718279) (lf 864774695835664408) (lf 1044926379994775590) (lf 47830433718279)) (node (lf 9002857884217955877012) (lf 9297942726354516951070) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 1130522263658627092) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805928259798) (lf 1153055654153191432) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 11074084997) (lf 3522845) (lf 129751902421006) (lf 11074084997)) (node (lf 88255274414894044227608610) (lf 112155421147203) (lf 1153055658313941062) (lf 88255274414894044227608610)) (node (lf 105565935485086) (lf 9298077842039919706156) (lf 105565935485086) (lf 105565935485086)) (node (lf 14832804045) (lf 891803996086911014) (lf 14832804045) (lf 14832804045))) (node (node (lf 7379454317793767399558) (lf 3227975) (lf 1153055654958497812) (lf 7379454317793767399558)) (node (lf 128105521160357) (lf 774698305979777040) (lf 128105521160357) (lf 128105521160357)) (node (lf 12101532535098123517960) (lf 8265096220299510841420) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15906676901) (lf 1071965573368102982) (lf 15906676901) (lf 15906676901))) (node (node (lf 1224988445433233416) (lf 3408249) (lf 17181491270) (lf 1224988445433233416)) (node (lf 1071961176664260750) (lf 7527055291976643887128) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1679505) (lf 1071941932861472780) (lf 1679505) (lf 1679505)) (node (lf 7449927759) (lf 101164197019656) (lf 7449927759) (lf 7449927759))) (node (node (lf 7895918115861830975622) (lf 900827138461597726) (lf 1153052357631524902) (lf 7895918115861830975622)) (node (lf 532537) (lf 8265060166213724373022) (lf 532537) (lf 532537)) (node (lf 135804116164807) (lf 1130504671606538262) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056427) (lf 1107966881589002252) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764852231) (lf 3309863) (lf 135249460068366) (lf 4764852231)) (node (lf 1368103) (lf 1008922877850550356) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 954858784151945262) (lf 581699) (lf 581699)) (node (lf 15101321375) (lf 138001863180336) (lf 15101321375) (lf 15101321375))) (node (node (lf 5167521805) (lf 3375445) (lf 101166076067876) (lf 5167521805)) (node (lf 15772000427) (lf 7896017190651223769104) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 10402988040) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 1071984265065775208) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013723795) (lf 3441023) (lf 17181868148) (lf 12013723795)) (node (lf 11215908654132681310224) (lf 9298023787849274884120) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1744981) (lf 85221681004558) (lf 1744981) (lf 1744981)) (node (lf 2105577) (lf 7305658325498614562824) (lf 2105577) (lf 2105577))) (node (node (lf 10330573028832560988180) (lf 783720904101576748) (lf 1098997064119550000) (lf 10330573028832560988180)) (node (lf 101716973658265) (lf 7379481348182792060968) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510288983) (lf 11007123492) (lf 6510288983) (lf 6510288983)) (node (lf 25636487262) (lf 17181016076) (lf 25636487262) (lf 25636487262)))) (node (node (node (lf 22541666164743) (lf 3375413) (lf 1153055654555844622) (lf 22541666164743)) (node (lf 1384489) (lf 7822104113566684741648) (lf 1384489) (lf 1384489)) (node (lf 117111747322053) (lf 8265060178308352278580) (lf 117111747322053) (lf 117111747322053)) (node (lf 843811) (lf 1130511270958104632) (lf 843811) (lf 843811))) (node (node (lf 918828891447050372) (lf 3318163) (lf 12348489776) (lf 918828891447050372)) (node (lf 90671650296583557193433100) (lf 918813494055895056) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 42336231399437) (lf 1130531058946473992) (lf 42336231399437) (lf 42336231399437)) (node (lf 1049465172316979368) (lf 140754334679156) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117110136283283) (lf 918813493921341456) (lf 8560118002699601379364) (lf 117110136283283)) (node (lf 93089501971846011145191444) (lf 7084306415907579953182) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510599237829) (lf 698140415546802196) (lf 121510599237829) (lf 121510599237829)) (node (lf 8389566565) (lf 7969876220142187741192) (lf 8389566565) (lf 8389566565))) (node (node (lf 972878684850651272) (lf 864786790463569966) (lf 1153030368606601272) (lf 972878684850651272)) (node (lf 2056381) (lf 7822320299542938452008) (lf 2056381) (lf 2056381)) (node (lf 123709622509721) (lf 15838961772) (lf 123709622509721) (lf 123709622509721)) (node (lf 3482023) (lf 891789696731316236) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p38322 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a629efc91f0126203647f880ca7bb07ac9edc06901794f66372806d09454f5e01d814727614f5635a86fea6b708a49ad4821927620829e9c00f001606f29e8c00b037d4f3e115828f04d64e14049449d88ce12729e6c2c309ce02fa1d0c07309410e761d083f907394bb603c92eca79706d433085cca79316e424e41c5838a42440eb9116838b07540ed90968383071400b81c0a78f3cbc7a6837d1e714f16118804504a94f0e1ec83d516911e760ac81888f331e74343879890d724dc4354ca18f061e1c65053c185a20cba9dfc6c504b94ef62be8636a777032407b53b98ed21e5a9dbc7690d821e5a112c3fd07ee197c112427d887a09f2490c89f12410906114803105fa09029dac0c902554ece0648126a763032407d53af82b2032401153ad8f761faa3d3d2c3082a1dc41b747a38f461a3c3d352af84024abc31b53ab84661b9c13e53a988724c029d3c12b05ba032418a53a587f6100c22a53a392ca22761fa88ad11394e861d6939f92be223e4a1888ea73b0c3c18b82dd01f14e6e06480f8a733081407c53978aaa1dd29cac0c902514e4e11a82dd00454dce02c9372a72349e41f08188a71f10e4227538d8daa125622f8494a717117c0328496a7130ff4207830ca70f08cc371869ca70b4a54403538382c216c42ae538187fa18da9bfc2b70dc601ac13c537d857a0c32589cb1315c61e0456e4b138f061e1c589537b8122213e42793799292202243cc93b10f14dde37a826b26eb4a5448c4875928e21d29b9c45f092a024445dc8bb128e201a9b8c017003a04a29b7c2db06714db674883771b594dae2179334a6d315b44a888e39286238a9b3c46509ba4d9602084888edf1a743de876f0c6d25064a887b50ffb1ff44a0447988ba11e29b1c9471175436e9b190db21ee0a0487250db85320a3486d5363a1ba441c14390eea6c308a4120535f80d202e23b5c7bd0ed54d7640c88508ed71dac31b535b86ee1a9c01a8242a6b30b6c0668126a6af1e4c3e9535582b2062a080c4ed0a0d03f607e800d02014d4e0cc8214a6a3044c10b534f8f1e1e2c34e534d88521c543e247d58cce1124484890b1151088e100822288b34b9c42241938c861f520c6c18d001e064a22bc231007e1b0c1c882bd04b5030622c83f708ad02fe060800b017d4d2e02584848fe7156c01080170b9a172c37284a08fe300243f987f0a6931c2427c44a580ee12929a3d27d120120c64a18830894b119c2e386e509494d1635b8482a68708cc15c827aa677016409d933b22054d063538240a67704ec02a90c30276015c028933aa64b119c992533b88ce43bc374933a8b1716e4251457b8af6162c31b533f8dba09ea99ec1590385127e233849ea67712942e3910ea6731194118804d00454cde2629326a66b0b6c1864829929220a2496c94712594cce6bb8d750c6d4cc6996891aa65f1b140268486916f23fc45b532d9292213a995c7690f49127e2dd84c9093d4ca626593278db64c6a992c5bb0992128a991c159264301241ca818e90ab16e43d247fb8ff62152069c20501a54c7e0678128a63b119c24f531b88ce128298cc6e1262f1ba419d530b88ce4c2a98ac24700454c4e1fd833ea6231964620530f8e720cfa986c53125271ffc42348d9a5262362985c6e909414c26373827aa60f08cc13e530582b206f2981c17d0306008a980c2db067d4bfe31f8592a5fb119c25252fb84661ba413e52f99166206649d8818a5ef10c422a48d592b6235245ac179116a20ae499882a924f24ec49352f58ed21e52444c72d0e62311a401c80311114bce31e843525e31eec3ea52ef929222c2976c6e904f5001e00380010d521c6c23c8927127622ca474c95b11d14bae41b89028fff1ffc46c4869929e21a2974c94d120523be48588eea5cf1ff447652e5916e23fc42952e3885e4b02478c8b1129223c2970c883128620e296fc1b503f94b76458894912354b6e1008205025149ce3409273124525664ac895b10fd4b6616d833aa5af1a0c3d0514fa29e1eac3d69116a29f44643d79140a23f447c8a287b1229d4b569338954a5a708343e280d50e1e4b02968c6df0f414b3e93e894aa59b2574965c94d25714b26217844ea573108c95c52c787c2113a962c3dd24ed4b0e11a823708294afe95f8446a5830b6c18952bfa4de1f7a95ec7bb086e1cd43eb52bb80ce02ec0068128900b201444583aca5731e0c3e152b7a53e111a95ac8a3106f253c41b4825a53e1112400c80110494ace1f390fea5630914219830ca55f058411152ad914622064a78880a55711a42358636a5530d941c152a78bb6152c2b852a58a96169a951c38725430b6c2198414a53f2534451529d86ca0eb294dc18503fd4a663608488a52f213494ac94710ad04be3ee926f089504b60968015025d24364b284451157200c4554873900621ca3f7c7ef121a1a02949c93712c14a463ef832f251f2584437c93710dd4a3632d87de90db256c436528b82b2008a944c20104494a1e2a98594929b253c4a65285842e4a0e450884192b62102940c21724ff258c424c90b109149f64ad8958a4f70354189527987b649de216844ea4eb10cc1875273928e2432938c44924df25644ad88a0a4db10741a3926b88920374934c8a9041a499e400883ca4cb192c3335263883a082a930c0b503fd497e386840f0c6d) (ReplayFast.packedGroup 6 0x21d2a4cc2e30d39163e2c7848aa92f10ec22a52f98d52030c01982fb01ce4be423c54958b22063aa49c3930b21524644d8834a91f10e4229548d8c72164aa45c4fb08ed23fe38288fea91305fc0b254878d5a11ea5dbc1a103322edaa42c1a1092d520e5968c0103362e02a40c6a5126d51fe18f826aa8fb0104a3dc6b7090d51e636c86fea8df10ec10f540b819603e28bfc6d9281531860d58c60a29f453c8bf9165051a45c29f8d3f1092d519e4258618a8b7197c11054458b1e4a62a1cc06d2639252603689489c4738847118636a7ef1fdc42f53efa6ee1a9401b891b25de11ea9f1c6cd09294f3e02e831f0d9e09aa9bbc6a50de94d5e35e8486a6831dd434e525f8fd203028b4c65f2511453e8a79177051245a28a7c2910546458a88fc6e304f1256e4158008929f1ba425149498db6128a4a3d2ab2889250e37387a09273015c9e749378d9e4dda499c6a128b5245e36893ee922b1efc92f4913a29e447a488c46528dd242e02994389213015c9fb48ff88ca4f8a47ec229268123ee3dd93568fb3194c3ec423f845208fa11ec2290479090e114824288ef117423b447d88ba11f224bc45f092d09ae115826a8933117c24c48ad896a519a425c8ad109520fe456883e9133242c44c40c79216031a468c90b1211227e48588d09067242c41947f9913e1fe243ec89f10f9203e44f880e8fef23fc3fb48c191fe230240dc8ff10351fd649b87f4919f24dc4674865926e2192411c9371045231e4a188c69107250c4414897929e225a408c94f1021232e4a788ca9137256c44d488b92b6222a2a8c9330aa1205e4a488168fdb251c3f6476792721d9a340c9170d0123e648a868091eb244c34048f392221a0230cc8fd0c31237647c8618913723cc30c489991f6186244bc8f50c31154646e855087eb226c1fa4895912e0fd2409c89907e9204644a83f4818f204c06347f59022031a004c7f500111fb63f680088fef1fdc00447f98ff20022a3bc6e10939505e02f9416a79b07d49e643a188ce0e8213ec23304f94efe11893bea6ff08cc9bf53978f7a4e5a120c6ab04814e0e2359382a71b01949c6534988d24d220c9c7bb03254d4632c9350a6b70a749ad534b88ca4d2aa3ac4392591127e03b849ea68b11949a2532580ee4c920b2c20302c91dd63de877484f308cc13c4277846609da27cc46909f10976118825c84b708c412d42578462095a12cc23104b109d61198274890b1194242448b88ca122a386c7bf0e191f4e3dd87d28fa31eec3e847cf8f761f3a251c46709450dbe11b836e8abb11ac2ae425584620952110c2010441089e1008226843f080410f47d78f761f5aa39c42b0f85121e232848689071194241547180ea4c22a16c6e528594d0e03a9342a5f701e497d532f88ca4cba95ec643257951be28e8486a8db008c3488278a8d7154c2e44317835e008a188c31107f60c5aa34c4c726354f8625a93e0a8cf00dc9f054658312007407b5377851a4ddaa31c06d28c31b8498d53d989a2119c2dc93d88b7f1af42df483d907a0fd4485889aa8bf0dc40c7545d80d60adc9844861913e2182a2dc2a30de9516630e85c8a8af1b7c9f592d0a6ef08ac1909376a6eb4dd437a5455838600740955453819e04aa476c61911da169aa28c0b7289f0034095544d8fe222f2a25c2330dce09da984c23326114f2637293c891c3253c470544986e205e29f0c45d0d4a4f82a23d2b5088550ee22f943aa88b1dac31b81610ab94ef60ae86368b1b16349de544384560ca4135447b88ba11ea9f7c22b282e0ca49f75441826a0242a1fc075275550f601481d7012550ee2cf8496a7d308ac9f448f78c3223b6476894311ed50e636793f6a86f1a9436586f4a86b04ec04840978ed21b0404b54338dce1e7aa18c04b26a9248640789210de950be490880ea84307bca1045c5a70a02322c5c5c50b1515e62bc8636a85b119c03b85c7094550ae31f8594a8531b6c250c46700da128249dc7010e8924964a48924903b251c40e4931927624c2a13c2fb0d52140ca04542590ae0d6a1afc22b06bd508e0f89421807a02f249ac74510c2227c49a53f98d6e4fe2a0fc2fb0a06039a9fcc58727f1224e4ad889307e9507636c86ff0d0e1e82a0dc153039e159c01b8178a7ef08ac14593f6a8331c0438c54178da214b424a541583e2504e01e80b8a8231da43d0540f88ce1b6c26984a0a5db08cc976533f83ca02f22cdc233267d165e2cb861d0b3512262328488a81b125443ac117104222fa1afc26b06be215e43a8856a8171bfc343879ea7ff1b7415d84df27fd16fe23280470b7d5026380871aa80f0324099812aa80b1a443498022a8070c6409545bf8a42121a2c5c5bf0c6d133e23386d9099e162a487c949121e1a0213dc23304f5500636d84c527ff1adc37f40978b1e0e4c3cd4095812a000404b53fd88ba00b423d533d83ce4cf29fcc46527f14de641b884291634de445853fb805a4d929fcc04b27f14d0e36e9342a7f3136c24453f7863e09aa9fac31902614fbe46093ef04d54fce2ce87a2a7e34bbc45e53ef91fe217a9f6c6df0f524fae34a874a8b6f16dc2d88636a7d30c84135536588ba1ab42b2847a8ba3119c26393648b9f173c31285d0a61701e498553e78bfa4f962a985cca7c71da4360869ca7c3159c23d53678d8216149b3529988ca)) (q (ReplayFast.packedGroup 6 0x57760b395dcaca310e4962564f8fce4bc29d1c36527461f72b26c2e906fd4c1603a9304ac972504a3956498f6a591ead287dcac8b06ac3f0927f04314c3e081930eac8701d413a56418d7e095ab1fc261065558f696795aeaaff18e4abf563b87e60e02b1cc36507720e02b1bc7e5018158d61ee80c0ac671c543e3450989da14224a2c54b0bb6169a401c803128958c639587230d3958be32987dcac5b1ddca39562b92ae56b2b03c7832c0d58a647785a6ac4f09141b58396ac4b2404b11d27d2c4319343ee55f3886e57cab0fc0ef01d2008ab0ec2450589586e35e8488904b20943e156199006239ab0bc94b2c2b49f4b09c65b0fb955e63da95790f855846222960fab262282b06c4452c174a7c3e25609913e1412b03c3652bd5581612f83aaabd71094af55603911e2112af9c63d2be558063608486abff1b8c13b55fd80e20cfaad9c2392b6557ee2ab8164abf30a148cf55f7829a0c4aafac83f11cd57ce3f195caabe3252c95c55ef861a57b635f825aabd70e0c44189510f8557a6215870f0f89579e12295e50f920c3aaf2c2450731578e217959cabc3154c2e555df8f0e1ed2aeec7770735576e13083aaabb30d9413083ab111e257c3ee55d78cba17fc33a55d589da14caae9c42b0f89574604f82ccab9f1e043c18c76ab9b0c6c1d555cb8e5e4bc2ab9c2bd2ae5572639880f306254a4e9498532ab8f10c4ace5589887a5622ae2c5df0cd14a0694087dcab871b9424e55c189da2362adfc0d50e1e0c4aadec7430fbd56a6ad4852eab7705bc10548d98fbe236429940d18c6e0c4c068870b09f156e61cf95b788120c3aadac46d265e141cad9c0d5062156c63ee92cf28e556be3c087c2aac71c54ab155ad8f0251caad5c46d02ce164aad4c8d90fc1569e3da95a58ffa257aad1c54b0fc2568644c8962ab3f238c2b6559d88721152919c5e32465566e21c833eab3315dc31b5597891e16a2acac1a10759564e93e87dcab23195c3ee558f86ca224aabfc65d2afd55d6aba8506ab1b1084072958b82ee083aac4c12122d1561e30295858c7219d2ac1c3e101815606aba820eaaff17e433a557d82420cfaabdc6dd04ed21ce43988daaaf31ff44a841dd905e0772abbc5092aeb233c41d5573807e02f2ab8c0af029d23be4778962aadf1b94250489f913e2552ab6c6c304ad55ae21292b902de2554933820aaad313e431b482f906e20baab3c5950b22012c9ab556580920952ab1c0e50a11434635c82569ebf01dc98e4f379046211a79ad0d11e6e01940318f349e6f43447af80611e6d434602a805700b2434245dc05709621b5404988bb092d558635894e8aabf29f4539811314d9557635c8949807e0962409c4d3129113c6029813901190bd6114845f1012201c996936326c2125424b82f505d20ea40d388130fe213c43fa528b80de4a2aaadc6d504d55566a74813b26f5555e406809482b7056c1b754a580e25292aaac02b02764deca9a55538cc2088aaa8c09326760252aa7c6a70de955360399460916300a4a1e88b127c1521e2b59486aa97015c115802d0fe213c429987ff11b9552636284d51221528603894a0aa8f224c43f8382864b1a9c01580531012201c996929511fa090c48594ab06ca1084192889310ce0c0aaa2c029096e530a11ec377047954863629520aa87213c121550d80925432a2fc6b128bd55063309288aa7f002c12d553d80ea09eaa9dc0490d860e5412d553991d6168aa9bc047090954d635394e8aa671b14026848aaa63228c223552f8d9a12cc015952d8d4e547aa95c02d012554a634a86850f35510601380532881549e0ac838f031d549615892ecaa4716ec261894eaa430134244551f92420242a8ec5b30b5a18daa8dc1db012954662608910aa2f1a94a8855158b0e4d2aa89c6b709ae2442a22c04b288924460238910aa2311ec23c854b2a1f142446788dc8b370ad42cd53e98da64fa2a86c2bf0d72542e1c7825aaa1301e499b55078da62422a82c077264d5406358847889971b6c26552e58da6009c09a950089e713cc386485d8ace4b92415c82b10b9540e35b84db0dfd540619494ff812253f69c2826aa9f71ae437f44cb89960e82a7cc6dd0dfd53de03a859aa9eb1ba413c54f380a6505c45d808ea9e301ac05e54ef8296513c05c535f83d64d7aa76d2dd0de953ae03381470192500aa74c03105ee4d82a73c03706ee090aa72c4e7007e0b049ee54e38b7650e2a70c6c304b5537e30d85cca9bb1a0c98d54db88664b02a6cc185250d535e0d88164a9ab0a3418f8bdea9a701a40f480bca9a30b04035859aa99f1ae412c54cd887249e2a65d32d12361bd2a64c6e928d1531e01c86b129860ddc45c87fb0485531603286d527d1530e2b3847aa9830a6425a92e4a97f00fc18852e58d624d84972847aa97b1b1412d54bb95f229e40cd8a90a97310bc22794b788060c4aa5ac04109b202eaa59c6c504b151360a980c3005e5132a58c06903d202daa26c45f289a50eaa57c03f04a9506e01b845d02a6256ca0d54ada65a0ee4121540f80da503aa2fc03908f6090c2af945ea9571b3c149826aa953015c149943ca94f500c00e81c2a8071b540329295280609aaa52c33729471b8c98354a1866e447a2bcc5830af150ee031943aa93f1b9c995549d907e0832a4dc897120521d602f94170646) (q (ReplayFast.packedGroup 6 0x393a4dac6350c56188c3188d5b13070c8499948b9840a0804098468b89fe0ff420783130c6a080c2028623040a08047368d251ce2385434582fd0a4611940118233067638d44ef83290262357a27fc3fd081e0c4c31a82030c46081410084ff1cda34940598e1505fa1a2c2918465004608cc34989b51c6a22e413f8da50482398442686d500ca4a541358319026227bc0898d5e917308cc71a89d1050e1d54734468b9c2a0bf4101820513d6140c72e8465004608cc3458e35090e136426b8ceb05920a144e840b39a4a39b41fe840f062618d41018623040a08c499c88db0046148c72e827f08ce140c35480331cc227b406e898313c228ac23c80b3117233ac40796ac93c312ac2568e69058233aa4dbcd211a1e347418f82f913bd236e1018205136d13fe27f83fd081e0c4c7578203040a236c17c82fb1a3a08c4011868904b209fc17d84671a5e081410182f91a3a4ce469586230c6a148c690840f080a27c419c8d0f13c20c7c38a8a0493e3019436a896f19a200b425689d293c3348420783fd080a188c19c8d0f063e1d5c9788a0c93a70814100813125b60c6409994fe91b713fc1fe840f06263abc31a82030c4608144f085232d62236c4b7827f2d1226de12c82310d12008a46dc3fd081e0c4c75784ff13c2188c31a85232d6227ac081873904060814100896f13a608c401189f1136e1964276853311b6212c10b49d384060814b5c80232d6e274ab5cc9d12d6f1d5416449eb840608144f589ed00455ac62078203080a0814100833913be5acc01189ef136a5ac44f556b3840227c44f689b72d63044c6b185031a1d5a26b448281052e339ab44ce130516338a9fad3f505320a3470953f59c520a0472349e187fa103c1898eaf27ea278414c82810eaa391a9fac20504064ce46ef49e1840a080c232802313a208044da89ef267210143aa82c912de5a244ef8757022635f24b7c14b25b513fe1fe840f06263abc10182051a76392c27f802304621a4c71582f7050227444b78ea31b4a3aec4f08859265a54d4b584da5a636131c26282c892df0ff420783131c9608c471582811a760bdc4e886930c6a188c23695610a4621344f5929501be25bc4f08ebb26364ca405982c893c3081410086d500ca278227fc3fd081e0c4c7578e4b1a761ce4102820108ca119c7518ebb00661b5403284ff1c560bdc358828126c2369442644ff9c96119c75d80650daa119475180330d120814100825904ba09fc27f8edb0582340409d84ad0122201c6d2d29513c351fc13593f51ae513fe13f8e4b08ce3aec03286d508ca3a8c019840f080a12ac3528da52d6622dc460847b08f2125424b84ff0a96194444b88d70a66040c18f833901ca2782b59c0650daa0814100885f279e09ac6b983191de3052c0934da588ca3a8c2338ebb09561bb413f8e4b00ca00cc68082cb02760e3c1c880911b4a3bc440492ef290d3abe31a82030c460814119802308ca119c34485231d5e34ec7518ebb00665acc715825904fe0acc15a8d011db604ec25c80590d9a5ad6352951ead671194751803305ee27b406f96af2d631d5476d56a788ca3a8c35882f70066119c75d89d30576340425696a6ad5f25cc2338ebb08ca3a8c255829911fa279c4e988530166203468096ad80b20242757c6230c6a119429184672d4a0be435589ed1d5e34ac69780390eaa34dc36684ab2d570a64b54d4cb11f93abe2818eaead4f0164aac4eaf88ca1d5c75756a58d12119c23296a505f627b428180df1c3a3a5c4b9825905660ad46788e9f0966150c4f356a5840634ac6978d1d0d52096413f82b105660ad46938cd11a6e00b425c80590d9a1bd448d891f25de203423d80930abe07240ea818b1a215a661fe840f062634ec6928203040a34fcb5182332d32008c13f82990d12096468e56a39a7e34ec35083fd081e0c4c6928203080a0814690833b0642277c17c8d1d04624ce40118d2b08ce34bc03284ab126d277e101820513c2277c01156998d961a8410182050466008c23284671a5634bc25586f512324d8cb4f96992d430be468e569f8466080c102969f04fe0a94668803f00461a2412c569f840a080c99c8d2b0d9608ccb4d802308ce1a2469782590956505c15986f51a1e334448f802d00b22034048969d82664b6ab4dc20504064ce46958025007e01246688d1109724fbc37a856b123e350c40686c32d36075469382b12d295a6e1028201012a13c409981291a1d5a662338d2f0956505c4f38d0f2d2f150c96d48fb8c8210d447d56958722095ab49c0e504195a4695b87c4ad1f09bc375568d911e2292b45c7bf0e1218dab44c23504660ce2b43c1b90376008ab42c64d112d5a0e1ca966c8e530b8419f47218e521c8434e56818f1a1e4434e567f8c9a58849a38664828b0d4c0428144acef0b440859676acfb1a3c341879aacf719840da8220acf319840da8222acef0d2494856758e5a148ab39c42701ba0832b38c74f067559be38384f8acdb1b0c12e434184da0b1219ec34108060cf2b35c34505a20c0ab34c6550fb9577e1e595deaccf1e0c3c38cb4ac9f18f4b2752918e864a42b32c73904be598e21c833aacc3156c0b2565f88624bc2b2ec4312cb71f9c22a56458cb65912b2cc42d07ba114ab2bc07104e95956210823b079e0e12b29c6bf04b121ce19788730a65) (ReplayFast.packedGroup 6 0xa9415084cf0a460cfc012801100260ff4189813b0ec637ec1ae850309963a5a1aec2fb157a0d7470e8e7d2a4a3a5a1aec2fb04022e3c3549427125224ac40d88b710fa0d7423e47638ec63a7c35494270a0612b4491c929116e11e23b1c6d108be0bec38086dd13be386473e86b90d52509c281869d124627a43b187ee93bf1b742058631261238cc35c85618d3a5a543ba44cf8022004c2058631009a15847144007800a09fc207840501c60cec311862b0c6a18c448a80b30022004c2058007099e11b44b9829919fa158636e86b726121a743ba84d727a9133e0038cd105f60ff4207831301661014071833f1c06009431a8623040a08042918cf10d52509c281892912562e3c40d88b710fa11f4094835d82060c6409980e706ba30dc062841d0cb2085c4218837112e15841054007881e1014071833f02960814100840f080a038c094833e800b103c20280e3067e0c6405983fd062608141008005000e009426789df19a2010401f8d2b13a23474354835b26c2278e996887693bf0bec1ad8877124a4cb4a13824112e725cc026804119c525ce678803f1c39133e31a86231a7e341417d80410a463a9c2818bd7014e2af2002c40f080a038c19d833f063202cc012800513a2133c355936110a221e41ad840f080a5a7419f4005881e1014071833b067e02cc1fe83130c6a080c311820504024ce42918005000f04cc0944005809208141019339063200941008005000e25cc4ef82fb06b621dc43d8925101a509c0468d950392072c4f0d3d31b81277e69584ad13c125ce102820326720244404880710164bbc9b1887906b60bec6958d110d525514a438d331a865a7c69b82b50dba13849ea40079a7e3a9c17d850317ae092c1588c1d07723a32002c20504064ce4002897313be0254404880b25de205c43c80071a7e507c753400780aa0164003835b05f634ac6888d2f0d52551437493251a65277e02a820504064ce410081c913be06f4003c7011a2a370417d8503000d277e02c8da91d7e0754a928e8c92e7016425389e113be25cc75f49e1894e25cc69749df85f60d6c43b8925284e3a5c4b9c6e90741133e01286350c56188c31889d11a3a38bc09d84cf06b621dc43d8925101a509c70e804b1b0e0ddcaa8808d094e01644b94377840608040e481cb037a36da071c0e306ee377a4b9c3a11c45133e36486e90dba388471480590d4212cca8f437792e6038c1bb827f2d120a5c14c82790dba33f21bbc37701c6380c4e8824110a221e44f58205040204c46aa437792e60ff420783130166038c70189d10c4618ac31a8631122a009468e8cd10d560a5c9b0884d252a277c1bb8d2100ae4fa21bbc7011a3a1aac012829726c24cb448d8853101a213411480110026278469b86dd0572349c1bb8d2b08ba133c3f787630df61a72267c6d11a8e34bc26784cb1a66343c0ed84f086ef349c68e82290022004c1fe840b00961adc68883970d3a0ddc3b189e318261d043f749e18d961bd425992fb1a5d277e1fe840f0626081410089e1179d25ce68c86230c6a02cc020852307fa103c18980e31c062744102820112e6277c1208851124e21e4a1389eb1de2358a4f5c323026e0d6a4efc041040a080470e8503182e2f5c19180a7024e35624b9c04112e6277c70e497384fe010414c828112e6140c74f84ff1c751a2e0b487f681c7038c70144ff8dba09e2071c6230c6a081410193390a4602cc024803f004a0ff420783130e0213fc3458d2b19a2344435480e31a4209e436486dd1a6e0a94b4d40e38516038a345c2fb0d16277e2818973982e1d0c61b468b85f633c409d868b1c7609e437486dd1d2e3a7c25982a517aa150c54f468b86420a2c5e744ff809200fc10282032672009413f824b09fe0bec3458cf11b2a04ec4b98e3b136f0c84369805706b6215c135497384fe0814101933905620ad473e8e9f03aa1b2c4b98933285e55424b9c4b325f63a5a345c2fb0a061aa4a138c17183a24a419088b708f211f40bb8d8b19b20ad425c8da089ff09fc3808049007e08141019339004a34ac6688d110d52038c69082b51a6e1b2cb4d40e3840a080419086d300ae09ac42c885b10be4bbc498880d2a8a1d1469981311a1e14b42788d2f0396127c68a40b387fa103c189863504061014311820509fe038c11882392672236c05980230a46119c345897305f65a9469f8d2b1a5e3484b51833b064234dc16086fd19a212b4501497388ce188c31a8523081e101469d8eed1d463aec4b9833b1c960c840728a0492e71b44019827f05660ad46808edb027612b402c96b48d1737fc1fe840f0626188c31a82050406038c99c85230462008c059823909fe1014b52833b13e1038e27f83fd081e0c4c1018405040a1a2c4db89d113d6277c19f833b0466008c07189732d3234dc3af8d4a92e711942818dee81c7274469d8e2b01be038c4b996af1db6052cb5382971a01277e4e88203040a08044ef89ef13e23bb47158321064600c47258d730466049c01181330d225abc13c8edb04fe5a9a4f8c9df040a08040988203040a26d4119802308ca5aca4f7c9df040a080469f89e1864604c468749d193a25a8469d49b78d1613fc1fe840f062618d410184050c4608142918465004608cc19d88b9136a277c4e889b71a75274617b82fb1c5526d64da8323063e)))) (q (q (ReplayFast.packedGroup 6 0x16642968dc10ad6317a9fac9ef040608040de8db291b70c2c46d49ef93de3896005803b0009362e9cc873101ed27c69fa8e6913e238d26c3c4df0e6251f24f7c9ef029a0014035875b2d4127be490819504fe18ac3118631017e02dc25384e309ca1334028806700d6172c4f785931b16361c35f82590616389474f8da11d6e5b347654e2584561b3c1468d5f1a4a3994730944d1b1d361e31886230b2618ac0ca85cb1b0e5b3cb6896cd1c4a0a1c76556d19d6e0a1c71056cf9c3a0a1c74f4d879b420a1c6c34d8b8c62188c2c9862b032a172c7218e3f1c76362cb66c59f0ace073c5ba56cb956e039456c4d9d8d823672b64c0470a3a4e62b63c40f07fa081407c80fd008a0c3ab62c4ad09295b0e0a696c1807602eab5fc203040a08cc03c8022a6f71ac401c937b26c15af6142809086bb080c102835cad770e3c2ca467d8456207494a826b022a19f40d187ecad73206c98d56b78cb6085ab5ac9d105fa3852b59c6a105261bd2b58cebf1ba6393ca9a8ed0ad5f4a0c22356ad9cd212cc73056a7897212ec74d54f580f253d2b52c8a3088537262f2819b1b915a8e66f8de7054a37eab50cde71bf60a346f1569fad3e38d41528e46ad3f0a2c1498e68ad3b1d3c707569b8cb6584c93f93529a0b341469b56999826278e4f1835aa85f50bc499569796f6044c5ec56838a06305aa12c321284a4fa24adc95b02f1551667a8cfcaa6b074c2cf88baaa5f00146f38d19026e04ec6aa806719bd547ea97951f095612d4759552f9d2e3a7c2578e9aaa3f547c75b4005800a1d7470749218d7a010426c89208ec71d8c6f7551f89523b2aa7fc6cd26ed53e660986a72995236e01f88daa92734dc17b8e28a6734ce4695541f9bbe0a546f5540d8c6a18ac31186311a5e0bdc71154059ade0c7c72353e19c260c7c6ac535d95e6039455d4aa99552039454f533985ee38721aec231007e008a11ec35d04794c5e1ef82c4a5f351e42e64ef181224e149f445c580ae17149f44eed829e2a8276dc20300920e3c0f981889d0f0a847434d9d89aa367275dcd211c9e38fc66c8d5a9d5f009c0168d2a9d474d740734e8da52e4fa273ec02b004e3472736c2972ac1392e02496829b4b129ca308cf5097612e42598da499eb33d42558cf09b3304ec01382a50c6a18ac31186311c463a5c75f8eb305ee54d4494804b10a2214c6cc8879101a0d6c003831906423714762943f1c7d38ce0728ab49c57103c2028205040204c498b83a09c3350dca0b8d629b53014c02a8d6b264a35426d2ce9b00223a5a6cec585090506fe0df8dc09ae73a5c6808e1c9a7700b4b5a4d059a3a34bc680c0592a5d338e032893699b3030c09b88758a5a21d2668c05f2819304e14c953497ab012c3ce4a0d80b2125a502c705270d27c61438e1493df080c31186310316524c0c449e98d7a24820dfc203040216ec0df49df84a20c324e9c05900ae39849768e3492e709fc153829f1cb2542c70a49298d7a1354490c51b090d21ee02c829b10f522e6147887b83b6024a40dc203040a5012267c6b709b653e21aec84f011902ce1ae8240800b00146f340a99576037c6174005800a37fa008c4c928c1001e02a81cb0119001605983fd081e0c4c31a86230c6200140038011099e206c020803d0a46164c45c80a9124225cc74d84e5099a3a7c43d8e9692430bec2818c39157a24a409b896f1a9d22e63188623008200f42c986350a46004417d89210a0630e44948d9d117251846cc49298ace37da490c0411bdd21ee35582990d9a12bc43d4915818604dc07348b98c6a188c23684a90a4630ba43dd4cb0481206e0038cde899f0ff42078313016600140038cdf002201046f786230c6a0104291803d05f6140c26785030c4618d429184e328c230bc6cc84ab0eaa3682267c4e328c230bc26787639be612ac6fd44cf808200fc01e87630dae133c9ea476387fa188c2058631073e166460e81771871133e01e803f07fa102c05582c316720e5c0b78c1c802300946688041007e00f469589d11a3a344400887551a6d0046354829911fa214c99688b712364f8469984e328c234bc25586cd0de9001e68c8005016600941fe840f062604ec00884cf00b2001c2b08d6f11720c6419b8e4705161b5413589d310b212b49968e9f04820134714456180b21a8415284b30d9a547a003c05908be04ec01280c30ac2001c74f804d009638a46d08229052e090442688530fda20340b4808c800f04ec25680068ac31a8415284b30d9a2484a2044cf804a133c09d82fb1d6e0a942b0885910ee0d6c18c88b91ace4f3ca518e3e8ac31a8431a82030c56188c318820525de4cb41208e2326723a5c28184b908f1133e09d86350c461b8498d84a70982132429184cf2d2e1582267c13b05f6001c2678e9f06320a941ad9441101a21ea2b0c2fb1ac6140c2a18abc899f04ec02980071d3e133c152831f29564e14a2044cf80a63a7c71d8e9b0d420a9413c95591c3a0ac43d88e7c86bb214c406955081c708141008337026100463aa8004800f140c97c40058166004400983fd081e0c4c31a862b080a188c2058631122a038c19d800504fe001c14b82a5054215841ae8e2f1dbe133c7464561881618c468e8d371a4e133e35c86dd261215821aec6230c6a02cc3158631122a103c20280e30676001413f8007052e) (q (ReplayFast.packedGroup 6 0x37fc002952f0016014433e801900e201bc1ae81a50a4e025c6908e3f1b72009c3668091100e20349b1891f287635e44948e42812f045c002801900e20d746ff867d034a149c03781a71d5e009c0148d251a5e34546a38d3f1a22338c1d386a31a4e025c6a141a78d9e00140378051001654bc08b8dff0122201c4069295123e52ac0d383211cc236eca9a8e6512524ddc72e41a7800a014408b86cf2a5e02444039363101201c40378103001637fc75f8dd32d62117c9b984970ca216840d389292a963a9a293c00500a254bc7348d371c8e3b7c0138ef0834b00140058d99034a375c75b41a5896614aa00cc67d0032069475b8e61000a0144005952f06ba34bc6b381171bfe3afc29592e50a4e3aea295c4a7097219fc74b4527864637fc35f81172882202c4068879123e0d6ca1b82e71d2e096449482b11d661ec474041a59bfe19f40028051001654bc08b81a509661b343ba80750a4e009c0489373100e20349b1891f12e63544a1d8d6b0a5635d44948e188a5701d46a887390a5525ce00280751bfe14b429587511ba514ae3668dff287614ac4b987511da125ce0058dff12521d44753452b8d9a045c9bb45278d9a12cc08b8dff1a1e34544e98809100e4bbc9b18495092e50ec293852b1a6624a475795171a551dd6259800500a2045c6ff8775004e343c69089170ea234fa3bac00509660144a9781171bfe18d431586230c62024440392950eea357c6ad93e926661d3c6be477589660014028952f022e02444039363252a37fca0b8775022e12cc6ff93cf0ea23aea47fc4fb103b1a9423c46778daa24220d2cdff1cd235bc69b80050016375c66c8972803319f400280512a5e045c6ff840f080a08049c48e7d1b3202444048807265a4d8c47f845f00320c6419c807504da20747348e291a6e35bc6e682292ab20bdc06187f10cee2dec0d28496903b54bc0028051022e39f40488807103a4d8c36684971a0a356468e8db7018606ac08a4d05aa5e045c68048ff9d6e3984a0688fd1c4100660028d052a5e014408b8e7d1bfe19f46cc8091100e4d8c00c835d1a02370200cc00500f60b24138952f00a2045c73e8dff0cfa36640488809265a00647348e291a6e35bcab0955919b23a7c3578edf1dce23fc7714d99800a002cb568dd71d6e34bc25c84bb0ea23662682ce7d271219f4002800b2a5e045c6ff820106ba27c46828dd7281a359cb4b8bce9baf12cc25884ad1d9624a474f4d05822e54bc33e8e7d06ba18d4315807b000a014431186310122201c9b18eed1a0a37047114d05aa5e39f44f89389000a0144a9782011a0a555417b96971add37066ac94171c5d27c6b568e611abe39a473886cb0a5a4dca33ec07b000a01e433e82c9080a01cc207833900a2002c08b8dff0ea227a44f88e471c2638d46908dc11c7527a626089e893e3001402889f11ce23b7c7178d3f1d4e370625c955493e339f49c4800500a254bc485885f101a02444f88329179e368499c84b92925368673484b91cb9242e36993e904d620861948d5e8cfb0014039807900ee0144a97807b022e37fc41082cb0ea2318433e8e711cba38d46af8e691a4a12e4972467d822e19f44858d751ade356ca408d629217274c403880d252a247c6bc890b2a0e3b7a6bcce471c9e50dc71d4c61898219fa33ec1171bfe129c33f8eaf13e219f425c96a71c76370476d890b1b2a217c40680068cfb27c47578d371b9a391ca028e9f018612dc33e49f19ade12e46b1467d8cfa3b2c4038edb000e36824e9d4411a3120864108e691a4a00140398d5f00f238d402881171bfe274c972835d1ce1274e25384b90cfe3972410c005080a01cc2078079067254bc03d811706ba26d4776467f8a364cba1aed69d1bfd045e6ff827f0eb60d74b4f867f0d66001403c827f0eb60d7433f86b3000a5a7c0388821054a35bc4e9811713e23b9a4e9ceb70a5a25ce3a88ede90431d6c1ae969f04fe19fc359800500e201d47308d5f12e614b43bac7511ce119fe33f8e69053e385233fc2a5052e38a21aec35d19bd045e382875b04fe102c318969f0dc63184a9e8973054a0a5c75b8d6f1b9a38a422f805902721afc35980051a6e006c005802701864e1c12d8259071e0e441738da10eea072c0a9944b0632045c40f8821102e1fc445f880b122a19fcb62808f09f63a7c253932e92e71d6c13f96ad1b76398473489d3053e1b3470a84950d7e1acc46180052a5e3494407800b004e023c4b981cb1b1d318663082a7054a3962630ce871cd11ace02286b293e3103c202944b2bfa4c224f7d6891c6a38541428cea91b73adc2568e9e8d671afc185825886bb1acc6f1806b06ba09fc6f3800511b6507a359c35d1bd60a246f3435d84fe35e41ae93091c15134e28f939886bb27bc0f481f504fe18ac3188c6106ba1acc26992f910250d766bc8c6108ce0d744f84c619af225bc6304d8b828e0012630cd7913de09fcb508c61016202b46c3c2051b160012630c6b303d218ac31881f50b96103c2028c609af327bc0f481f504fe0284033806b00da5a8431586310b96103c20286b318c31d34a3c83431bb6378c7628e03040235e462fc3290a5a31845cc49ef84fe103c20286230c6227bc9fa806700d601b403483391b7236ec6a88dc5051a0a0418f8dcd1b6e1d34aae950d08ae374c6c38d7f1bae) (ReplayFast.packedGroup 6 0xa4c82544d3a0b60a2c82744999e3a3c7c1468f28880b3c741408f1a86bb17d42f985e7196d025e1018205012d06fe2dc87a2834f346409a8d54834b12cc25c8e96822f0df412140a3a6ea09aa04dc6a5096a24da008c01119be028c04d809d80ce362a04dcdff034a026c04e806d124203fa04ece25013903fe6f78df7095237ca04dc0a31c4a069408b8dff0136027624c80048137103c31584050c620804036809d00d601a404d80990672172c5ef9483037d028e6ff8e251b0e03fc71281a5022e37fc315863100da01ac05180a100ce01a42e581a7080a103c19c8201154229bc5438aaf033606fe31a8dba81ff06946ff862b0c620d74002952f00da01a42e580ff037e39846dd8e6509a6167c57c41bf822e06941ae80052a5e1014035840f00ce0ce40df80ff00da18ac31880690b9637fc10084d30c6a2a9c04f94ba8c6b36e418f8d5089a72484a8f41bf80da18ac31880690b9608045658aa115a22a2c04f8dc914e503fe1ae800500da18ac31881a500d2172c202806b081e019c19c952f022e37fc3a680ff136a134c1608aa081ff1014035840f00ce0ce40368e611c6a03fc0df44d3800a01b4033840500d6103c19c952f136a18d45658ad1159a123ca06435d9bfe389426941a586ba069403684d11c4a5ae233ec0b9017607d416341a58022337c712880b0cfa06946ff840f080a248424c81a7000a01ac033833910ba20846f3485d80ce3552410c06b0ec6378ca6a831f01362b2a405c1a51bf51dd603289168cfb138c1ae4635aa5e103c1fe8ab515420b041864499829a134a1aec01119bd0c9601c86b126c106fe73080651ce2080403380691abe242c6dd852d0652217c5cc8be31182027c24c819b1681069e09984d32a5d004600881a59bfe1d6470740ff8da21b5472740e38d62539a00cc17702e229d2008c07b022e37fc20784050032004425385bf1b4237ec25984b92d4e147c74b80e3001600940218da51b2a3a9c715833f1ac604e407f85c525f638ea07fc1c9039606fa071c467022e37fc10296bf09a603fc71d814905ce0c2c3678d631c3a2424015929711f9025e1188045004500466fd801900f637fc04b846700220094016802b00525afc1ae81a4802337fc3a88019012e00440718467022e069cb5f80470086011472e867d026604e496d8d62834f006404b801101c6045c6ff835d1c76069c02b8e5d1ac604e4192809086bb1af4a8c43259cba26d41ae40e39bfe147c06a8117040a002c028807900e603fc9cc830b026627a470e80911c760c946b14011812e006408b8dff040a11b400880e300160144039851f0ea2134c07f813305ce0c2c048937b1c2a4f841ae40e39bfe1d4400886a508da025c233801900f6045c20784050676038c71a8e7100ae18d402180451b1e0b244588e65099238ac4108bde8c6b37fc28f811704060814269802301fe04cc11882e726f63852071c1a7136a038c029835d06ef04e4048435d900e203494a891f295635e2071cd5b0c6a015c49b4011812e119c00c80792d7e010c1ae81331bce04e400892db1a9d0046008813308ce5afc02286e900f21a9408b81390c6a202c365891b123e4fbc996880d0ace0ddc04992db1b51004623396bf008a010c03c80e30eea04cc08b8dff0a3e004407e82e710ba014c09c88b11cc921766ac885d1ad51dd66c781391a9d0d7608b809708ce5afc00c8043008a1a943ba835d00f2103c2028875067e4bea43ac103101750dc31ac6350c56188c31881a726651dd600582011236247c977932d101a11ec048809500aa07241bb93d31afd0dde2d083768cfb080470e8d950d4e3a9c36586f5123e203404a8007039227822d0c1730485149e35284958d9e1bd20d2ce1d1b2a1afc359830b04ba0e3c165409786ba00646ff8097026606947308e7100b2134c01286cd01aa045c6ff8047008a397470a851f01fa0b9c47e884d10a64d8c45b8494834b04cc6ff86350c56188c3188139034a149c99984d30a57002c96d45278d9a045c6ff85270a3e4e6407e8025008e01141738e1d0d4e5aa2293c6cd00b2035408b802d286e246c48c92ef26c6125624a84970a521494a8b41a5822e37fc75f851f09a65b2407e8025008a3a5c1738e21286e4cc447e40978032045c1018201034a08cc29380970b423afc365852b286e247c4068091012a014402a81c9037a3712295c1171bfe080c1028e9708ca011c011852b00a254b22d0c0d5022e37fc10280590d9a4dcc0488809100e2034977932d26c6247c24b85a110161dd4753867d0a4223f417380fe8eeb1944352877508f1202e32880d5008e01147538e2f0d4a54043bac4ed2a21168608b8dff0a5a50dc68085a1008e01146b945a18a3e08142d0814901f1025e11981171bfe080c1028025000600b4015867d0a5621d42d08071004611946b9830b012d14ae31a862b0c4618c41028e230a563a5a33ec2051d4e14ac71745a1840a358c2958d588a4f069400c81171bfe081429389f1004a1682293c071034f052496d41a58032045c20784050676069402b81a71cc239c448b85271abd1686016802b1cba3854295c521061603fa293c201029204b20d3c1a50032380c02b81171bfe08149f4942510be0b9c4068091004a025a0d2c019022e37fc1028e3f1a02384c1858045012f147c07f4019822e))) (q (ReplayFast.packedGroup 6 0x274ab5cc0dd1f955acea2389d2ad6302d42a356ad999222844208eb6973310cc6618c110e622e62b54c435048a1cbcb53d39d07f25a860c08396ad3b274cb398c3c83271cb40c956978e620c3ab49c41d13a556f6608826118d5554632b95bc828755441d8841f088e228c1ef81432d265a5620f95bf270d5a4e3e08eaf8fd644420a1c3b107be3abc0a1564f8bfa165a0a1cedf083e111c4538865114249f4a60964f2976050ab27d64f2d235644631564f8216098465686f301120abaa60d59118113abe1ef83b1083e111c4518837129a593c450962d1d5e3b7c29b94b32976042c4e98cbc9d5f107c8278eaf29815a260818140acef2f9c0838b88aceb019c03781f8ac9f20dc20f9480ac7707b411141439dbe2f9c0a18c58aa2f228c41b88a124fa5644a8b5633906e580e4518e68a79f08e41ce4237846e4f3a987d28d261e5adaafec24525620c3cafdc70f01aa57963e295dda5aa3732adfc94d106e37343e280d50e1e536aaddc401072d56de4aa926713a555e6398939aaabb253441b84331ab237343e284092b7d556e3df82df08290ea6420886d0752224a709ce1317855566b098b929003196c97b414387760224221880102850c5e0d98316a6b3107c9ac8448aaab019c05d55518f821faca3e554bace62e4aa96d6731835548e0d795faaa2f59cc62054bb911621b413083bb297554461b18892864f0fcc19383aaaa0f080c1b592a0824b10aca6a820a82470494091550184a206041ce54f78f0217c4abc4e81a69a227c7405053a0a6595c8cd54e782123262a6ad2d528e5530e435883aa9832b3460554bbabb60fcc19554b393a63172a55c251273552a694480c91dcd527e20a9499a51203347734e478dfa391aa49d2b50891521e59d83d71f99520e1ea83d716613a0638a8e80a903059c105547fad0e088aa3ec3bf2245517e1eb8b44a89b06840ef54418086062aa14c2610776466aa0fc40907f6103c9bd541796ee06ac592540d88120fec1cc41238246008aa02c17b00454abe11192af038527e64fc89fd0d394fd61de8b3aa7e3135429153e185b610cc96c833f29b60c3c11980c900e25b1c122825104f64a8434893cf86d6008a9e4c43325424b0c1b6869c87530cac109c3a904254efe214967325aa1f129d3c841042d4e663bb839ea71309b4092833ca70f0d5c1aa8bda90032004454538186764d1c19f537ba586526420a5375869e0d5460d535991462534566530980e24c229a3c07104f54d061aa9673256a112a99ccc5517f20d348198bf918aa595c999c261069a43ba998d603075d4c1612282c8a5fb4d649d992b0a5f30db420a52f7820e085a975c2310722094c9a052e593a632fa18ac315073d4a8e49388509d4f10cc7535281a0663c6e78d8c6302122e72827c9d3180d412e12983109e37041c0858bc29de35abc9a94eed85ba04aa773c223251201bc0954ee380ce4e9a245c04709153b7e1ab834f17cd3b6e1308ed19e7a43bc762c06b04e93afe16d843300224a8c1864ebb87e60cb275bc1090cb2085a759c25106213abe23f86070b2d3a9e1878e97870e1052743c38f06213a06070850889e70b7c2794e7da8e6059c3bb85969ce3228c41b89d29cd30efc2234e6587ae111a730c1ab0caa085272ec433048a0fe41cf4e599c761d82727c2db24e90c5620483149c8f02d44da4e438866094c71fc2db061d051607081449c771d1c3a4869c9c6b0a5caac4d758c8635d2484c4ab1211171614585c49c5f1b3cb594e29883e5a4245cc057117121ee258887a816700c40594e2385325552458c4b51161388601c94c09c3b0ad4a7b427d80f209f208bc6af022d386602c96c49c27195cb3b40078052001a67ac6432ce906960d28cf49c07196c9404df7884656ea6f9c0272aa1379e21995e49bc712eca544d01853e34026edc0372985375e02e947e8aa3118c2a84dd3884e5a4a6e6c42b04192176036885c9b9300e4a804dc580ca556a4b7c06712dd370636196949b7712dc9fd4db9806e521a6dbc1e7260936a621496329b4b16f4a4f4da180ee548a6ccc28d279d365623393c89b1f10ec8b4493b8a5a1b44191893a922f1afc48b458f8d82163a6c5c04d2965361e218964e9aff0b04aae4d7d89be51f24a7c079129d35e602693be9aeb1eec28d850f27024bc26b9c43b2cf135beb1d82fe9ad7511cb494d678cbe181433a4d63888e4ad4b494d5f884617cc33292eb2b75356e99785bf061935662158837129a082caee94729aa305c46a7c42b0415351e21a81850f260e6a6a1cd3f0d3a1ef41b692a09a7f09bc3a492d89a5f0f5c2254d279a6a34cc31b4d21a4fa1f6a68ec4031a330fdc1874d15842e3cdc0a1495b818600bc4ad419b8caa066c10a4d118fca4bda687d3470fb93416276861887f310241fc8b99848a0c3a57cc4332b6e0e62566c41f2b5d27c6398831293d3037c64449e180e24eaa39ac7350325274e06f820c936b09141664973868e0b4422183f507460caa48bc04506160972485c6bb1409242601686a50d9a24240498809100e4bbc9b1847b0bb62832484c6cd005a1a942f885e727e211ea13ec6e925fa198413e822290eb015ca55485d899a5b0a410d2ef265a517a2c7c04b0b1d202e26c8041017918d626f94288c5700e4358847a89a701a40ac81e50385126624c84d3054a) (q (ReplayFast.packedGroup 6 0x433a776c22300de4a220eec43302664bac0ee821f276a3bb418641dda5d610ccb8194a307b60f741d88a69032a52645f38b4521b6021437681dd02ce0e7c3bb947312a21ff43d95499a5d65c0c10094a307b65c04219845507ba0ec45348133293e556c96184152b82003ca4c55c185ba10cc9c9968702b20e7c3bb95c1069a303ca39970b92965c2693e962eab8343bc79e908f21ba0a1459881d72c95527e2198133016e5bfc007830d2933070c3309498a5d75c0c10094a307b65c04219845507ba04cc128838f016e5c14aad841527264bac0b2862504454baeb8184332946115409983db07ba094405b97052e024baca4f92890c8e19843d1875f0eae1bac7af85372e0e0d346048c0702161d0cae05707a1de40cc194910aae0b2f9c5a280851e763cf4146875f1e8d527e10e81332e0608042198455293e556e6f48de506421d5c70252eb84a2094c11884330402556c34e87bd082a0b749c9968702c21e8c9755703a94610cc1ee813308120dac1c3830d2e064ed69da821eae0704cc0e1866129515c06505933313b95bfe01d80b6a0cf417c67782a319fd417e6768e5b054e39aa829c25f04ee512cb2b86dd20a62f9c1e18f1b20cd414eb7d90532cee417a829cf1b1e3e414c153905aabf710ac20483f92bf64ac2b7ec6f90d395bee1a696dbacee579e7018b88a9472e6497ed2fd048a204c219844f18aa4beca5182cd0dba4c1c0388075043e2ec40838f19206640e409d8fa32a261bf481b84ad1921528e4098433089e528cb6d8c5519321d0c8ac52fd902610cc227902f98aa2fe41a690ff1dc7097c13b8ed10dba0a9c88348138866113c62a96fb048a0b1c162813310262d741e290ff21e20c7c1909035223a1d3437e80672d9e20b601d80b8902710cc2278c552df6091416382c5144e04cc055809f016a32444098bb125fa041c8199031206a0c841d39041205e1d3441695e69027315409996791946204c64c810b091e40e43ad8ee2adf710cc227933317f15baea2894b100d2003400796eb03855be604283c11e7d5bde03396f3016d5bd636c87a0ac5710ac105883f2c555bce0068126adc75b8c5ce56f192c6584ab76d6ed05220a3c7a356eda1ee0a9c79d41dd8856077410556e384c25b8ab75c6611dcd514610f806728a15576aae87e0921f10cc034890f016d56de215870f0e621f1cadb8c96adc33264198c331251e5542487c251121d55763a18c98a66301a40e153098856557293fc3c516b929a65cc8ca52dc20f741ed8b791822021453484392dd529a6b768b99194a5b841ee8b79076229a45e6819924fe574412f933094d35bb416d8b99194a5b841ee83db16f20ec45358a69086608049e4833b2752332432b825f25da4c243ee895f111e0ebc82783ab032a333c1b18661082a18bc2e956ef80760c32b76cb99194a5b841ee83db18222de404296eb98d656f41a68ed0adc35b84b758bcd17323294a3a96eca4ff0b6c19c92d902061ce493f96b6addb304463595bd020e0d341e19052add72e6465284332dd310ec22756e780d609ea9e4ce430e8e1d249e48e3aadcb09d4b2b8075043d5b8e1e190f0adc35b84b718bcca7931ef49e456e39c06042466456e197323294b6fc43b24f15b768008f6d026a4162b6dc06b2755528e03594a2a4ff49fc94656d987ae43fa5ccc44117315b4e9e994b0ad2b10f49504e438e56390a952c5dd25490cc63a18330abfb06641d655e7a7260c3aa98c0870bea078aa59c00b04e93996a2592fb04ea01d42e7433182160cc25ccceaf06ae10cc07694b305b639945bc8a6914d630445cc841d048a274c18788350e1e1cac39188410022350c21e95e69ccb52cc16d8eaf06ae10cc076841f2bfa399418782452d2a520ca984e65883e1c3c3e2895711563992b19c1332906300c05f80871e7d57f620f82db086657f459854b39d5e0d3c0768edf168a31ac1de841f048a10cc22388a3106e2534a5992630e620fe2af3cbcd2ba3196c9a955178332430a931c20b28e6059c9cc504f83420eba68ac1090cb23452487c03d072d20b61b58159072d1c7e204839e8e3b107c3e146f18fd6448a0d6cb931002306a0a1c391061d03b6076841d077e545c22341058fba195c62040ed828610d4082835701da0ec41ef8edf05b61cbc20e830f088e0e4445192bd106e413a076c105028651f41ab813301da5aa46038157883a58cc4e940ed8e5e0d3c21a92bd02ae0914b6b96cf061e0e5caf380f501da08d416f817b14165a0401186f92ba1055e3978edf29b6107406a963304190416b6c83b1028610d4397871f0896228c41b810505b60c3c1c783910fae1904a99910d211e44042b5841d25c904161ef83b1086a072438e844b1142228c45388a5108249f4445883710ca1ff420e904f296658bc13096d31002576c3ed83af020a0d8c117815706d21cf43a081ad105a498c1cf87770f661bc448789d31499498e1d88239055204d4106471f82861cbcb6c92bd07220ec422588a3106e107418880d504191c761df81670896228c41b92628cf31c7c33c871cadb30efc87f56d78e5e0fe2193c3270fb55b5620e820cada7228c41b88a12976413ab68c1b503f55b3e12283108287050c20e83bf088e228493e87dd0cae3322b66c73106215b1608383a8abcf0b6c21a95e6a927524c4e956bfa6f2) (ReplayFast.packedGroup 6 0x5b144a5962cabcf380c5e655c1a9860bfaaacc1ad1092258caac55b78eee049ca20548388764b128cfc29d233d510663594d52a594f86a6a954a9cbb049c72e53c981ba311a9dac0dd17254bf630d8592a5cb18bc3108592a4d320d48bbc8411001422eb768f3f21e20a4c88c4e5d973a54b441a88411e365ada409c81306920d345ed481397ce0d4c60d4271968a319c2f881e28413195c64c41438c2623842b8414182160502093c1270e5e04cc1048143024e4af412284331cba204cb674143824e1cbc104814304e20ec4b678a2381aa277e20e9269088d19e641b820c84e3049c2198209048a38fc4ef813304e21e4c12284332dae5b3c1cb830f01ea510411a82df0042005cb4086f9059a14dc05c4143886608241228e3f13be13ec0938793028609c413f87c105ce0dc48bb8a230726426c84586ab047e21444938678944710cc10482451c7e0c3c20192fc93bf4b9451183b1024e1e4c138841d13be4ce695a84469447049c0998a2304114b9609387930266050c1388209048a10cc5ae8c9f22ee325c2f88273107220c4b678a23061e4e741d884030016077c0ca8199276a2ec2511c24508665b5cb6783971027010c9ce42718412049c09983df04e24af4b544271824e1cbc104824508664b9471f814301da288c513820907be091409384332dae5b3c1cb830f01ea05ec20182df2726204c1389680a5cb082409983df048a10ccb535177a2ee2d72931c82f03c53d6e9318b5c8413050c1048f5b07d5498e1c98793211e45de0b88c9e9eb7049c397814301da082477182db024e498ca9e4ee398aa4a0499c4deb9bd645dcafc8f6e9bd73d6c149829f22c5236632b88d893bf1074972820b13a605c45b649db883a243e0b8820a841304cc7718209121e277c0a181270f764f24a4190ff1bd60d5c39789db166258cc29b93e0a7932fe4b7c8b5c93bf0b6c4ef806700d60ce2487c14301da288c51381271dc61eec1048133121e4af439793e129b65b1c9e4490f828656dc09342099dc6100421e8209121e520c87f8357293d243e0a1813317f22d744878bb0ab6f56dc5fc42099dc610f42008143024e10cc0768bf9176256dc95e839b192e059c06f82092b7f585441a55b78f1a0f0c87f91210f421b643739119051a43c21c5c40907160c3a999d48317f20f645ae4ee382863b7c87f8ee301da520a771cedf17f2315477193329dbf3b7c5fc834d18a954f63dd84331d4e0c3c31183910fad4bae7b991a5050a45f27adcf53050e3d6a0a1c1431a22049a0a1d2eb024e100c226872f0866050c3e8551788660944b7754e7802600840c544538876114aa51c6610376089aa28c4330f221ccc3e852ebac6e049a950c01504e92e663f2872f0ec109ce06f8208824f2e6409382730872498e21e902f9762539c701490f810a06641e090c5121e3cfa690c83510824a82534c42b13a52786931884484e72e641398d2114d240bc15b87eb22223d448b0813913c2411a817c25f18aa2fe41a696e094d310cc0938401205e0914201830f1bce1ddc5cc82732b6e29a2817cd21173209cc817528182163262690cb9904e63154a8b8bf90fd63482139c127087609cc1ee83db293e414c1a692eb2cae4a02975c27307ba0f6c093843b293e4ccc829cb9d2d362d12139c127080610cc1398245061e1d740604273824e09cc21d8ec520a509ce0938403086609cc122830f058e1d640604273824e10ec06082732cee0f0c87890ff051a1d7c88c4273abce380cb71412784e62e640938a692b7e3262950ceb719313b467cb82991eb109cea518ed107b60f74975812705b629a4099953d0dc609cc36e93a913be040ca4f9451010a337c9505451a8a22c92a9ec433024e528c768845507b64bac11982db14d209ec9c0801b00d657049e487532d45528e09392eb1da229a41ed820107ba0b6c09994a32a7a09cc36e89df25420214afd52a19e7a33847a392a105320e1c79c49df88665bfc4ef553daa7a4d1c10f5451ad6e514442155fb96e256fe21586572b7e57964ae87dcab832e24604842b1d6e56fc42149db93ba276c9e4555b9ece3dcc1468f96a94753044ae9451885656fa4efc9df016d4bae09392d9086643063ab84549da351d4093cb992946049c76892eb1762514486052eba946049c76887eb22c24bac9d55517869a3aba768c25f07ba0f6c76282752cae01d4b728ed12ab5527e5c4969b16613b46b7d8ed1206659dc0838085164951461ef969b16b94ece04385f503c1498e41881e0a18331545d881072671049e5cc812718aa498c1a690c122214bae77686610f464582931cb99024e2fe486081271a432e6462a8a690856091421990fd222257ec1908d21106a252c93150c1824e1faa0eec42b2bc9049ea5181dd024e10cc22a83db07ba4baca4f8be7168a2e740cc90c321820a343af90caa5d71154034806f28a1049e219845507b60f740939517293204cc9d996ff25d6556e5f38b45173a02140cc8f32aa2f10cc1ee83db024e11540998251016e5c14a4fd3332df62cc4a8b8b88824f115409993d3037a02dc00e812728a35c14975d3332df659dc81941dda9460f6c1ee81dd1dda19843d1949f026651449759333168a31a404281a11e65527e034806f293e2f9c5a280851e9d527e9998c0902164112a4cc75d06214bae5988c0f0342))))) (q (q (q (ReplayFast.packedGroup 6 0x4eec39487dea4ef49dcb6b5633adca530609380ed1856527e64c9673276b414c41a50c3a76a430c65280ed16f22f340938c4706aa106c1eb96ad08855206a60803f072d430e9da8bcd024e5b941ee83db16f23044afd90c29d5f0d547574e139c263cf29dad3b52902049ca548eaf2d4e0d54b4d8bb0a90303b4690cd2117614ed69da96e89c27384cb5c53b587ba0f6ca4f81272c6652a40999481164a4ed40428fcb1c263cf2861c1330332021486196d31e7949fe1df927e8a1b143444f934c9a43049c6908c2aadd704cc07e93f51f995ba6b7096e52dd22ec459283bd0de15ba6b7096e5024e5ba4a40d61529015ba661592771676107c941c44725065742b72c13d2dc710b49c756e1824e5b84962813d024e10e4b70c0ed18562ec4690cd212ce55b6eac88b70adaf30ac620841f2d8b195cb54d60f088d5a9e5ae835516755a8e0d0819917955a4612f96778e72040c19e5633a93e0d4ca54562d8bf6154c23f92feabf7311c1a98c10abf30d4c97c55e786a62fe2a96c075067954460848e02846b08d4119833aa98747148b882fd1ff953061cb926d04b152a659d969b1725517e137833ca883154c2fd863f08fe16429e4cd2f00ea0ce2394c7390e51409e80587ad204d4be6adb94c0a0a7195cac94105824e311ca39894b24fa04127adc7bd25f13b6e0218045073934be19f833910271b8c13d42718266384c9e48fca84d3002c09541ad886a049c0c993f51fbd04f609e82691db606b421a8127102609c47e593f508a61cb41c88f5b2212437417e8d2f183509c6093813d1026035413481ad1db610d41d8813301fa114c4ef8f5a84d306b43f2813d07b60f740d68435024e204c47d826904e25ae41214271876209c41349052a7eb037406f8c3ca0a704cc22a8f3d1f9610ec9da81072dee40ca134c133032603f20d6c127027a204c75781ad024e04f440983dd07b609a47e5905301ba090a829c43b02665bac79e41ad824e04f440981ad1d5d0cbe1978b789c275bfc01d801501ed090e59d808517b506b60d6843b024e04f44098133295219843d1910e835b049c09e881304d23b6c1218e130359090e62a824317613b6e09e80ed07be3b8a134c127027a204c1ee83db20a65b6c13480851db5204e40983db13ed20be2f88cca84e3306c5a28be718ce02140b89673105e09c2477c8ef0b454f3e2ad86369a5f34bc59d53758eee1e4c3da85f1188549de9fa8c2aa4e7106c2245177908a293e41881de8ed70e6c936876b0f29292e5258a4f0045384e20d84491142210493991771c2549ce5ce95d1168949b61cb86c3073534be6208d2f24d749bcaa8487382161d0c32b84ed10e527de9ba89f718a906b66158c47083e112494181ac9cbb195c948477f92c61f82197c085182109a65928243820e380a09ec269048604f43bf812713ee10d42299441065d114e321845293ef0d3c1a48c2a8eff09a40938c5501da4dd4a2f90fe88a71cb43eb419b92c621240cd4269827a10d412187e50fa21c3c1348453084e03741a482d12ce61de6a61830288a7090c09e84350fca1f443878193024e1de4421845303591de60938c3d01be232c2848c4084d3090c09e84350fca1f443878193024e306c62e80dd2ce620ec467850918c504f609e826924da04f4134812726ea107422483a39cba2282134c12724d504f6093837104d2329462a8c2b0856037409e4269874609a21ccc06f037909a6a96842d0486049c1348c472792109c1a482d124ee0d8c1cc8c47074b0b444494399884e20d44338207279e0bfa134d52d085a090c215826901ba0d241689673106a20ec43582ff047254441cc41e387b202140f14269824e2ceca96842d04860f1409389f713f610acaf3820b14d2059c1cd8363064e252ca3987c50efe1de41d2895d12be204444782d907561c6c1349272864f49f444583271125579e72e8834ab830b4417f55598fc21d0c62053cf82ce4f3aa96c1272a5a20d493e9690a90f198411343a38486049c1d18ca518aa30ac214967301ba0d24168883b107e21ac4ab82ff04720e740c295ad193d0e8e21683a32dd2090caac834928830b44a20836305a2109c4499481906a59caa20c0dd24ef109c1cc839b04725704a4043a3824e54b441a927d2c2658bc5ce8d7318d10cbe099812701fa30ac61e80ed01be521a121c32f0f260e8c093837124ee5104af380dd084e090aaf3d27702163264940c0dd077e277a09ed673250204f2a20c1271856310c076841d26ea2cec22492b5121d49de62a926b983610749ba926a865f0e8c3bb81272bce510493b80dd084e0dc4121d673027b0b441a48835107620dc933886d1126208c43588a3065e0cac117813d06060bfc3a0873d050a1aac0158243109a0da44b98a250fdd49de093877707465104af3810b24ed579e6158c47083a4dd4aa5c449253f4a7ca39457382e217c42b9543f82e258aa0f0c3d903c149de9f08cc89f8710ec93b4f1b8dca1e8272ed27d074b554462043a3885a5ba478d95591cba10b409387e5032604cc07e82d10692109c06e8fcd074a59cc41a886d06560e8c44943a5820e552c41a889307460e947f99005287e3f0a2d3c54b0bb606ac2d35559824e556278dc42d2dd23c6aadbd67329ab499c4b153e1a9aa59ca78dd5b70eee049c78d95592bce4f8421482d10692) (q (ReplayFast.packedGroup 6 0x1e52aa5c41f2a954c5e1229316af075e14bc1834f06ae2df2bc2ca8b151e0d2c5435783972a0d345bf52b7959a107c95b5781a0020bf48ba40fb819200ec07d4b8b96fe2e2c1a98a8eaefb0d141a48aa4956b5df455a835115415dfe1aa834f06ae2f3a25ec08709795df61a3834b153d5dee1a6834515715de600b800b0321086632a81ab04315dde6e992b524e50cb61a2832caeeb2c940458bb8865b0b44196572d885620dc4a68dcd0f8a0354b9657358f0e5cd2bb9c7832bd521a63bb8868ae930d94ba457578f325bcc8f6572f8d861e5a995c7690f2e1a0c99556f3ade65cbc64356f38f065d5a427c093109e4d82b51c0672de602e2a0bd6a3282d384e7098bef07662fe2ba1c3b3190d5bdeb7b974318e15dc67e58f3d026a40cabb7c03b273509a60068268aedb00340058128aed73fcc786829320055d1632b810b2e895da63ec939f2bb5562e211958aaecf08ec5fc55f184ea3b1403a81f6884b1094af85765921a58baad2d5a50f715d8e0d587f8aec306dc03381fcabb30ed4aec547f8cc251faafcc42f087257e2bafc29323495bb621196ecaebb19849f2575baada59049e28d792eb3559439457578f02320abaac017031d5d4e19491a4ae871104ba1575188320e0aba7c41908363082ba6c41f0f8910962129712ae9750443b493748edf1b943b756918fc25adcb4883aa908b2114ae855fd87c258da422c845111e57f2ba4c2d108422042afec365076e57f2ba3c4e328295d163a195d4a7d71a3c9f5486982ce0e0a1b9c4212dd9066e0cd962e860321a4408837306011cd621b8734ae875bdc1eb8b4eae83190464f568d86ca111cb4683aaad7f5afc75b52618c0e4982b9fc43708294b2e96588a32e7b0f2c225573b84920c4297cc0d525f15bf637d96fcae73108ca6089d2ae6b108cb9a57378baa07e2b9acd2127e95cce00e801702552186430892aae630edc1d645158c7e18dc28a8598ae5f1e1c666572d8e1e0c42a26c5e7289922560b78423112a0dfab95d2e11bed5ca6211816f1db637daa54c72f0f221f423cecb5d295205bc862879d21215c9ea4f8446ae4b0ee41df8c708f3b4f4c3ce572386ca0e02b90c75106215c7e26680b8ae3b007400780f8ae37007407c530f908249f498757198ca6195c6635717876e0dfab8ac4192d415c4e1b283269ce3108c73896a0ae230d3ca49c41d29255ab620e96acae1f53049fa570d87924ce46fb5709848e02ac1664d2182ee3482b82c03b01f14b1e21d92c6ae0706843fc570188765bfe2178454adf71cb43e756f9ae1222829fbc45f27ed231e1fd88c6adef0f2c1e88b5caddb0ee41b2865b2c26380c9d1895f02060b3c447960506715bae02280f6add30b3c12f8338adcb4b8410356e18efa1e1434056db82ee5b663c38382adaf1b6c34e55a78eee569aaefc5db2bbd5b4e3b4967d0f415ae621d8d10912b220c44a53f780ca4fdc6e24a4f949e20e2757c7711d5d5ab696596a791465a861e58446a8cb010ca3254bd885652f241ec83d040d4e8602193ba8ff34e84b17417582d605d43fc43f585d20fd2b4ec30d2bf71afcafd568985b64b04b23c30f008a58ce35c825aabf700fc12d55f985b64b4c4ae8843261d569e11c8380a9ab5c2c95c54c1907e255c95c54bd906e2534105837b28e54d1e36e9346a7eb108c0bb820aa5a710ac41b894d25a54dee1b2895d12be220444787fd07060eb40e787b4a6eb1a0c3cb52f9859e0c4a966d2cd2c254b0e9cd830ca1870134a5e4edb9072220c1bf4eaf801e0dba709c3b5077631c2690d2e1070502de0078017016d1e46189830f07130114a7041ad899a172a09ec46b08ca1642093c0fd1fbd03b69ba92f924fe04f40768435024e06b422993f51f960e2420e8355187a4ce44e9438998560cbe64c8c972b2253546e941ada6ea4be419781ad24fe04f407681270eee1e4c3e483911c263b6c2258fcb2212437445282fd0ffa3aba197d37525f249fc09e80ed086a049cb758fcd08a6569c76d90fe835b04f40d680ec827b4dd497c927f0266049c19780fd01aa04f4690843d01da10d43dd82012586114c3bb87930f1a1e447098e3b1db6112c453882329820fac1c490c326f5530697c937524fe43fa97cd37529813486b70812725f23482adbd5d126f2374aad3c0dd185552a65d8819916b93486b70937524fe277c690549fac2a2282690cd2126eb03b493b813ca5f30374a54527788723442861c26f2d120cf276dc35518823abc32b96469d5f4dd459d4e1396ba327c64c85f12b4e5642097c657025d231e19f833b00e24e5225fc7a324150cbe00f801301ed09c612596a08487196c10a4105886a1e4c32087d681db049c0828c4701da3abc65240ed820a03b409383dd07b657ec19782711e79041612181050fd644441aa949e8487041409380ed07625b5a082c243020a03b41ed83dd024e04cc97c84bf010a384a25fd5b72db5090e08280ed07b657e2082c12701da3104ac8895f118e25744a6883707b60f741218bdb1676041421595ad04163734b4e87770f8a310c0b380d50e1e1ca4236847f18661bcc2fa84be8e5318fc291862d0b3103b639496e5194a03b45bc8127188e0d54b6c4729adca58cc09392772dca49fcb72813d218610f4093813321fe0d5464c865701ba59cc9f08fcd106a1ddc76d927d01ee) (ReplayFast.packedGroup 6 0xa643538d3b0d9e30c437a8fb112360be49968c2e9a771a9c14c8ff91fea0be436694cb185d34de29d85411a6e3fe47d88fef18624cbc35290149a6f1a8469b8ff51f5630c602e8c309a6f3ed4350805f1ff630c6146831f01452bce2a094630a8a14ec07e89790ea21d5c6958af3203e3fc436680fd05321a9c37a891b265a30bc17c902a985f30bc618823f26c20c942768423006a56042834af395e612bc80f4af3a03e12ac57990249a6b0be47f54d2b80d600fc15980ba95e72bcc020901695e701ac05c8605090a405a55dc0410172181424249798eae401a469c5450a7603f43ab90071f72151429d80fd0eaa1d443ab85410e7225e402c8d2b1a6a0a9436688d302723f5c69b8fc891a71b34152805900f603f455d8af515e62a9c276842705924cbc69d8507202a234c2b0883f0052083a69bc6a11c5e028c48c834926c630c4bef938a9a6b14ec2a287570eaa03f48144d2b896640a24bcc5450a7603f43aa87570a8225e480f86e128c2127400a800b0cba4d246958d391a6e34cc81084b71c96404a699c66f2a3934ae25c84bb1a6619bc2fc84851a5a34aca8e4d338cba404469a8d331c971214243858d15ef1b0494349799f7201ec2a2853b01fa1d543a887570a823f9c4bc897d15762bcc815871515fa18f49788d870f9e0fdc1fd843515ca2b5c1a88347154e2b2c16487470e920ce4725934f2a9a3ef40bb8af69fcf04e47e8954d1f453ee62a2853b01fa1d5c2a0930b203e14ec2a2875701fa401c2a0853b0a8a1d5c3a8875501fa5f7481484b30d9a016439c8fb902723f9c7eb86a10dea24649b193e3141a5f7c1aa83491f46150419b925f18993f9e7eb813909661b3402c87390d421bd448c936327c62834bef8fe7056252847d157df8ca230bc27695d511ae20dc465889704e6141c2a593ee9fcf0be4a528fa49f7312cc6808aa715762bccbef82b11fde158438a802d00522bf47f38fb90c7a51143e757df80f60b34997902b0ac200b480b57dda0520a947e557db8db61bfa051c6cf01451dfe32d93510e8621243bf57d982e2293c48747d58c9e1f52beac65f0876088aa45c02d0d5211ea427c2f9052e213a1c4c39107114f7e01682a70d9a4f7c9bb46098c12151c2af948aa67f01a401e933eafa75f4cbea8f8aafaf375c48a881910b55f5690a84b724695f4ebe98f93095a487abe9c4a909623e1242bc06506424fa442b8358afa3019c05c5435804e0a2ca1a56bd80565af2be7c057051602429c5c6d52715248e28180331246509abe6c6390b215b0632e95e081ef03dcb604d0f8c9a343abe5c06b04f15f263128674af8f10c43e857c58be619a2a3fc43b28fd4ba63f387d2a50f18e42fc9286862b10cc12283148cc7198c9749472af87353c9bc821492830d94b81471d92821c72be0c4310fca064ab8cc6db093954fe211820aaa4701c427f54a784ee09d4341953e84af095412b800b0d0609ea2d3c6550b4d242602c89089c575534715487b805621ea616c41d185947763269718a0f305f4a914d678c72359a08bc035022d25ce20780110e1e0ff418942f580ca0bd2438c87112e5416603794a69adf10846b74d6b884e35aa33cc679108541368ee904d20f20c8482c51dda36a47748ce57bf88521f0abdec01d031530b62138c2ca8db08cca364c9d82f63272bddd2d52699356641b8dcd01aa10cc18984091ab149ee6ac8dcd081249ea07bc015001603dabdcc6e90d395e464818666aee35dc4bc88f1902763e8abdac047090d5b76b6e8f77af6a3c9c09d8fac8917148424542e585ca1c327bacf7509563dda8fad1f5095a47f2bc4d78909095ede5bd8b8b9efe2e2c7c657a7af4e1662251c68309455ed609b81391e255ece316861f0b295ec621a87d69a1f343c333415d82ba062aa55c433061e52ac1895067852638da82fd06720bd30b62158c2caf5f140c51554898aae5222877cf3d220e0a4c8774d63884e358abd6c72f0209419e83382a1054a3a22bd1c46b0d321a443d085c886bf0c841af5501861e011407c520d88660944a80838b072d2dee5bd9217095a48ba5c5c4ab1f0d2dee25984b924192a1e5c58a8706ae5e8a543cb7b150d535e35f8736993b156ca6b4b5b869e305a2f5c6f9260d0d7e369835e8bc30f6c3f545d78bae2d642f08c9c8baf17ac2eb8b5aaf130134bc4438b88660e2ab40c4352d021f5abd5c40304455ea620e8446a4c30f7c0c29260af4b5e9454442c584620b12bd3d32f07395e966e98a92809f092c02740f181e2008aa44c36b2911252635f8948a9af0daca6b57a1a65e5e8287cc38f21f15e8e544835117155e862c983950b2156662c09598a80b010ca0242c584660b12bcfc8371ba556e621995b8af3b1af4241448b8d7a122abcdc40107ee0e7abccc03d280a02f2bcbc36b073d5e5601e839eaf2706040275791827204dc783578fad8e00122efc5f30bbd2dd6036803f0175177e2ef85e916e93a5e01f9554871b0e3474b578d83f20e3c0fe578b877e2caabc4c433008e012c18a578788120fec1cf577f87f20f7c6f3577d8d1e1572bbdc1b50c02172a5e9c6b928f12dee1aa8b7a956b2ad45e950f9a65e0e442cb4c158b7618225eec323063e43e25e9cbdd2ef65df45e94bdd982a2f741a98ac8a36b0c8c18f91b4956b5dfc55a51dd86524772bc2c68f0d06))) (q (ReplayFast.packedGroup 6 0x2304369823108ca1b14aa495191d9a3ae49c6852d287635c46e793af0ee9538e1c78d78a75f01bc01380291a724ebc6d154cb8f7e104420386e12a9a0ce43a5549594060afc6fe5407aa9224a418947759c92015c7358411080e0cec77093e90eea217c6b8880d00de50d404894071a714ba636292e92a3234e2974cabb0dc23b8417380571cd63fee09d94249407280c25282ca94071be411886b920563fec5018abb25d24fb63af8ec8a5d34ba401684ad27b239e472a86d5078a24e478083210ea63be29ecc7bd0f414ba63af8eb09ff73fec2528cff0ebe3432815c7bf0f7a119cb6b50298f7e18cc20986290c423ab474c84670edd40963d887ad1da9407e0ed81d51b3d3f9e36287bd0f763f9a80bc7ad1a11405636f8d069407280c73f8abb1ff61be47444a03894a0b2c2528cef202a3a0c25682310d721be472d8e390f7e10443de84070d3a405c19d8e8f06421bf450150178ea63a5280ac7bf0f7a08c42338ffb1d121ae4b6b4ffb894a1bb41654ff98d9e015c48c891f26c6203424b81a10f513fd628184789fcf16143ca4e4b9d6a3a7476986e115751ea625c952a8b73015c23387bf0f7a08c455d869d0d86392c7f387a90b721ef4314862f0f421732725ce4b0f7a373c7748ea11dca07443d4802d012616e44048ff19d9a4bbc6dd4e4b8f7a392c7748ea10f5212dc2dc8ecc9c971ef425d84b91d5a215474e4c2f9d9a12cc67d45279d6212b468644a585660af425284a70a4e392c706956f185e18a43178fef8b961e8a7f5ce85095e3a0a617c4a7007e0ffc20693d91fd61b14a9093670b0e0e6c12e93d91fd64d9c253841107fe3fbc617870f1a953fbe3d68e53074e37627f5cfeb0956370c71e83a71cfd3fae7418e41074e371a7f3c7ad1df93ef62e694389c9712942538e4b1f7a3f262dd8f5e9f83353476b4fbd894a129c725942d1dae392c25284a7057a50b46a685269f7314ec9d687609c970af425285271c96354e6a98df49c97129c01f8fb92a424d7c2c38e4a9f7337c47d8c4ab1be9392e253803f08220ffc20686c5090e4d9c1cd95c904b936f66de84ab095e3a726deceb5096a3a626a9c4af1bf1352e48883128a4f0b046fe44a5858212946a585271d71352e25282c104fe392c94a82b31c9239ac9b180651b8a4e2c9f483191c1a16749f68ee08a4f1294160827f1c964a5415e8e890566392473583a71b9e1ef42938d711bae1b247f58ee88a4f0b0415982bd094a3a2472483a71b9e00fc20884071f820cec7dc44a59c964d8c94a82bd056609fc3df8dbd094a3f243678d991a96149c3de86290c5e354c6ee8fb11b8e172c03287a927d21b7c6ea4fb18dca13341d04d4b9a9637749ec8dc700ca37149c593e9063216749f68dd49a971b3c3df852780c20e9c13593e91d1e3a4c18c8d4a894b09fc16082b3057a36f4293891b25de129436486cf1f7a3ec2252c2b3057a392c6de87bd094a3f247068fe70dca3fae2e387a89fcf4d8c13f929527d209ac18c87a30f7e167424b8fe69f930acc6f24fbd8566119c01f87bf0f7a1884317823115761a7471e86c3049a394c6dc8d8d09a607940ac85bb292912967de84a51f913f9e6a58ec09f930acc7e44fbd85663ef472a80651d8d3f266fa80651bc93f1674180651c713ef615e8fbc9f831334aa64fbd9d2613443d88ed69f7301a40a584cd025a02e4b3c8f5e9b7b36f471b44d189a2538a6dece5b074e36f473c87b11cce16f43d14e4b857a0b043dd88af1c9639ac72d87ad1cea1b0c73c87b11cce4d9c72f92f50d4a157c23d8589006e3642725c2c1056609fc15e89190a4e37f26a5c6df0e952aee3df87bd04621194362869c8a4f1efc31984130c5218841188abb08ce149c362876f1a95149e7258e390a4e39fa725c4670f7e18cc3de84130c5218841188e4b0ede1a743708ead286e3be277dceef286e3a92725c6bf0d86392c36787ad1ca5392e49987ad1de52aee1188abb1c963ec477d93771cfd3ec636686cf1c813bee49993771d4a1d3c7584e4b8f7e1ef411884650d8a1a7436f8d4b9a9635363d88e929a973a4c3d68ed726ce3bf255dcabb1d063b04a1b87ad0f623a6476193671d692aee3668abb1d1e24cc777875d1df52aee36694370dea1a7c35086a3157634ee752875d1d612aee3df87bd08ca1a743758abb00ca4fa442f88c11a6f4fcc9c54c2f92423a2a579c9211d9d2aee71c8e530f624d9c72249798d4a1a8c755496f8daa0a046eb92970649234e21892e88abb14ec2a287570eaa03f42ae90288ed701ac15b80ba8abb234c2a2853b01fa1d5c78b85450a7603f44bc87550ea21d5c2a0946315e630bc81580fd1a6e019c55d896f0d42407c7fd90170d9a019414680a30dea0c6448d8919025604b49779363001a197c05c876b204a19bc2ae476b9bb650ec7e081e51f89157603394150d9a019437a80a312320c649b19403025a4e2c006801d019e1674aaa80b90cfa4d7c15e8605044610041fb840725e21dac31b825d0d0e157269bc067157634da618c2f926c12aee9978041090e1214a5a8abb01721b0431c82c703de5f242ca4c2f95e61504a3185450a7603f44bc87510eae30c46174d37a03e12ac80b4c31a8c6407c25584af1f9e010424384850d0a18e46a68d4b204a19ac55d85750c6e005427c4c2f8a8a14ec07e85411a6e) (q (ReplayFast.packedGroup 6 0x49b469783130d3a57c44908dbd18c23ad47668e671a4e3a746b68e851c8a1b5c8da803301860a2411593f698c331847208d311ad23a646cd822b00ba11742b3895a98c312a46968d651c7a397c6cb8e7f005e030c115831f05124fda3b7c4a70ede3184063803f00da02f45ba8467082218cc118885d0296034c0118ec3193a50e2761c0c708220ffc12a825b0d7e0c4a42ad3dd284605923b7cec31ac21dbc7508d6104621b142778e49018e362c735828b25d11dbe76184bb10aa18a423382310c421efc31984130d8a1dbc0638d8b092a3b5a42ac7bd1d3a21547564c619d8633cc25380c71b161b1420883ff18c2352a761c4670f7e18cc20986290c4208c476184b91fce1dbca01806d1a15500e76184b904623f9c25384b528061efc23386290c4218cc209876f1a15500e11887bd0f7e119c34e86e109de031c2088633081a18bc01f8b7504b20b9c99193dd28460594011961f27bf052c069532382663b4c0a58d6d1cce3914146902580ba509280bd42303ea0e6a7f3cec3096a12e42538fb9a9ba01b467d8a031a153c6e23380c7082218cc1ff823110ba02f406983130046327412a4ec39ac237f26d7c22b06e202f40e4845d082218cc206862f029605346b88d3901a60174011979902a205946d1895b27ba159c7664d6184621ae481544a58eae3b22063c4a5018e0ac415a823109de1b0c6b04d8180aa07443d44d619bfa38243d68dec92674094407ce910f563a12252c4a51be913be3df87bd08ce5ee2252c80f094a24cc67984ef018e0ad467f86cd056233bc13f87bd0f7635843d68d092e5e1e541ca855f27de336a6b0c0c7056a12944078cff056233bc36190169267031c252880f15761b9c68544ef818e0ad4252880f19fe0ac41ff840d094e12ac2578cf319f654842c28587073613ba461c3ff080e19cc22793ac91831d5c775480f818e0ad440787bd12863ba2407c0c7101e2aec37388c10f5a1ec476b8fe71df92306063880f15761b9c1588e92901f12cc3668059018e0ac413f8ec3101e396c73f8e911182092c1229377005a246c48f92ef101a207404884fb026604ec09c8d2927623582407cec3018e09fc407890911863b5449981d11bb23bf42de8e62926712cc02c93de91870164063827f0f7a1eec36188c1072a230c3d4880925de1e542af8d76918724240ea81d11b3e36046d28dae91831ef43dd972e901f3b0c755880f0392076c0ea81d11d3a365c6e185892645203e7618eab1cbe12cc366805904fe203c78d8a0c901f230c460880f123e024c6f98933005234b47528d97072a245a78dc59d018e398c7564ec3818e0ac476187ad1cfd3b0e13f80c7056212cca7f891909661b349b18a0d0b3a398c3d68e929cc71ef4a194e4b8092549a419c8331c8a3954501c7bd10a920ce23387bf0c66104c3148621046239543b786c30f56394a063c0c71bc9077e3de8f1a837f12ac6dc40c783be246494a84a51406031c676949504fe4cf468487ab1a1633ec3de81bf25a233dca628d0683bf129450180c7292a1eec0ef8cf3267a34243d58cfb1a1a19cc2f084ee83bf129406394950d9e077c68487ab19f61ef46858833095633dc42ac6e510a920ce13f937683bf4cf450140c794064cf4a4a80c7252a24640ef84b304fe20cc36789790de920cea4a80c710be4a5448c81df096623049c5859d1c5e2aec2468a03057e1e8c375875122a9077e063929512325254501827f03be20cc99e86cf1baa12e49bb4dd59d561eac74e4d778d4a12e49fe48338f7a1eec6ea883318c23b0c3d58eb4906720cc25384c11c5e3af2419c6c508220ffc310862f2a4224442ca831329c5077e50182bf03be013455d84ef09aa24a41ed932f1f72532c36f8ec683bf280c99e80c7252a246442f880d10b24bbc02b94950f7e1eec0ef84a70992398c74c94351c5e00b440e8d311d7a13ec35f830b0e6d077e4bc827f03be12e49fe87a90abe0724308824d8ce638420efce99037e3ab2063c057292a09fc06384a7097612e425981df1aee09347258e5f1d324fa44194e4b88ca015c3de82311c964fa4a0194cb25a23b1aa01c7bf0c66104c31486211d8239e63b78ef89c971efc31984130c521884731876f1cf135de6bb84ef1cbd35de9f484ef1d3220cea658ea889df35e424ac04d08220ffca0341df9cce4fa472540c794061ef43dd8dd51c12280ca4a8d771bd2015c24a891f101a50d448d92ef123225e443a831b04fe4fa46cc86cf04560ec43d593af08ba00b440e93fd1b721ea43bd87ef09de031c4b187da818f20cc06381df032e1fc224ac97904fe12529d7c7bd1d5a4b44754533d8f7a1eec6ea4d779aee37a26eec80726c634da6eac3912e5d35de13f805727d252546cc8abb0d9e4ebc48c891f101a50d46bb86e10dbe3b1c55d827f292a1b3c6cc805727d24ebc48c891f101a50d46bb86df26c6280c6ea8ed72a9235226ead38b0b3a1b3ca1d8de31bba36bc6bd806f267935de9b186c51aee3504aa49519029203247698ec1280650ec0378dd4a75f09fc02b93e915761b14026949514060afc25287bf0f7a1eec71793af0dbe3bbc494851b1da61cdc3d593052e5e3bda9d7ce2f00ae4fa455d952b0dc24ebaa95cabb0dd6318477753af95761bac3ab87511c5e3bd23bace4900ae39ac77093e910be2034a1a8d39008a) (ReplayFast.packedGroup 6 0x1b0c7798db926ca369c767838f09924c947458fb91b02374247fc151007e01240228d031b4e34f40b88df2804b054406396530a4e009447f4d3b80c608c475286bf205125e623381510f7e18cc20986290c4208c44bc8efb286e34ea6b8c151286e39ca4bcc9791cde1d7473d497988ce1efc31984130c52188411889791dde34ee35f8e7892f3246494a89791a6f031c9764979818e10441ff8407067625e43ae83131c9a217419088751a0525e60a880c71cae0c8443a8bdf099a3432293c7bf0f76535a0c7c781180902de0198ff480c7018c2ea8527037e018c2ea8dd500c6175431786210b2206fc0c78c5f091a0544063890912f234dc5ff84e9016e1eac36693ef1b5934de2b285671a1202dc6d649799ae206fa476c7ab11d9063e62f89791d42018c2ea848d031e13a40a886210f7618bc29385911dca599c3d7856518ee3a24774838f1b8525e60c780630baa1ef43d585271a123bf414989431ca5182668182a51cdd063e03185d50a4e317c6fe80630baa18bc3108591007e05440638411080e1b344bc86091d5634eca1d8dd91ae2063c69b8e529ae3182447680629a77054445e92ef1bb636b405b88ed8f623a4205bc0c71a4e0e3c05b86bf0ba65592304c7ab00c5063e03594b1029634bc7624063831e018c0df86090f5a3a12269c59d09a518260df8063031e18240c788c288f3246c48c891f25de4d8c40684788c131eb474a41bf98be37f2031cc5f1bfa018c35286a11a75018e0df891b1232247c977880d1ada018c70444798d9a00b49fe8d81141a386423c854b0ca213b44764063a6c6063c0a880c704621b0ca9d80630c123ab473f8d971ae2138c6798d9180b200a40ea80929ae34d8c94a87bf0f7a275434e86e70dbe38f4754938d0e863712304c0c72a761b0c36681510f7a1eec3ca855f08f635dc0008025006e00cc24b825919b6344c2ce84e30d66053430486051ae106fe6b686cd031e05440df86f500c7031ca9d86c30d9a063c0a887bd0f7636447498e7f1b2600dc3ca855f08f622bc9b18d9b1b4a398c6df859d00c6125a6cdc6cd091a05447e293f3092d36461518de8837f054474886f5054639d20c7cc5f02a24cf40c78ee51dfa1b344bc8d2d1ca606fc48c86f51a6f0a3473a41bf9a5a394c03286cd0f7a4d8c24b859d0f3e1b7c77b8ce31ce9063e706818f18be054406381bf1a6e366c6d14d379b623a820dfc1bf1bca34b63de8942837f4cf44bc8151018e34b43ab8d371b22338c9ec8ea90d0606fc6938daa9b23031c72f81bf1b22366e693868327b134de36692ef12361bd41468de89a5b4cf40a88d9b1a6e22f49778d2c9b873a846d18db19b7222bc9b193d90dce34dc7244d9b818e0e3c0f983e89ae3138c2e980be831f317c2468ecd1dae1b3499e8ed51d3a3b340a88d9b031e36c46cf8d7119f5063e3de818f128639126b8c151018e18843dd862f2a760e3c2c88ed51ae21e266028bff0f122faa6d8ce9d02a2031c310862f007e115ca2e85911daa39140c78d9f28420e3c0f797549b373a747668151018e1884317854309d2115ca2e85911daa391405b8d9f031f15ac9f7828d1ccd02de01f838f03de02dc0c74d7b81da2fba6b8c2a51ccd35b676a85278d86149a6a4c9231a7134c60a58e969a5b3bfc75881bf1b61349e024950a99c31d6c8aa4c5f8f7a5bd43af8f008a4f031c3de87bb2a76149a4f8cead22aa140c6a448559d623b649fd8efe8edf0c845ef45d388220ffcafb4527a5ca1e520a8c4a702a2174c42a932f0a4e1dbc9f685d290ab174c4f8951310a927c62e9876f27da05442e985278ebe149a42ac0c70c66188442a8d8b0eb6148a42ac41107fe27c22e9cdfd0ede05446fa84b319c105463b784a7018e10441ff803f02a2174cb1982552186096c35f88551d7236f462f95f7017d317e03580691b8e39040fa83a71d05215606385d3218600fcb19815100d201ac2538ec3029a02fc6f884ab09523b340fa8c608ba71dbc25380c708220ffc42a80bf029a37d42e984ab1be2362c4908312892b031c24a8d8a8ba71dbc0a8806700d601a442a80c7094e02fc0a6841100360ffc2e98dcf1afe1d6c18945d39bca1efc3de82310ba635c435c869d0db235ea2e9cdf5080e104419c84070c52089c3df87bd0c5e08c46fe86b90d3a1b6436b85d318be381242ac15100361dbc3df87bd046221546938eb90d721a7436c8ec69a4f0544034876f1b8e01ac72083a71d0607d4693485582a201a40358855095e12ac69883b11ada0e9c1ff840d1b9634b46e14d6d87fe10347228e3d1a5b07c46964d3187fe103469381f503e239fc696d3670735349e3b784a70c4218bc6de8feb2a42115cb5d485582a2101c033862900d201ac3b784110c5e0ce442a8dfd0db21b5c2e984070c52089c6f28d571c0a317c6da4c619b9e39241d38e8890ab101c208815100ce01ac19c80990036031c3df87bd04621a7435c82531cd64b1455a4151807e1dbc25380c708220ffc0a884650d12096412d96c3062621546de875b1d9a3ae42548ea090ab129c05e869107fe103480b875d27aa3bac7d884651be1054625380c7007e02ec208863302a25b0c9ef4151818e00fc25380bd039202ec3b787bf082218cc3de83ff0c52101c310840d0c5e08c4011815110aa5b0c0a58ec306e25e640b281e92902)))) (q (q (ReplayFast.packedGroup 6 0x28ba45cc5ff0bf2268ca1f8a3290ab19cc70788b88c47188c42a89bf040222e441948558cb228ba419ca390cc7192c51746239066188c45c8a390cca198c42a89030c7e20dc519856b1a9d22e6339866b0cde384495546238c46215451c86731c1d2156232846b0cca198c4818777106e353c0b3856b0b3228ca419c8331472213e339880e90671194334866312061ddc41b894d1a9e3734ae9816701aa1c3c39487811465203e23291328f7f253441b846528e6353c3bb81670ad2165c519447989721a9423c47898d56213a3bac75b0621174e0359420811b04d404645b9a6c652122b2c6ab124a4cb438c823f0f820dc43cb44fd8aa64bf4af044ef8cbe19d205bc6a9016d129689b82992205128e89e859f219d127e24a90930aca427224ac5690ace44ba23bc5932c0216521a1c7ad2275063e01c847a82a318f446940c785f20a549b04001818e00043628d8b08220ffc23b80010686063c06390c3072254ec55d815109b2135c260849f0002135c26c818f018e430c1a183911576054424a87b10eae3ba467f905f0dce1dd224fcd931d1233bc7418d4d0dce38e46ee8de2892b1ec4775418f818e00046c58495018e0d0ca9d818f1b3e000486183911d0a2aec3648151265e136426b84c119f63b3475a901f00520a9c02c8093101a247c37a86a11d9e1d7476c449588220ffc28e851b06250d0e0c780c700021b14310862f0686349c2ca95210a6e54ca1a1c18f0002125426b8343101e3a221a1c001092a135c0c7849f031e0d0a24fc7ad11da3b521a1c3431dc91256063800107fe1b146c5841108ef19fc6a543438f5e3b320c7c4950001028e2ce813320b101e676787b11d15018e0318e370522396a031c28d054638e2012c1f5017900060318151018e00943878001014601e475c8ea119fe1aa46f4885d1a92063a03ccd6119ee13946bf87550ba601e476040a38002018c0518eb900c64fb2051cd610002028c750802d02a2031c1a192ed1d1239ac7708e490da60c846308939093e076c766434380020d0c6b08e6b01463b847508151018e1044203933d1a6e3b94724833b00ae0c849f48bdf10b213247f843439ac239ac1458d371c91028e0008d611181000600093af0002028c4a4818f1a0e1d5c686418f899a518c70240a38002028c03184a51d81028e00080250d4205440638343267a028c77b87bb25da39441498e2f0f56246c76992ef0992063ca4540a38f7e1b843a583191a6e028c152906681470544419805701450d0e00083430992182437680c71d1e0a9c23b932525da16e472844778dca3be21a1c46700021efc3de823106861b2434e86c311da3a143d68d6c86871bb403d905f004a1a840a894ed0dda01ec82f8467004a1a840a887bf0f7a08c437a891f101a0d0c76986e10d3a1b0c3ab8854868705440168dbb115a0d0c45c84771c1100060008de888ef031c11886c32a762ff21a1c0c71cfe3a1474888ad2a76364a03cc03f0e72054406384110c52101c6959555017639046b4834300d20ca462b8acb044e04245cb4001804a1c3c0638949000200fc03684cd16ea052c2e98f1b09460962000c9490d96009435081510462000467982a50dea246494a84771c7a1ba403c84ef26361b0c2648dd488ef0c8443a4001929200943508151018e248c23b84fd19a60e24684800125de246ca1b85271a5a342a000c151018e36e466d8d270f124d94000893725da33a23c4ccfb09923ee227ec1510d42248c38780c7054a50dc48d92ef2916157c27e83891c1205443d58db91b0a054406387bb071e1e242648df889fb0544063841107fe0c4c6e08d451b72344c1c7956488ef00940a886a11246252437680c720be50dc48d8919123e4bbc94a880d08ee13f46698d29005a360440e8d17120e0c6419094f51a45241e012870f018e21d4691947113e111de0a886ed20be50dc48e8879123224b448d92ef12921b2c01287010e721a840638411080e18843dd862f08ee522c9f7890719b61d14a9d897913b213242c849798e1e30345ff87150ec215041ac84410fd513f60a886ed20be50dc48c892d12364bbc4a486cb004a1c040638411080e13f4483874513b2132467d88ad0aca336ca9d8d08920f0c6419094f519d113f63dd80c702a20094a1b891d10f2246c977802d103a1ce44a4891f101a25e4553813909fa246422e86cb0e021a84031890715552ff62778d8c955710442038bfd13b31ce43a1930b06762f7a483c7bb0a82276432b853115561ffc60889070ccd27664ec8c090fde1934333854d29352aae32b853111ae1ffc4a689072572199c6bd4aa795661c54555874306b525e6208840702660524be78091067e014ca7a8d5c9293018c6fa402580c6009475e875d1d9100960a880c70f7e1ef411884671ac200947508edd0d661afc69c84ef0d3a39ac0198e490d921b84770832111fe33fc01f806d099a2dd46d7825a91ff0a2c09d805729fa5f3a012c4670f7e1ef411880250dc21a7435f87571de9182698594ca804b08c401288ff09de1afc98584cd0c1123fe6f48527851a3792012cd3b12f2149c7378d7125ba0092293c151018e23fc77786b31292149c6a08d070a6e14fc09d8aa691ff054406394371236247c977880d004a23fc01680331a06217469e48ff804a1a940a880c708f623fc12c82550d06) (q (ReplayFast.packedGroup 6 0xd0c2a7814b220240dc02f80c30a6602f44d88581033e424c017868a833f004c00d8009094e11940198467224a148c89484b31e8212bc89383430a9e440429980bd142a036406a94e70b12067a2c0c85f10a636646098551a1e60acc870453388ca07d40579113054627721a1c03308ca119c89280090a4644a4257912709663d043e083710a66424c0b78343136207d488945338042004c0f8818886870dc4344869908ca0dec3cb912e81b300cc2328467224a00242919129095e449c2598f41094e006c0098dcd1f9e20dc41f814d1206255ca0a80b90cd251cc84981f50a9e0dec88940338012148c253801b068612b425484ab22823d1c2999119006603540a68dcd282a20dc41f90991206255c334947306f6153a019c009068612ac29184a7095245042568f470a6644648a980210036004c00f8fd50066160c2c0941526be02e484c90cb0392054c2a889030cd2153c52583712e1e036452f45518aa252f445a85b48b030024291834309563f548a991070be60bec2c045f380120d0c2558523095a3d1c0a5903d220e454c7ea8583006612a4010801b0026007c48a8819116616d448186690a7e292a2dac94d0aa251cc356847c8b07140c2c0c75d229514ce00d801303ea02e405e814d02960af415b91071faa40f487290f705ee25ba1a1c0090a46129c233801b002644dc25c86a5096a3d0c89a8343222a07d405c80bd029a052c13f82bd056e440c7e8903921c643d46cc929729d10d0e00484670a4644dc25a91351bea11943b187c10d1211a434c83430f2a566489e85b50e210d0e00484670a460d0c89b452388ce148c3af913e8a47148c25384ad0ebe3d44344869122221bfc3ad827f05860b0415d875522ae448c87690fd22b61aa401c80651d1a031a291c4650ebe44ca24ac065064224d49f44265a546502206cc7c10d121a643cb80d8833f1a5c34886890042006c0098699003e0364525819f12aa499c6a78dd302ce27e421982450e3e4ac20cfc6970d221a2434c95d3269a1c3cb6789f881b311a4232846b0c7e166429181670e1e188c6a740c5af76374a042c71314d101fe93e955080130314042807f14be5c3c2a78543001102162a0800880ff0024042860300fd035e21e8222810b031406b80210036004c00f819f0c7e292c04280d92bc90786aa88a58833f035c13295e481af035c06280090bf6180c0cf40d7818a01fc06b819f8cca298a06bc64708ce5e8a062c0d7018a14dc00440d7810a035c48180d9906e25346e685032ba5035e00486690cce191c32786490c96119c23589c514aa17cc2c140c5801216044b480850012116c23289011206241446a88e9106e25342a888311a9e3734a3995d3148a00dc05b87770d5a1c3c24a88af1166175430385fb124e206495c89a7149228440b4864901ae290406c80e701860314a04853281af353c0b48dcd01aa059c4b4845b2ce6035c4f687ed062a4cec0cf81e113ad1c4e06f9574827b18fc09e408580121c4c2a180848e271d94389800908ce11ac6e688371206199c323864f0c92192c4e28a552f8a160ebbd89a88b03199c32387be810b1d9438980090856119404289870c96199c480890324fa20dc4a68d4f28e656bc0b387771316165c2fd962f131d021606a880f0eba037c06e80090a6e1d94389879f0c3600243e084650c8a27b43df8903092a138c30385fb0b06269c5248649010a16046af89d7062a2842042c0851e811efe233846b0cd2199cae285f30c9e29244d3977b13851e7e23484650a461e7c0b3962b1a9e291441b883f1206255c33494730baa1ddc09e479f88ca11ac3cf895511a219a42ea85e90b2629123cfc42b08ca11aca3995af0eee16645224765901e119433686711be237bc95547138e2600242a187c10d121a6423289950a9e03b4b8792b90f2e297c4aa859724ce059c6a7471380121f043448699109e150c4ca854f01da1e0c3cb87132e1e181c52f47138042004c23289b102de062485d47118d221a643cf46658ca22962331c83911c615ba249c42d08a9036606c87ed033e124c2d4456387aa277a2a7c99501da285224ac837129a39f46a74009892a28e4004854f1466158c3df89030cc6199a311d2d52ba5158e0048465224e158c4818837129a09946e695d30c7e5eba2b1c4950cd228e22a7c49514720024232854f224e154448186688aa320dc4a68d4f0ad651ca2a7c4950bd228e224ac00900fe28cc3c0800900fe28cc3e086890d321194a39895524ce353c3ca8495228901fe232846b0c7201fc2c981258eee059c092407f88ca11acbe64009801201fc519859d0f821a4434486990f2a1e7c3c0915c80ff01fc004863904ca14064ae962e84cb11942358837129a353ca3981670eee166203fc0090b3a17543118a2b1066259c233845b0042006c009801f147219944818837129a353c6e68dd328e6574c0b3802f01aa140406d89e70eee1c3c44b854b0a9e183c0e48783141e05e418a8d5929b6209ca3681f503da3cd43f640098baa188c515883312ce116c010801b0026119400f8a37117228e43328903106e25346a78dcd1ba651ccae98167005e035428080db13ce1ddc38785030e261c4444b85630eca05542a88a3311ea00242fe89a31bee283c18a94db13aa51b405e807f04ca3d72419c8c1146e22e441948c18ca2) (ReplayFast.packedGroup 6 0x36c13090a289cf1a2434c87970f361386320846b8fca1cbcb2f427983c20ec40048a150846023c13c80db070509e64439267136200246fb8a1484bb07841d8816d1416002450a8423011e008400989fd05a209741f0818906ca551c06dc46508d61ddc3c1878714d6036c52f425d8d12004c12e89fd14162854348801b13ba09e411d834504c2458a0f0c1e12c6e29aa0f0c009142a05b450592b9129649f40f0416d82da002450a808f0d120084009869909c229ac3cb8783257242fc4a881891106578c4fe96552b062772270c16d2b8d11a63978e3e82db1a24009800902da096c4ee8a150846023c3f28a6b0f064ae44a889551106499cb2a820f13fa03549b5416d801210e404786910042004c34c87a102da4e4484f416d889e10c42fd40098012277423483db2c6d0026004827f0042004c0b684e10316139c50582610d22006c13d808f2119139e010801b0872139c090821f092a070a273c69104fe006c13d8a5f136217c40478021139a06f40cc9083210a421c146828b0c2242242738f2c89c309fc00d86912ca209e450583dd0d3209843d083c3235100260048a6b08b71f9447d416d81da2652047c08f136205b40b78a1482db023c0b3858102da11a2114cf75096612e48f8416d88ca11ac3c980db8c821662047c623144e0efc2da8623144e08a42a7866d0cd228e43008a630c0e297c2a58133039225ac233845b08ca444c88a8f3f006e01640478809100e4bbc9b1841d02da1fc4270911927c620743288d0501b65272270c4e1147119a6336846708ca0efc334466d8d221a2405880af1472277437f86f307aa44622a7c5b503ea1a44344846708ca153c50a83df13ba1a2c3368a388d171a442a78a1507be006c13d89dd0b6a07d434c86010f4a43ec7a7828b221d153e2da868b03ea28e42a785fd0d2d19b637f86f3225244dc2568f468a9f0dc434486990cd908a62da86890d3208a40fa854f06e21a2c51c86970bfa19b652f879b0f0e19b234bc69108ce1a6423287a51e9e44c4256913c8cdb119c2328f4d0cda44ea345c3710d221a2434c86010c0e1e9452f879b0f0e45722f9c7810be508a62a78623144e16d423383cb222a05dc52f86070bfa28e41148a628cdb12b489746699e7e444c25691148ccb1064b7c96a08c970d941dc97628c47188c234464984c246a2311c5b50d221a2400d80130d321f9493b8a0b260e560cb1a80c113ba096c3d081f504c2468c8b682971ec917ee53586890d3228543cb8783077248222f9c41f104916d60638a390a8626540b386890d3211942a780ed02ee297c2cb879708ca11ac2c4c6410b250fe61fc8de68b0710dc39787d08b03297c0b889b0834f4b6c0d38cde803f007c3f18541018e160200fc0c70a8a14ec2a08a2b12fa007c06f8fde803f14ec2a2801e8b03002451e455186ca5d8a299c299050246c2291c65d0b95125621d9540892347548b982fd1ffd11c621c936e803f004c00f80f8818f031c24a84af092211c4232875f22511256232849108ce4492248c0c7095212d42338523226d11c60638467227e1194254913288d3002453540ff8d5630c2063c4690a6603fc06382c123221544248806508e211a429980c70b1209fc232921f249e05a4426929527d21d54929449188d203fc29980c7057646e2238d1e308d31d7c063416985f20c92063c5890aa214cc13f80ff08ca05a42da921720ea490c35485830eae49148ec86d10e0214b4191893b092a160449791b108e24cb415b82b32402031c8c54265887a59e20b4c013094e006c07f814b017216242a8853304fe119400f816909f614ec094812b0632099425591cd24321a8423487612436124415b82b323e6461417c940912561fec43e823f07960d62248d21b0e021a843668319087a09fc8d6833b00ca09ac1fd8859258e249438b87c10fd511a63ab921e84cb007c00d80ff029604ac2a882650da21b549228337236109962c4801f003603fc0a58169025604a4132875724950996232921724861aa48ec8319087a13ec00984a701fe1544299827f248a160424882651a5646c496c826b10b224949dd94272041099692186a9231611a413283248b03490c380827f092a1d148d8892f05662494234940882d3129c07f814b0b021194233951f0b0605a42a344958da212522dac5510956119489345898eb61d742c1d24b0aa212ac232921e8b03119c2328dbd1d99154623391348a67119c89a84a70d221a2437f8465228212ac8934469a3160be4921431585ee408a07fc46508ce03fc0cf875f2fa5067e5bd84b1097612dc90740ff81fe1d7c18a846708ca067c1a1c4a9095e3e0218ac46708ca2e2a114c48f14b1067e7be816b896a3e2207fc46708ca5f4a06cd127226a12b47a24033887a4a22004c46708ca0024019876502d6036442a80fe82d7119c6fa84ab0a4637f206cc0d902d311a4235866d0ce218da06cc76508ce44fc2548855229100ce00484a708ce11942918033224a44a425984af1e82449c06c819f0cd2240c41b894d1a9e51ccae9877702d207d43d6911282d31c3c017816701aa1194233912508b6006c00980b9017a052c880903705f6017c061858104521fdc0b5816913360c544cc4229845608a42a8419f81b200cc2328467224a00242919129095e449c2598f41094e116c00d801312d6))) (q (ReplayFast.packedGroup 6 0x3f2a507d2850895282e50290e705ee4422502c2fd05f64372501c3652e6127f63c994d893f3004438796b4920f0cfc483833893e303b457d49ed81da2ac24f3c3431ef908d619f8235024503e600a800b01f127765278d4e93b310ecb2e49d783560ee494e49d5ad5e08524e6c2b32dcd271606f89de9387123c91949bf868e5dda4d8c43d22d126a620e895d12c6259441b884911560834b5b81370891269e21e8121043d268e38a898a93370d1c22246b58d6a4bd24ccc3d72c5e265693797a8931f4cc4007935e9317107cb0584488d7f0b6c19c92c10d7e0c324c3c59517aa16424c1c4192e1925f639c93a892f345dc10a496b886a1f4a4b4c41d07ae243e99c890e860f0c1c184841492cf02b4050802292b70a2c9f440e785f6039a4a4c0c900860022482c2a7096e546a39bc2db1a324b622d0c9050e0a1e2c39b418f806a4bbc99685a1031d0dde0298376928701cc98e44f19b324e14278408d80a6009c04649399a9e256c6e649358cba51aa499c149276124be38380cb09f10026004928a92570024a3f492380125a0211bc009046d24760049404862f002418b41238012048a48ac009283d242e0048d42920f002450249058012242a481c0092c6123d60048e3a91db002472c48db80125a1a469c00926051c86004872091a30024b0f48cd80124e4a461c009269d1a76004869c8047002401148b5857e2f4a410c057053600ac41083c50125208635394ad101104f6216813c8f7b4c6c34684f88f2f052caaa452780da51a21bdc37b1e8612a47a0437b896e12c489240639c22149c4618062837f0104242409b80fe252a031c063037e149c3de89431f8101e60ac81e5007a2082031c1bf0a4e018c03c837b01363a1425d8cee86f733a425d8e448137026c67d84af1a1633dca1683a719b9026e25d84b31d6a3b5ca1683a71b9501e60df85270002018c3dd8e1107fe10347e0893300f251141cb93b680f3000404d87b11cce389c7228e9d0d9e1aa43ae8078813700047428e1b1cb633bc71c8e7f0d9e015c04d86a91d1e1d3c03c4063837e149c03187971aa650b470640638a4e00040df86ed058e018c1bd933f0f2f36d46f283a71bd90dee293800107fe10341cb8beb0f2e0dea43ed56f0b95215e314862f03be3fba3cbc7bd0c421eec31787970f321b042c9476f8c0a2c4a162c009058a5bf21bec3bd25050dee000837d1c3638c41bd8d8886fb4db41bc837d1b25182636e82bb2dcd149e0df8c5f1c2200046f488cd0c1201ec16488570eae149c208840706761dba42bc4b310ae1d5c3ae8df50822101c19d85271406395443e83211c0921f6000841107fe0c3c5e78de105f2380242bc4bb1bf1215602b96bc8c1321547088c5f1bd2233430488570822101c19d852700020ffc67482c91a0e0c843ae830f10fa2f3a42bc8cd1bd218a4317956f10ae07a40fa8fbc90af104420386090676215c036884f0002379468d8de11aae22d43fd485780da53ba42ace0d1c2223446f488cd0a4e37d425787570956317c3de87a10f461a0c42a85bd185e36f4469932300d207a402080b890ab1044203833b0c5218bc11185cb0ce61d749d6844111b607d47028de500ca215c9f4885510b6053448889312d463a9449d8d6491b733a4683887d10ad234e0008e2705f22bcc6de48d19bd2233400088d119d233946858cf70d4e4f64671901491a300047068de511a21a9c35286a11c3e248471648d19bea4f6467186df1c0923366968e0c91831d5c19f48b98002385a3b7cde50ede381245ac6330c521884317831f130522ce366954e90fb000467282f91a052156000887d10aa38b243ec2f905ee34f2354c6a900720be4b55485585f6347a427c14d10591fee09b87fa906700f403481e50171209eb3395cf18f520962a985f90b2120660048313061e032498a456585f21592407c40907f60e5a3fdc29905ee5a62078c00901d603c23f6d0c51e7e072c84845dd8bba2cac1e58b288bbb0f441eb8be88baf175c2ee46bf80121afc50240978012025c002400399a2000c9b947d5801e4f423e8ccb70bb632ca2eecc9f194617745ae47bfa1de1efc7a3828b21ed1efe152828d1e751e961f784468f3f1074734476591c623323b1c75d22c11d1620c83c9088d1c7e21e957c8e2f1984019469982061a62388d0612ea647aa356c43925b117a62f4967e8d332f74b8346678c9a199a34bc427121d19a68a78669052a0a6414091a68cd319a4141919e803f03747ef4009803e00243268667120249f400f962100111a463a1810b11b11a2e967934c8d130a5c14082991ec519b68b2917105163d52334d19b050e470a311c3d713bd007e42a801e8bf710b4a4b45b586a608ec7f1454f9f0a153c7c54581885e4b1a019c1210065153e2558f96834b069446d954489cf109c17d820c88cf000420883ff061d119620e97d884f310743ea425d921e05c4931422986a249ca0f0c63f0b3105b61b29728827b56ec228408f8f0e4a9a004c08f00120efc51340db886e572a047c08f0012289c063c41d2672082a010c22923ea3de200dce872971004e24f90968013097421781e100121a2423380210026119400d8191031207bc0f983e1018e139c12d8a39027a150c274875b2739006e12e81e102da282c0048a15011e1a4400d930706ca09e41f084e713ba) (q (ReplayFast.packedGroup 6 0x1594037806700e601c48678f4f227a43ec26990eb221e00a40a981cb00a2002c1459535228e136ca90855f0a3e448415f95032c661b5c1b8915902f220ac9f44565a13e1594875859b21f6443c2e882c1057e3d3c890851f8052147ca898fdd027617142dc45d18aca43ac02685d1228e136c887859b21f64cdc89e8065299e0b9c38091590cfa544c3cb8fdd1ff63d3a33ec289051619f2380c6d72a0519f67a78025804a44822e8d337227a443c2b290eb0ba23d3c2cd90fb0516427c0eb802900ae12c40498807252a256c2dc45d1809a0b0426f87968acb427c26990fb221e544c26584d71fba44f411e9147099e3d3c15d80410f2d133e14b81d7096202cc670423d85ee00d49ff8f4f052e04ec02c84cf0572448411e851f83b607548a393f9213d134e018910e86b309ac8904325a28e4d9c135c7ad22b903ee0f2909e806309ac7a78031227a03ec898863522a21a9c1408cd1124245648aa832105f21c0419290451b32216442d8925265a21e438c823f2d5a0d62192c26b1e9e00c489e8cd122b203ec898892122aa1c0431a8041098e01b4140823904be1e5c0a583a1058e19f405c94390d1e1a0c0f781e90ba2121c8678553179e50ac2b2885881f709ac7a78325208a052c1929045007209ac7a78031227a0a042658cd122a2456407d88fd109a4cb494a891b179e50dc86784b509a2451a07dc2e705f20bdc8aa8fdd0a3e03ea192c03904d63d3c2698fdd00ba00c489e828119a205348ac93e910b24cb407f832522aa0b9c28f80fc89a701741358f4f006244f41409561109a4a549f482f599a24562135c87522a209ac898802b006244f417a84d290eb09ac89886b100ae1b3c25c86a9126e21568aa86d58ea24562135c057006244f4140826b22a21b3c36a93e91b32456482284c12a991b560158859252a4cb469b8c1301fe129c355cfdd0b7e4552269c4cb20890bd618f828105ea03fc8aa84d30eb64542269c2810d9e12e443a92951a6d0bd602b884d252a4fa46cc91590eaa4542135c031227a132c82282810c6a544cbb88fdd05ee40942dc40318502019417a84d300623d3c25691312a263f7417b813b0eaa50948ac403189a6129c17a86d500ca0a043559131007212a48a38031279a44841358859265a03fc670426b84d6375c1d38319208a433c033944f26bd1aae17a806505022152269c2f500ca0a043558f4f09a644c442ac9212a2645547ee824119e62132269c2f50d563d3c2728031091a0a0469684d322420b0c0f480be8d570bd403288af1fba245409d86ab10aa45543a69158915f00ac17a82812a2644c43588d39100e2134457837726c2372482282e709f6348a69cc06519e74a549f485b98eaa456217ad1510b721b5467982f48b73454436a82810472097c25384b3095612bc7a79131228e00c417a80410cfa304c033884d208a4a546eb42f5a2a208e412f8fdd05ea129c25984ab095e3d3c8989147006200ec28e80f90cf90bd67ee86a70daa01941408d391e9e00ac69b92950cee21d4822831902920324095806f219e16e417a80929a6f1a9c69b4d398d4e1b54140896f1a6f246437a496fa52a53ac6cc90448c5703fc3a6915480631b54140814d02963f7482282f70062375cbeb896f10b213ec898932d1afa23f48a844d389a6427c07194c7109a214c8a39363116e4e2c315859d0abe07ac30644d380f222f4269938a9a5b0a0469682c3279a451c600c5cf09463002696d0cf1a530e9c890485590aa4e144ad4d23829203f268fc7ad2241346e3d891469a331ec48904d1783ae074c84f8949219d344e005931c8a1b1c542864d0d819614449a44d0b890e1224684c5190a1e15d431b4d078722538267dc00f0016070a67bc03f29e133ce14c94f899df194c2d44c5f8832317a183c001060d27f62fe89fc811f05dc0474ce984025a521a1c4b1068533961538d8099bb015ca1a4941876e25024adc05712b527e606a89f8926b17e449a4cdb885e523a412c6391049174e15b85d2925f079c725441188061042393c0731c55145e28b892e89e71c9c2794cd1899a518a17ac28105e90c06210830098c30ee49bd490b9dda4aba454ce43121521c6454887098bf0eccb464c57869652ea618c181241930bebce978897fb0f14aca4bdf878a5132097c3bf025d24560188e34871b00041c6427187be09c2208c41112292f763f4970081e703ccb664a39947241f418f91be97ab1eecb9f41dd81be07725e9c4191497292c2234b2b80623a8c9b046998d322caa5e7c06127d245625c5c3b306ca5d425bdd62524c911a621b8468965740c4820832120652ca621189d295e70e4c1f34abb8aea4e0a555c5ff2da12a9e3a8833c94d70eec2234a498eee2922531c41d14b1292e450884124fa292a508c281053246ea38ec7810bb61c72505d617159928165058fd7140a28447e34a5f85ee388252cd29f088d29562f387b4921f10744874a4bad6e59dc9464a4982ce4a1a522c5f12fb10fd693383f4948316f4307431da4fa224c18e87de947b1d0c089964494731ce438883230642414251bd2b92c46252a142cff31e1a0a147f146898d1237aa519d167051a462a517d193051a45aa486d181238a0bdc804466d8cda3da4142919a86f72434aa840d986f60362515c1950ff1289e3bb8382942b2044b524a1185f2) (ReplayFast.packedGroup 6 0xc026915127f200ac875950d228e448426294450f5e4572015c04d22a200ac89e9509006900ae02f8003009a45449fc9147096201640158055219e074c0498809100e4cb49b1943b0da24564315910e80ab134c87d8003009a45449fc91472686448402a915d09ae511202fc297221d0156357802b10f60de414d9542809b000c014804d0b1e457426a8050809b00a4253800309aa147428d91471fba455402690eb053e02cc0e481d301fe433a026c04d00be43ea026c029094e000c367829300aa01344048807265a4d8c0bc847f09aa130428e851b228e44f47ee915528760904867892f21d505e6001858f22ba1eac8a385872a66045a026c04d022f134c87540ff809611fc9aa404d8052129c8878cdd1fba1474001858f2a6601348ae4055a21e00a425391210dda01ec00180ff1fba045c01484a700aa44f402c8e2300be43aa08bd0fb05962084875953b04d503fe07f912080bf000c36280e700be448207fc0030a3a163c135405f80be346a073c2b11a4d017e26a802880ab1304014c003288a45743d68003288a457401490eb2a4201362c38050805344840148003288a4574351804b009a017c26990fb056e443c7a7802b00aa161c9a5961b09f6455407f82f910a24cb4493891b0e3619ec37a4055809a0adc7a7802b221e017c001914701ce433c02a81d31c461e2435540e782b236dc0f3807503861984a18857d2616172202fc04d006a0adc02f8f4e809b01347a784d321f6039c02fc4b300bd039e26990fb046600a4001944522ba012c07381170b0e4d2c244961b17fe1a0c34286110c761e043c38c0512462faa08bc003288a01448ae40e783e601463d59146809b000c2e9803589a643ea014c00304fe00a4890803521d60a7c1438f4f0ba643ea01ac6c51a4d00a613f800300960a9c14e82911e9e43ac87d8cf70d8a54840c2825a8007000c8874007a61643ea001c029000e43ac0268003208a01448a8803509ba4d9c8ae80e70f2d009613f82a30049039e15e8d1e805f451c0178d18806b01448a88029228e001c8758035005f115c0174035899e4542017c7ab22b900a600390eb000641140289151213e382c7068f4f005200bc08b913d006a129c25d9521265e451c2bf850f2a3a250a01ad0fb1e9e454401a80e70dc2456208bcf4f00a24544259802f21f6015c152909f0052001c8758003208a039c8ac875122aa38bc0bc856081cf1b3c02b804d064224dc47f86a11fba4554290830b126500be0289151054a427c014800721d600bc8aa86a101ce45643658117227a12cc2b080590dea05e609d891f1fba2034aa4943d228d045e00190450dd200d2073c02f22aa01448a8800721d6000c822909f29420ac489080e7227a55342618d1a81cf0a9425986cd285e364201ac4c1074100be0289151000e43ac0268929228e1eac3d8915d22420ac46834007800641140289151213e00d414c800702f24554017891b265a304c47e8fdd05ce011c2908932805f3d3c8a8829901ce00bc89e40e7806243ec8a882990dd2045c07386e9066e1c143a541799e9e00c487d9151053200d407f932d123600bc89e86e9022e553c36594a522b1045e25383a0805f12cc4594007806243ec8a882990082001c996891b005e44f436681792a9e448425382b70f2d00be03894c8800f0a6460988fd01fe3f7417391550a424f5a001c02f000613647a74003805e129c00190eb006243ec02891510532427c01a805302720ddc7118007101220347ee9155265a247c35e8521091623f408b82e722ba1684073d1590d96553a017c00321d600c487d805122a20a6484f8035005e0c64191915901ce455407f932d123608f47a78139000d08f6028915126fe448402f81798d9a553c2578324800f01448a8800321d60a6484f803501fe214c406803121f60ddc0038d010976433c89e8da1228d039e00190eb006243ec0289151213e00d4017832322b21b8c18c82990d4e1af42df8fdd026e030c17b8b2b09f6121c0059306805f00bc7a7813901ce45542df87fb1fb9039e14c80ff05f2278a017c7fb005e3f7202fd30b227900be020803121f60a642df915501fe0be4428887906b604cc488876b0d820d62001d09f0d8a000c01780291fba3d3c26c8910800701448a880031e9e039c159806b25da09ec89e86e300be45642968179094e4f8c66c88bf1fba24c4359893b22a905e6997853f1a55039e0018f4f0d8a01448a890fb1b32216440b84d912424cbc488915509f63f7409b80c301cd000e362804d00a2454484f8e0b1c1a04e4152817903aa072c0eb9121219e451c00190fb1b32217c40697cf094e12cc685913d0b663d7a001c2b12a4a01d413a827b227a0c6436486e30966000c296915882f30a9427890fb02f208f489e92ed09860ac4267cd19228d08f60bc84a702721584a79885482f30a9427890fb02724cbc985913d0ac2146c8aa4051a13e0144822910f02f244f426286351e9e00a409c950921f600c414590eb009a4cdca9080770abe433c0e58153074e001c8908809057e20a4a24963282f3443c0289045213e544c26b8fdd005e136c87d81791afa4cbc7a790eb047a133c8a34179aa263f74061813709f6146c0bc915489b7544c7ee80c3026e135c01890eb0cfe4cbc8aa84fb02f3039c40a892d0eaa24ec8ac4051a13e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9c867402b801245440019131004a12e47a784ab227a001c875910f19a212d48a3802b0b76433c5e790fb0dd22732015c00922a2000c898802509723d3c255913d094e50e2003c02d224200942538003226200248a884ab227a12d48a384b91e9e00ac0f590cf074e001a015c025094e000c898800922a212ac89e84b91e9e01b44278fdd221e00248a880032262009425c8f4f095644f46689159094e1a94015402d801245440019131004a12e47a784ab227a33448ac806d096a451c25386a503ea213c8878fdd2ae643ac015d4e900620bdc42890fb10f21ba44f583a120890096887803500563d3c0019131005a00dc48f880d06ee4114004915112364bbc40e84fb265a009405b81691fba43ac0a480452735009601790fb006a00ac7a78003226200b401b891f101a0ddc82280710012454448d92ef103a35dc48c93630466009435291550a861d448ac86cb009a44f426491471b76376c8ae909f0d76014409d8fdd272a252413e4051806e246c9778003226200248a886a51bb6427c01a802b1e9e00b448f880d06ee4114996802f21f608cc04a89051a2e44847ee80e71cda43aa026c02d00b2386450680910a5214942a5813b2a1d00de01b9147006a00248a880032262009435286f50d9a132489e4037806a00248a88003226250dc8ac802f21f600ac7a7875122aa00dc02994a5208900de00491510f5645743d89121005e43ec0158f4f006a000c89888b1213e00dc87586c301cd00de01682f90f1217c4710402f800644c401a800922a21b3c9bb802b1e9e000c898800922a20094017913d0992451c01890eb0462015c01a8919123e4a544068d990f5233748228d171fb900be0158f4f00ae00248a886cf000644c40168035004a123448484e9005e246448f8ff908f24a549b1880d219e44846cc8a0d012207b40519044805f00248a8802b1e9e38bc02f402b804a00248a8910f005643ec01890eb09c600ba015c0250012454401586cd099a44f2015c02b006a000c898800922a21a9437a8003226200248a886a512364bbc23d855f12324d8c01a802509c613348a3913d0f56376ca1d915d213e433c0f2807902b24c84875402b801245440019131006e00e484f90eb056654ec8ae802b1a3d00d60049151221e0a9414c82a31e9e43ac890802b88ae45740049151004a138c0284025804a3d3c001913100124544352802b25de35dc2af8035227a0134059915d0ec6455405b8fdd01f61bd448f880d012644843d88ce5228e458486786731829024e01a913d009a000c898800922a21d8c8aa809321d61aa48874093806a44f40268003226200248a886a5004a3d3c059915d00564bbc3b19155016e3f7407d86f5123e20346bb855f005a0e44b3e809281f700248a8827f054e0a7c890838921d502ce0049151004a3d3c001913100564bbc6bb855f1b761eb46dc91472242458484f867303e61842049c3a1221e0ddc822404d801245443678006806b443c00491510d9a000c89880251e9e00ac9778d770abe0a94484914726ee1b3402c8919123e4d8c4068a0d0f5216740e4860c8057443c48d88bd1012000c89880251e9e00b40049151054a50dc1bb9159208a553489e890900b21b348a384970f5216740e4860f0ce64582012c003226200248a8802b21f601ac0128035009a246ca1b881322b101360019131009a00ac87d806b006a508c84f8037004a00248a886a5124a4bbc996847b1b72157c8ae8093224207d422b8b2d031e43aa049c06b000644c400491510d4a4d6c8759161007e1b0c12c827b05ce1b8cbc291590f821f24a0c9154806b00ac87d8035227a443c00491510d9a000c89882b321d61aa402fc76322a901360049151005643ec8a3804d056e3462026d10f228e0134012800922a200d460094d31a3100960049151004a43ac14c910e804b09fc01a802b21f601ac0049151000600fc88782a3004a44848a3845729a6174c2518597093e173c65840558532009401f90ea809b00248a88003226200ec01e803f1fba427c875856714bd00d6003802b80124544015828d221d00ae001913100124544352802b22aa443c01a913d19c61b5201ad10f009a00d4822404d800644c400491510d4a017449b82f4806b01b426990eb221e00fc0049151000644c4352954d22b224dca1b80611236433c97784d1228e052c6ed80fb017100ae26990eb007e08c400491510d9e000c89886a50dea246c48c92ef252a02dc7ee802b227a217415e910f224236641d39045219e051c4a4935f213e22b48a3402b800644c400491510d9e1a9437a891b25de02dc7ee891912de443a014c1eb131d009e4468a0280131d7c8b0400380123d3c013915100064ffc87d4003a21e000c013915100123d3c26f8029267e433c01890eb2a1a34a2014c02722a200247a782c1022d009e0048f4f09b200a2004c04d22a200d48678009227a01dc99b4009800601348a8802b21d654348908e0b009600d48678e1d21f60a3c0ac93f9228e076c1188e0d00aa4114037894900123f740678027117616740e3821d0b1a135ca904055805643ac0269151000600d48678e1d21f64fe48a384b12a1a448414781db221e19dc09c955710bd00d6001804d22a24fe48a3802b21d6543489081db00f606540fe80350b9e128c1d390fb056a2cbc150910e806b) (ReplayFast.packedGroup 6 0xc96231845f0a49021618b8541010a0c94329846308c2133c44b85e312ba1012192c0852faa06541d340858616021429d8a46810b0c5c192835908ae1174185831708ae297431c865f010a1fa433a445d8616118c22f84611392196c44b8a5311ae14c4297810302261ce49d48a0688af0c5c2a0846308c2194c26783a7112e178c0ca895d2faa1016b3489bc86b30c2c2a089f50afe279218bc30b062e150450b857f143d0c96072830b08ba0c941ac865f2faa13140ca83a70a1a29921d3c46308c2194c47b837686b30394231846106b2194c1d343598616117423184611392196c46e88cf0a0d0c96185846308c2175404284cf0a662722042c5d506165f540ca8359064a26344ec808514c90d663298456864b56241858a07094e294a185c54108ba117c27885f906160c9427d83592faa10142dd85bd2e0211e44f980e5242654dc80e447989e217fc2ea845d08c6125c25181710ade237c23184611136195c2458a5a86b313c42ff85d508f20d6424b817109450d6627885ff0bf20d6223cc4f10bfe17e423c83599356271c32d819906b111e627885d508ba118c2b788df092e11e424589ce8947122c4d9449789c60c9223cc46308f10c96192830b09e217fc2fc85d508ba118c24b8981131225b40b8856f11ce20fc6a88697132e25c43f38734892f13c42ff85f90baa117423184610a7a290c4d281710ade237c2518a3e88f3118428f44058fd20c2a192c4f10bfe17e42ea853b064a11e452189a5097a2314470840488f30c9427885ff0bf2175424b89ab097a2314465845d08c211e224bc4f10baa14644728405892e101228cc45d08c2233c23c43258a7613c42ff85f90baa150451489a11462138c1928a3a89c70c2c27885d508ba118c2308d8702a21c3c3bb84e2880b0c2c27885ff0baa1174231856f0ada05c43bb815113650c2e18b8a1b062e10144dc84f10bfe267c2fc8a1d0baa195c18b845d08c6117c230851922d2040c29888d711c20c2a28cc45f08c210f44ff87432b51101618b84050ad113c628c83170b8a26e42a08a1708c2151450d897709e21a444cf826513fd171628c83170b8a14ec50c45c58a32196c23184611136232418b845d08c2141c06f85698a8a25da28cc45d0a82146427d85690fd21712042c45d08c202122e2d149226655fc9a2848522a6010425d8f508ad3197426285190a82118451d80c513ca151421787e912f656745168691140114663f4865d0a8211748a491330cea55fc28c84832696290c36090a10ad2457a278c45d08be07242fa84f089a717b424544c58c7a1f9c33a44a38cae226a22bc46308be128a18bc53b0b8a115c2a0857f148e1974269852914a20c5c52184c50b6626942be89c0862f17b418b44d38baa115c2ff85f909a517162a084570a7628a22dfc94d106e353c52494728b731f8c47d44d389a62692016c65d005916ce20f9615114239a2269c4d3148516ae03186368b4b127498e86830016121a2d0c4871049163e03b931a8aff178c267457dacf606d49f385530acb172c2b0c6e50741115e2a28457130a195cac8829112b9129e2318461094d14a631e85288abf1214241800b29b913c60438f45224e13c489a440582121012299c65b074d14a63f186748a4b0a44a9c44bd88ba117c25e45218d0a13e228fc65b1135146e32b8a528a03120cbce86c10f9d13c6020806d0171138e28287650ad9137623184610ca6132226dc00d090d135e689848489ab2284b8a44d388ba118c0b8866313b513463d18002899f118c22f962f0ca623ba266c3bf256d132644b8500898b0f5c261c41f018e292452c44a7aaa2195cad044a3852223ac2d2432588ba118c192449788ba118c3c0856c864b1e041928d508917117423195ad0f024da223dc7e92dfd11e606f850688af117423087132d25101622f84610cb24c3410b43a7a922374a1bcc3d72f510dde231845f0b550d66231846106b10d6e05881f886b3519c10a4325ab3e20e218bc45d08c61e049b48acc861705c42b742f58cc25782124c2490df60b3215ac53314650ace05b8226854f03b458c429d85a2106c50a429b85364894256923a853712e42599214852709841a6832a852311842318896851f10640b79339040d09f61df83c507722d22135c0432e36062a11ec51b2f3908ce39892e284630b441a48872843b3dcc14791a483e727c463c41ed82420cf20e3c1c702de05dc5b041c7969605c463b418f829a5dba0bcd3e910c2509a0b4c2c11a6105661598cf6806300c44a441478062259a091c031103103c601880f0822f00c449540ff806240aa07dc0311239039e0188316816f00c409140b3806222a2051c0311205025601888f4812700c447640918062236a03cc03111a5017e018872080b300c446840578062230a02ac0310d39008e018802280a745e48d0828723c9014632196fa809b0a5c7b3403785163d6201ac40505160a5c82440318d261a6c3d08002805f0f542f9402d8aa617e42e6402b887a2f52012c2491c7d00266c580490b2d001eb1785e72b49000e8878007001245440019131004a12e47a784ab227a01b425a9147094e0152003c00922a2000c898802509723d3c255913d19a24564253806d096a451c0169121000e43ac01f910f0056216449291610eba4554a138fdd2d860534159935f21f6)) (q (ReplayFast.packedGroup 6 0xafc187482f905e173a44dc8cd0619226637d805488a3119c2178ea708a121f615e93a5061921ee82d8f6f026a400a43cc3e1059521d63ab86ac90e70b6c21793a908e21d3c158830e90c3003c12386ce90bf0044a97885d8e1e5b1a42dc787179121660858b848b13154c2c44855881205944664851819e59ba427c68725ad2136a59845c9097091cb77482f8ab21e82415c553103a206405c48298dca5042410d357288a1f5a40ec041007a164a40cc06900da578240bc87d0d9920563a982ca824723340914533a086443409c8f4c856b04242994287856a45d48ce828723b1204e08388128b93591c189456baa0a17220e8c1d11e5d076616d842f2bde4b8a0e2c1c51e5e3cfc0ec8f448027004c8a2856b224d204e0848c64901b0914a0692b08ff74bec9d585ce8fef03e441647f182162f023f7c10702162c8a3d7cf15051a3c2a144c2891ecd1d963b291528f5319044fe47638f521d8c5d647a98212042c5ca468185b610cca6d830f29561d8407c86808f2f1b64a08478989061b0461740778aa6172403b93e48edb4fd441b88a32e291dae1a784488ecb12ac89f4763820e3142392c4031dcd1c8ea9083108acb06d43308565279500ae16d802a8e430ae487e471b84064f3a00cc01914fe05bc56e471387be391a384cac926a22ba2382c75f21151c061df8a768dd31c2436bc0cf09f11b561f391228da33284639878118dd1b3e1b7868f04f51b3630e94de8a9f58cc86184e8856710f4159429b8536153a365d30b2a9a4b621a0c01d0ab655a204fc3df048a027c1a041b1836e06c2364c72f25811b16036971e8d7713e434a868d0f411ace330843d2512088c0dc80b68d5f0f0caed46ab9a221cbc3f2858308060c3cac180c107221e420d8c1b100451aa628c8b728d4701cc01146a18eee114a026c04d22dd1a7632d95d884df09bc16445df8bbe20bc5bb469b8fc63f7a349c3cb288e59ca2b6c56d12311a462a4950e8d03166c19e44f3a57a11a436184370e5a4b0402282db040203d421e94e117aa34fc3b6809509e6015233fc7330e4a015233ed49f0f3d19ee1f0925e8cef10e423d46679352584a331c36507725cd2326c04103fd18d607c93948aff11bc28345698ad215fa315c83724f518669348a68827b0f6c122813c8be7195c95f45e9848a49d22e9c1650045174632b83768b7b249c2de4085810a24e22e2c0852dc105d604281748b7b0214479457f810a23e22b7c0850d0115b604287ee8ad302143fb4563810a1fc229ecc57114108d666d93a90d5a0ae49a340f5887a0804398843305b6390ca6d8f5b08ce03d404a9507046913ae27586908a6b06640b897c28a675adc79b813e8a4b19cc893451f8e724afa059c433016609143918e3e8a370d94aed4519874e5d1223fc47f0c1e5eca278c3db1369139e1de8ef089c710741be44ddacae09d403a946e89a72564b0944cf887a26c411181af016d122e44f850884f313b49a881130e864a4a0c9c1930cae2c220c9c193153209e458a84cf13b22bb431e865f0fc6134c568843d09162a04277963b28f9122e2678279162a57cc56181931532276457683d71ac6122a269c4cf04f22c54af98ac303262a644ec8aed094e2c22267cb17099e0ddc57644cf84f22c54267819317ba2a62267cb17158609e458a80c5091511860af8460897b1d0c95f44a78836128eaa8834724e1118603a81c284f32dec584419383262b443bf8b0884ab0954ab680088327064c13c4377883e1f749378e688327196c2308aed03262b7cac984d48327128c58b846115da10d41bb8ac3094e2c0c0c9872d0fc6041458a85e9161d129e072829086ef128c58b843508c22bb41bb8aaf0e5e4b0406a856289471184576841d09462b0c16d84a715be5a9c96994bd07ee5ea498788a0894f1074219837725a62abc4518a6a88c31184afc8ac30947585422fc8351296139cae9427988be2b7c32d842304f22bb424bd60f0891122e29d8b0284f309e458a84638fd2444213cc27908be2b7c51b8461a4ee2c5a13cc27915d9117e2318b1508c22b0c2458aed085a1fa422f948e8917196cb07927288c7199cb0a890088c310cc2308aed083a11244518279162a57cc9698b1688c35b8c22fc3dd2d362a021bbc2db2562035414894cd15d90a46adf96d484671b042414085810a118c230864d2d0a5e4202bc64100ae1f3a042c08506ee02141198a25077e26543ee4233810a11842318233135e0a446b9848b13950a4604284dd14c108ce119808508c6118452b86570c32212c22f8a61052257444e5445f8bce133a119c08513260214230846308be226c41a80ed2ce6284c4fd84231652083452680d514ae08cc2538a0888bf02141bb4291810a117c23084950e2e040c52b8a090cae1d0c148448b8cb62264b7841ab883a06ac32a89d488f305bc1e892a888bb1984048822688af03240fc96750076008a202c31704410e9e3ff89612aa10dde32b8a5685230a4446b853486b341e418b832581ce087a18bc11d0232008a185c261075d0216042830b0ca60d6418b85d906490c5e329829111d60c5c2a089bd2faa06541bb43598616194c14888431cc10c2e1ac83170616117c23083a70522235c52985310a5e040c39c8743140e10e4989959c874f0c2c28d4359862e021418585410fce115c51a84d314c9) (q (ReplayFast.packedGroup 6 0x196c0aa83bf0a3d24be21196da922b108cac587871a4106ceac595f5011d06be4d3843d024206bc0d9887300b255c2480c3b32e45236e04c8022918b13dc970958a908f10dc48a4803abbe200c27b409f85b6027a3f7c363273113de0bb84f68f4b05ec0c0802289ef1e1c5c5409f813e13da117c0e5185506ae1df81aa845b08b41178892884b0ee421246778fde2d040848b1a8c5713b43a195a28c330b441a392908137026c9a6457fae164d321f8c4ed0afd055e93c84030bd104f633088c48223195caa8939f010b0ee44b383652b99007e0888085003e19dc5ee813d164257cc5b786c90986584c5b58b690b7e257209ec54517ba57cc3f48157027a10ac1f88b412d7e29ca1f8c61913010a4e1f98332827b2dcc32c8a85168e4bdc0838843108e20dc43789d3165209cc1f88b5102ce0a4c09e8b3282af2c6c591851914d9007e04281110a8a03f43f481571672007c53d4157810a04443f4892e810b0444480808502ae2d543158a772be62d7c5ab93b514d118aeaf98b5f2b122c74b0992cd12ba18ac5a4415782ae57cc5b785d116cd055e2a287a511b6055c53783d51c52277cb56870f01aa536c53a48db8a8a1e940ab897a8f4b57cc0ab8a8482ab196c1df8e030fba040c4af8965067a223c455825f0f4a0eaa042c111120202145aa815516cd203e1a5880e82ab57cc5b7841f167e5ab45a6843311b50216088890102aa0212354c6f301123c52042d5f316be2cf4215899d010a2d5a261c42b2c2e56ba0aac1111202055449884c31266271453944c38d52130c28c8958898729bc1a583d526b229fc26184d093031dfc53e4931930229cc49889c493031aa4b88897b883e5ab453a82452e5a580a354d5f30d522a12407c3bb088520361d88e28824b0914958880d024a203a4b6d49f2f512406088890116aa2ce42a2928114f525263879576920325b459a8545129224024b8d76d2fa125b62a2896d02ae29c24b6c949083615144b68355150a4d344ab88ab1cd125b693988a3129a4d340978b7292931f8c497c545125d24b63c6805e91af252424e44c98a96132244bc8a111ad11c6b8988a082ab1514088cb6d125a25b4088927716f2055454180ed2e722d3a0aac4712bf22c92088cb6d168a25ec5bc89ad16e210ac042c4ed0e86195caa8895d106e253444b820b257256bc46c8155022202124b6c92d16da2cec4b88981169e03b4541927716f225dc592871712d9141e39d873f0a9a11cc283498196da26144c08b3a930b24b493b8971967624b45a28971164a10ec4c28b4f16e249e43a1865716620cb494787dc930b2cec5b6897b13032de43c18da912aa499c6e9497b92e22c94b5c892c92ef1a2cb094971968a1dfc5b8429d868e0ecc1b2829c925b2d745b6892d150603b47388b4e92df527cb8a492d925a25c44b78b7892e324b44b88b5d09ca0354b6a8837114649fcbd4492d96ba2cec20d8971063225dc73488a124fa24b24bbcb5d1676106c592927f2e4d236e3a195510cae4afc46d895c92df2d7493f896f14c61e0c5a7497196ba2d1420e8e69114249f4aa88b7092df2d7420f8e690c56228a4b6c6c916ed259e21193a292b70f9c166492f925e049a4acd71114f91f5e21b87d7020a1e42399c38b0f21009621b8733004925264a186e09277423c2b3910492735edc0cf89e6926f2d640bb8b488dc31b84985833c92672cf41ea8b2692630efc59e492f81be0394538415382a60212496c7172c5e2ddcac48b42923f247c6fb492b82de05c463e4927ac5e0684b14492591f61d74082492385c2008a48fc16f149d24761a295c092370684952491988de42da48ac30f2b4e1f5a484c3f306fd24166e98ab890e704849e489a688e3269c090843d2e0251d4238930110e601d43a4827a88bf5854450845f24e5240e20d8419183924065ab8a771d022d7a0b9c3c508420d940b996d885c71ba417184f88d7b1af436097c691ff0f6ca4748fd8e92517a47cc18d1f6d227e0728a8885c70b8c19d45dd8236047c01143ed87da448c2ee83cd27851b0ea83953d0e1e1ccc0088ebf1eb6016408f8906865b0984196447581163d4a1c4c7e50862160c39784e106260c3c1c486c3072211d444f448ba69a1c54072848a8ef3374c072877887830f0418546f5880634422b6c56d0de923de395904a91eb091ca4c48f381be38ca477c41b083e30fa410c04b104121860058860846b1d6411a428f87920a3a23cc42308f123b621996268d93167426844e5886e1b220b4c4e502d1217e099885e91d70f6c3cc4871883621c2473c4671d4d23960d08a028f370f1452a41a78266069a2b4c4370e5e1f5a23ad3eb0f3511ce23a84730ad1238616e82df09f118ae219972d0c5609141f548df81ca2ae246ec3471345236e1d8862a91af0d1c93948d3863e46aa0a0c0e106920502468c17118dd2316048822286f7107c1bd46c78836266a27bc05925610b9627b82e4849f093c36380410591230e16382cb007e02e242ec75d061d2136008885d12e518ae4a6862a8543595c4264289a3c646e41409190843b08748e591ab05163dea10ec21d05420a2245fc18d214122f614f917c8c5757a4315484da542213245dd32f1ab60c3a459cb13213922c6152828b237922be1528297232d22a613b95ff0dba1d82388ca390e21227e217872f1732) (ReplayFast.packedGroup 6 0x116cb5c84350caa20d442083c52ba2097402f948f07b62e242a1977480bf49f40d196b9070a2e72003c1c924fe1e8c65186530bce5c0c0d0962f000e152c1b1895f0dda1e4c0829397111e4b9c3a7805f209e16a412f848d0dd5068e0d1832e83530f7c90541a38346072493f841b088e228493e87dd0cae358c65e41a38346007c0198cbd094e0cd462e41a384122ec464b81a32d36007a0d1c65b1442015c1178dd3106a20ec41f884124fa233c73082152d6e1f8465181a903461ea464f8c9909da04342838d04841308240e480330cfa2efa104c01f24fe106c223969b11465e7c5df405785d2015c61082092d721f9421880c12b3a2e4cac183b118362f6c130865b06ca0eac447895f2ab1082602b82e9039214fc61580331879015e17480570c82082413387e508625f04ace965f2b0631fc625870f09a62fba133c2090a7e31c417481c9006631fa104c0570c820ba410484412d721f9421880c12f825674b2f95830fa60ec43bb83650e1e10840998267173a31745f380e504765c8c43f88871116499c4eb83ad041e31a40ca81670bfa07e42c480b1014a4d5a133c36508420b44ba483a5112625744468b89180e219c1d5865b01ca0c0c133835f0fc10826b92856f06020d9421082090bbe31544d3819507020eb22efc2090bbd0c06174856f2e4a14fc18043678bfa154c29b82f486030724019836506ce0c0413289a7145633022b7c53f0ade0d945d886c7192e5c9432d8dd3106a210493e888b2d211b1e2b78bb118aa196c2efd74912ba55722b7c2e90a7e0724019896f177d01fe370931a80af0ba402b87e508620304be0959d2b060ec403f8c7f18962fbc130834509a61c3cbe388a92da6468a269c34505a2109c3bc43a5902222343574327a34a512c8f7407f80fe317463380e5011f0d9448a407f85a210841b297491126223443f95db125e302a02bc2e92e4a023c638807f189625b402b853f18fd01fe63897250d8e228403f8c80811f5c94210832709a6327c3c3817706ca0e0c047887f19461c5c1d28c5489a70ba419384d30a7e07240198cbf0602200c1328cc089a75c941b3432788425c941938c9f17621e1c0bb836509a60e0a193c2e9039214fc19344d58bda3242193c0330eda32fa180cc55064e3172174c2e92d720c045c98c212f82211400f430185d25f0400f84310fca5ae418086410fa61ddc26a8ba52b6e31fa26ac01f08f221fc443884124ce57446e98bbe86035f0400f96b906022e9464184270bbd0c0600f8655106a20e442088832ba211e43c38bc685d30ba46158b3b13063082174c2e918e22d3c1bc88a124fa1f7432b8c8085d30c045ae816f05d20f9c2b78c550e2e13522b7c16f06ca0edc21082d12e92224c446883510fe2ff41d6882908f2328c0ca8c970eee198411183f708a513561b283b70f46328c8e488e505d622321b3c42106cd0c06174856f06ca1084b8a83011142317c090843d2dd2224a175c4211102593440842e9a4fe0f9c3ce927f07ce43fc174842106ca224c26a42e985d60bb41748fcd2236245c86f48ed96622664607484786a20d1c5f342798cb609e2414c22f041d201662a8bb10efe3262030c06104c605d23a3c36517dd175e16887468a97327c5ae8ca30bae152c49347478cae259a32ac6971ba632fa1f7c3ef1009177e0cc83c5148917162f385de8adf0ef41b282ef08360de414788a105d6224a177c41b0886228c0b7836505dd023e0479619125d0c065a2829d169d0bbe4408837040e0dfc1c182fd05de0c022b2c6550cb2331a264c3d71ac50b164da82df0f1a0b1222cc5a708b2086217ac5652cf506be1b8801f006610dc397972505ea036c32081af0b061ddc06d86410e5e13243318c66899310643318cc526a2210c41b88812daa56ccb9142f586e25c9400f8033086e1cbc26482f5035d147e440856f10210bd6320856906e25c9420c84370e5e1d1c17a87d7059e100cb3c91dd27450bd63bb80af0a3e035407780e901ce0bd48ee87dd12ba257c41b87fd0b891d1e20c8b9d0c8f5c4c4508446835f0dc4b928647035e59ecb3c840302920c4a323c419173a2f1cb89887f09ed06be20c91dd0fba25744af8965106e220444788ab035e11140428c6685eb17f417a88292eb9171610787b502ce5cda2b7c2cf108d147e18988f50812100c16e835889931064b9343af973a2e241a58445114249f41c2d551178506be0bb87872b1656cc1c24155880210241b68906822356340bb8eda8067044400f8155035e308420e851f172609940198c450c8e310427684c907472494621433584ca13420f6cc0f1812270c601405788365c945d28265134e048464291dd032a3204b17976509da257c1a884c9111e2fbc64183af11fa097c0f68aa70e8e1d5c02b415586e25c941d1836502aa2e4c13289a7145631120aac4192dda055419a8a4a87470dc4b928d6287032234447881112be0b3c3f087390e3d04460888327983606be1df8d628223007c08889bf184210d420e83bf035e0d2c5ed83df0702310427686570e860e8c64e8326874731143d184c92416481c621874f02090e064b68b92864f59e4b3d840104e20c5a088c29d07660d9420c8327114211140888c4086cf11c436341af874611120bac1750ade17141b3838082f70b6c0d7409f87be027c0bd88ec8a3f)))) (q (q (ReplayFast.packedGroup 6 0x20842c84677af1a49d2004c2510011199632989268afb19842be465588322402105c3df0415193e32989448c57094443042358e9a08d213dc43104f5159632785648057080401542c59a1e312a0b1c1630589182e20e86928bbf10dca54434184060d022bec5fd0af9174e6bc8dc12c824f14bac45c5af821f9435e8482862b0c54bc082fb1a690c568c6831523b500c601881fe879f0f3c11d83531add16a6210823b0b510bfe48482fe8b530ed4b91456f87ee231a2a5c19104064ef2283c36709a10d6e3328ab8823b59ec08e811900f206d42fe835b0aa60bd2208c4110e1908b634587dc842f228445188371082085c116805a89eb17f426844d380b6090a23fc35706aa2f621c8c0df01ba2e3a13dc7e5291d067e976819f04f50d0e037952c80130e4400440eb920a2b9a069c2e1023613d407580d2833f1b9c2e7416baf6e24e40cf834302d511c621e93c9043d118623088af1da111868f388bd1ee5101601f979483a3556c458975f23cd07360e681d084b309641cf43f1924634ba1d7c82f0b950e8e21688fe871319dcaaf4385ab7e374a1c0c0a511b500c601881fc86d70b441a2963e80af55444ae896112c621bc424805686d3044c0838b0c86bf2574aa8432f8ef615341b48766841702bcb0e415392ba584a02dc05b02a6082a193c68f26e90c0e21892c685d30dbc18342c58ee60dba159cd7309a10a4606f80dd183908be13497d0842718b4109422784c20c9a109c63f08fe16620b2c0ef04a205920f6c3c50f6906061df871c82cb1e24bc9412181f6060407d81b5014a07e2073c7af05160a947fb40d1814a07bc2e94091ac8243443b0408f9bf6337c14f8dde80eb450c7a481d72135017e84b908103a63cba019c04b090d001e29f8033086e1eec04780e70402001c16d871f024210f40158f5b0d7e0ce4a8380ef00b21b8c13680750cfe0acc399861b2f61001e07396b903da00cc073808f00be072421b9333000e23ec397858301b60e2c30e861b027a0fac10980d1044e100c18980e901220594202422784022f5411382dd0121089e0b28317044d084ea9d93552f560c3a09ec0ef1d65001e0f6805f03924ccc019808f0e5e5eb41f580070f960e2c10982512a76039c02f80d10cc2023c019838b086e04f4201831301d20244b308404827b039c100803317aa0b7402f813d01a3072406842138066039c100808f00be072421b87bb061e0c441cb88e101de057431b866101a31e8c30580d12405001e02f803301ce07b40e49333011e5eb410983eb0e5e10dc2b48af90c360944117839b080210241b58313062e0354074822708ba0a44230800723360d2c476422f811e00cc02f81c903da4cccbd6821307d61cbc57c8251086e062c9aa801704ea08bc201831301aa0a4402f81c9266643c2148c2610c462fe2117c0330ad2186c11180e6842731544878c6683db00cc047824501ce1cbc2f496cf1a3a0b74077813d09a1039e0478033086e1eec07381ed05b65b8c21c86c283db039c117803282db1b740a4833c81cf017c0e4927f011e017c01997ad2d362ec44878bc6811f023c93b8033011e017c27096b901ce320c5d283c50be205c40cc865b12f1039e3f280330b06138402f81c92da606341db805f006605bc10990b281a307242e2408f811e0344638805f039200ccb7b8469047205b2068c033011e017c0e484e52dee288a047c08f18aa31c421180330e5e0d9402f83b71932195c3a187e112ba220428f892f2e81023e073805f00661cbc1de84370f765a6c4cc8623011e2e9464280d50c820804330855301a106be0e492b281cf017c07383c9083211c43a240e79306312a047c90f1905017e29f8033086e007c3558033003e023cbd6805f09ca05ec06a80e7192e327c5d88c990a8632441f896151191039e019805f077e288c272405f8066007c04781af2f5a017c62a8c97193e2fe413080e701de326432b87430c561f84651895f12c203ec447886f17621abc089829281cf00cc0d78bf904c21cbc21b8313058a0b3c5d8865b19321d0c08987e1251e0cca02fc033003e023c0d797ad0e5e10dc33e83bf083a0a4416280e901de017c07380fb0ad21e8c8ee87dd12be1ff43bb87b30f6a17540f681fd072607e20f6c5d5016250e40f686f30fa10b16188831304a2100c16e80e70446087c312811d0f4a2152148c033035e0efc1d741af8e5e17a405783df058a0fe2047c033003e1cbc0d784e501aa5c940bd808f0c82277c6388bb108460d941749612811f00cc00f81af02f6139406a808f05222e944628bc686035544211836505d3147c4ae41af80660c0407780d52e4a007c26882e9035e59e4b3d8401062e41e44ef808e860300cc39784370626100c00f84d105d259e40d7cbb1035e2efa174c67d19321dfc62a41af835e2e92133c6410fad08be3f280c104271bd41c4408f993e5c940478c7081f759ec64e831680bf039c30e861b04460884200811d062e03ec0b240338a7e00ca02bc2d10e86044c4088213066500ce02b805f006608bc22d96b918862e4c0b881990be20f149888978845f017c02b83a300be00cc4b48c2a8067017c61e8057003e08240198c2a84131f94b1a41a38ca6246a02fc05703461f94b1a801f2d72116c213805f197e2f1c07286792ba1017e02b81a30fca58d400f85f1084e) (q (ReplayFast.packedGroup 6 0x50a4486493d926e25644c2894514564fd4221d2b508850f1e4d983c7131922be4838909142e286c273c41f0cb2139a2cfc59f21ad206e8668f490396426a391d0cb039642620e7c8af265d017e02f81cf0396075c86441cf9e8a073c79942038be2080a35dd69b003d176e4cc801e8b87176c32983bf2c91131632e85ff0989153e31e896a881f260c16243ef87de12cc256922287df48dc25c921085ff170c35d8636851b5e743914203878a080a10ac0ed133a001c4cf42058a8a2ae2101c78103da53dc1f7893c83ab278410a41a5907620e4435888305fd04d60b796e514a503c6ab580ed058902767a48fd7026a40fa047c7ed1e6607548404043811e080c10085dd023e0274002804301e20e6400f81479b06337c0e58db2812f27bc146800b012d023e2a7820507c2051c207843913f20cec9c0807125da206c36e8097000a389402381a5011e24ca4fcc43907fa43024e8c201140d153e1fe852a834b547c0fa81a48a571fa4ace420588720ff4227414787fa10e42278147023e0524002414787c20f74008870f040608140a3840f07fa14ac011807100e60a342a7830f277654bc54f89d113f234922a7c3e107ba080c10281470a9e1804268428d93de58ccb4f8cfd19ce0a346754a55885e5a5a529c36502de5c5a528c00706e22182527c8ff139e044c1624a4d8fd61e6451a915e949714fc00f4a49877e28cc0768a1288e3284c20e827f0cae1f744ae8965129a22ac222834b143e0b6c07a847129561c3c39795d3121d291e0d588f489a725744b18e03106e253442495ad09a5290e5198446947f5e149ea4a3b84c2241a51cc16b0f7e24ca503c97912aa4b344c246938bfa1a4a068c1e901a123c620f960c89bf27ac2378a068913137c0208488852b442c14a914d054a0a8c51c8f4a852b442c4788f4b29a243a414a8a39a23a517400148f184fe1b74885829729f643a2456c65d2b0d17de25a88ad11e217da3a3cd0f0e8d211e6878846800f343c003401f9a1e007a153cd0f054d07ce68781f293db343c4f64a379a1e505a51acd0f2de528ce68797249463343c93f4a2d9a1e4cca515cd0f1dbd28a668795bc9113343c4444a259a1e2c92511cd0f167528866878a669323343c4c84a1f9a1e2b4a50ecd0f1835286e6878b9c9433343c5a24a179a1e31aa50acd0f1985284e6878aee941b343c65e4a099a1e2c122fbcd0f0bed281e6878cca9403343c65949ff9a1e2c424fecd0f197d27ee6878bc693ef343c64f49f59a1e319a4f9cd0f199927c66878c4493d7343c65b49e79a1e2f2a4f2cd0f1981278e6878ca293b7343c66749d79a1e2ee24eacd0f177d273e6878ba4939b343c5d849cb9a1e2a6a4e4cd0f16b9271e6878ca49387343c64b49c19a1e32424dfcd0f184126f66878c7e9373343c57049b39a1e2d3a4d7cd0f190526b66878c849357343c63849a99a1e321a4d2cd0f16ed268e6878b789343343c5b1499f9a1e2b124cecd0f188d266e6878b92932f343c62049959a1e30f24c9cd0f1855263e6878c42931b343c59849899a1e303a4c2cd0f17dd26066878be692f7343c5ed49799a1e2e224accd0f17f125566878c10928b343c60549399a1e301a49bcd0f156124ce6878c029263343c66449279a1e3312491cd0f1811247e6878b0a9237343c541490f9a1e2c62486cd0f18b924266878c62920f343c62a49059a1e2dc2480cd0f178523fe6878c8091eb343c5e648ed9a1e32ea472cd0f195923866878ca691b7343c57d48d19a1e31e2464cd0f18b1231e6878c328b7f16fc0a948bd917a0a6414f8cec917b33fc14b8e6a91632c4c00c90be915f180ca9948878e565cea434c0f92d85185e5d98c9b10ce544457845a38ca21f844af896125ce1ffc30b85a290cf343c2a28ca486db037406f8bd6864b0fdca5b40ed9a1e03b2138c40305ba0c92051c43307be5c2461882710df20db405148619a1e2e745d284251799216e2f495792561215648682f905f63f92422c3512ec920be072934d0e2a13b44a98955119e499c28595ab041d085e20e97a9042e2752414d63d2aa120861b2851e9027204c5d18781174d204e3c1885a89ab343c26a8c9e900b1474a9b48039a1e31e44b78bb88fe3343c9c347d79a1e40ba3e8cd0f18565d9c63847a98f521f2e68789f68f6b343cba747b39a1e30acaf38aee8f5f343c70947a99a1e2bbc562834715a51e766878c91079631e23c3c787181a1e0c5f647878f021e1c5f8478fabde52e23c5c7590b910cc66878c6b199256f4198477b9a1e3b8a3bccd0f2e8514666458c4d0a3232223b9cd0f17a65444640476d9a1e5d5a25ec65709791d9e68788048e9f25bc16244cf8cbe133a3a6d70b0f851d161dc97128e670d24612471f9a1e04240838c628e3b343c64c47058fca177e10485de8dfb06f41d746f5ac5a21a4a2043d187a254c2363c6c7152d1bae54e86eb173d0da640983688dd7042c0838bc48bbf5bfcac184030bbd151e32087cf0a8e1e3c3c586fd01251b9e168958e86d30da456a46c78fe22e6a28dc4232d7d0ed61da851a8887106422146c38876554a088c4210476044235fc3d1123d04461b283b502211af649b816f11a11aae98e8f5f00e6087a30bc6170a5d1a4e0fd81fd013201e2345c94d106e10acae9820f0e1e0354a5c467f8e0a087233cc6410b2a) (ReplayFast.packedGroup 6 0x10841bf865b27460eac1d682d305aa01820cecd7311ea04d44d483b906ca04444ce84210cb61f749d1895d12be0b3c1688881111e285c1d583ad0872097c0ca8339125e046c34989f2826b04444ce96512906285c47a8931084e015a088c42f1262195c0889651258a520c50b840311ea1d0cb0995c90226258450a87ff2ba904464d483b906ca14fc2178111142e05ec21c82db11ea1544b0989db12ba257c440888f125e0eac1d689f304be06542fe854306721b2c45d811b023e01e427e411188460ee41b289310cae1d0c3f0895d12be204444783b50756255412f831b07c202bcac18815238d00ae0138007123600ac3f285df000e246c1048007133e5f0450484310fca26e42108a5d2bfa24dc11d811113fe1904b2f87d30e1e1ddcb1c888510d659ac93b8a1e8057001c013891b1426292409a841d0cfa272c0d787dd12be259444788ab088a00ac4cf87a9045210f413289370f460a744dc843507be0bac8aa810505f627fc805819d0d4203f2175c0070eb21f24396920901fa2974813429d86ca259c1d582cf05da097cb3891548057001c509841d149206bc3ee895d11021cbc01589b906ca13dc28f864113fd00ae397800714261074524867d139606bc3ee896511561114015977f126e11c448f402b800e5eb44ff872f035e1ddc1c59649005617b44f0871311b504d6003813501b6160c30e861b0c8227fc3bb8a13149219f44e585c3035e064cb2481b52cf259ec13285d50806040c13485cd0a7a216cb694135800e284c09a89ff11f60a7433e8335139504d609a8777000e267c0ceca130cfa170c4e58193035e19840da891f044209940818619143d04d6003899f14261074524805101fa297446289b9026a24dc1a881af2c2104d60038a4907be4032013c027033a04d40038a13083a0ef4147ca132d5206be32b891e826b04d40ce802701da06bc147827b051e5cf44528831114620dc1e4800705de05bcb4989950a6e0f44175428f839203b4003899314ca26aa0d7c39301da09ec07683c9035d04d60ce80272d360e0c1c98357026a03b44e78919130a0fd423441358e5e10dc147823902690fd612386b309a10a3e397831101aa0a3a1c9c72f086e03b44d5842302de0d9409a8239061e0c4416780d5107904d61b283b70846225497c8134870703b418583b706ca0e0c4c9842101ba05bc1fa438381da0d543da832fad8a265a185c9ab06aa26fa175c9c103e60bbc463427b825e23fa139c7f10f65097607e8fcb042b037c52e8994833b009c0ce89c7077a0a9c4d484191262195c0d1d6a9138d067601389c7033a26644ed419dad3623d438b8a17004e271c20e893102830ef425e4027ad36009c3f288f5028224c432b87dd12be223c1e2800309a21c5c3618a1728ae06543a18a03061644744d485e112a905061e2890f054e26a40b7842306ca25044ed89310cae1f744ae895f18c220dc4408831033a09cc50a4027ad36050401388f4833b26a451a83d10dea23b20b9c99d01aa037c18988891429009e2fd89a92e0226740138a170bae24c2013d7010bf626744d483b706ca05bc21d81c909a2198438b8223121e29940ca82eb004d0506b4d81c9000e5f040a0845b01da27fc4c88a09139610ec0b88173042a03f407284270d2e20d441d883924ce49f447488cf0ffa068c0c9891f078a17c4522832f09da195c12e8195033a065c3f094870e7e1d0c39d8103143e09ec1d189ed07065f1c387850b08e60b4c3fa43838eee0e4c3db82a51f7505ce21d8201000e03b422d85830e5e514493b845101821e3450f82df07b60e4c02a89ed1152171437b826117321b7c8524141ad3605042c187772e02273c0a2d72b08f105060b997c1028226fc4ca8b2901be20ec41c88cf110611e43bb97c70e1e14244cb4141800e5f0407e8173070626f46e9883b104605040a2898482835f044de8dd31076233c411800714ba05040b889af0c82597c387850911fd0506be089bd000e29740e488ff0a12050438782c52f8e151cb69818d1f7d0e0e21380072f82297407e843103920d941db816f040e20e444183830eee1f4c32088f882e710c400389b906ca0edc0b784232a7e20e444183830eee160c3e9899f0c8205cc4ff456d8d4a15b21fac13507ea081a532c16f01ba423ca328fca94c303b459489aa8dc31b8425040d18132034252fd3192635072e86381cb212915e60c685792b0921564df934d13791aa6aee9472809b07448688037809a4bac14080368c0f0c9c9ea425590aa530a0d2c7390be624c2070ca5f01c24d044d540e194be4d0427d82e7026603f452f80e112b21f443d981a502ee27dc5308255295e434430386a91381298609980e105ce1f443d984fb01fa3f8a0d2c421034a083a52fc1331491297606e80e51411296e17380dd26b9168652c85a08da71b4ca214a59904a012c9434a5781ca2b02416c82d297d226637c889894a7516433a48b18f320634458492b81fa063400f827d07ce429c7fe801901be24aa503c8d10f0623b248cc2c5069e26aa308c9c3069e24322e2c007123627fc2f897c11412236c30885c51231013602691a493f30b149fa89f48bef159c2fb464794921074323453d93c2292450f8937083a14f422249ef9356198c4fb429d9426287c4cf829d137127865158a13143e0d2c49b496b9386))) (q (ReplayFast.packedGroup 6 0xf9433640458f5e011412d86870d061e841f291c880fb0f947fe407181da04cc03e80e10f5e09cc0ad807101fa039c07985b5295e434412b976a81e7264cb59899481c303b40708995137e10c43f2949701e6266a070c13300fa0d4c12e407d81da25ec49c80e108621f944c2949712f2146c4914071937a03844df4051804a0184be0802b00a203b43d7807d257a0f9426880712da6000a038d2bd01da04cc2fe855301f611a40968071206903ee861953b25fd01f60158061004a04ccbe080ed0f5e0f9413990fe80a303b4be083e50a0e01443d7813300fa13cc95e8a2b127a5b4cb3e844b04ee228c41b864913f101f60ad813480a35f0407687af00fa0f941b387a300a213cc3bd407daf8227ba028c7d12eb6460a012c0610056009402880ed2f8201f4279815b01f64a04be0807d09e6056c07d8133149226ac1b280dd122a141c4fb415b8f6a108c4d54135a50203ee0998a49065e264a051c8e52d8a270203ed7c102662924396864300fa03b4051871d120e0c044d540a381da04cc52480a312320d3c20c96c51211028e20e8133149209ec2228821114501f6be087cb0266292407684d106ce27bc22588a3106e09ec32389f880a300ac0998061004a5f04076872d00fa0144081976d01f604d439a80a2826b1ddc099976d26e2292407687cd0fae028c2348123047209b40888773139d044632a92ad2e29028e9dd966d140a028c4df40fb81da190cbe084530ad2105c3eb8a4311422104b5b899b12020d54097405181f6114c02883f707f6230207dc8fd2822000a051c99312de266a03ec02b0266018401297c101da04b403890330fae0d3c3a78a1a80e31c7c50d810b12010096015806100e203b409995fd004a01f4272825d0616028c1aa899b132a03ce28d8996814727344e1851b0e390096015806100e257f4012807d80fa1d9a012c02b026603f4030872f086e03e40389395014638fc01282b1067a1d5c04a85830ed2000a051d5fd0266028c07c9395149240d487f81392d623cfa051c1330146139409696b12ee1028eafe81331492028a073c1330429028e09980fd042a3f32038c06100560c0c03880a313861c749da8a60814704cc5248419138a5b14506407d826629244e28611025e2832038c1330606292407689bd138a26aa030c02b0266018403882a7135101c64e3896f11ea01c4097893080e3271c20c8365026629241aa834f133a285c21e82db2e2a0694450833b11165812030c07111ea018401389a307c200ac32d87dd12c6212403e8801142d01f621c96e32dda26a2038c061004e268c1f08d7308761604ac189db258a267432989a912ce58bc3d183b905a2257c8e48a17111e0a72030c955004e268c015806100e20f74b718a17069a0cc2038c02b004e268c0308955078604cc4d4836500e20b9c217807d08720b6c0b9891513e6028c07980e7061e4cd452a82350e5603e469780c9031e4e6c03c804701f61e8c9dc964e81f746541528f5681cf00ac0998027134601844d4807100fa0b9c21782db02e60d944aa83c3122a27cc05180f30872108c51080e7122e011412d869f0d06213c9c091550e7224c432b87e112ba257c4408811111e5c8c38183ab0efa1c6413185bc81cf10e44b992e303b20c1c11a95fb0c56039a079c2db087210bc45c80f301f625cc97181d9200a3abc18340fba186245c022879104b61a1c4278e77082a058c0ad836f03c25c72079c8b905b610e421793351c2a29548bd971d0f4d028e16d8439085e08e4187933514aa08d4b8e80f9109a34bc0c788bd082a1b3c344407d935201c4211806106ca25545108a1714520d3435783a5111a224416782d705b220dc440886500fa08e452a89d3142901f6211836507865c8c1bf82ab05521e14377807d02e901c64d4836512aa2674210823b0146285c06e80708147018421c80a313b635cc47a89a906e62672051c9551352267411d83530b3a1e8c8bd80dd278a4012038c6af123a21ac448406192aa0f0c4e3835701da0f943f591ca805700ac03087eb0056018448780271346044403880a312aa24c44e383bb01e623d4132817b083a276c422899c81e719644e383bb083a068a051c071138e0f7c1df8135097d01c64e380fb11ea107450b816512aa02bc051810300e2267416883470752225a038c3df262e26d403885ea8147285c0b2895507be02bc498935102262124438899d262e028c389824504924bec47680f3077e121c8328f21095a418a0b2c41d101e22844209351126103ee4e38a1701f6061408e89db0ca624c43a187d912be4b9c0b280af07be498494d81f711da17540ca959682cb1f644b0886f142e255451483bb06963aecbb440fb942e24c44f986570e8603ec4ed95a309da14fc50a40fb8cae271cb3d812101f6040c30080a50c32267429f8164822300ac03089c7121e009c4d189a90ef210641b286c913b604d450b8111023a27cc498892f0cae1db418e887e822304444e3413584ca044633e88f4810b0c9419c40618056243c01389a30222267409a89a900c2276c1dc83650ff21544329962f032a23d44af896128de269c447886f1262040c50b8743010a4f02030c02b004e268c030895f1ae6584c47a40618056009c4d1890f026a26a4088899d033a0f844aa8d7311ea2884441888f0b521e141b283b90476) (q (ReplayFast.packedGroup 6 0x1ddc0b384d1250e32aa10ad6ad0426028c10783b30a7627146544213842603b410796ad15f9084e1df80ed15ae083c57e97a913be38a445080d50e1e49f4a6d8acb2aa22bd2107c0ed0146083c10980fd01521a6a109d5f30145083e29d80a281db1514051c0a311b603b41aa860b03e503b605188db01da07cc22088c7041e23b43ce9715138a2284470884124fa239475b955113ae13cc464420f81465ab40f940a3877e001c22088ed083e028a0f6c65911c9050e1e281ed2c92050c49f420983821e8c5db90d883ef497492d87ab24a9078626881d98fd255fa0e6c1cd09f65a6cb09801f09a2258c302865d0aa621241218195005a172c42786e5282216820e6c3850422231c0f98371039a200c4e041cd91b607cc32d84e111da4ae44a5884124fa5adc97b928d020625f446441afad7e322a0d2d57f09a1068e5138150833b0a44b65417ba39a413418a968323b505d61c8889f152505ce06f80dd1871017e02f801e811f1fb40e6808e82cb189c33a416382c60f4c1e689aa82c725641e489848153296c054415f832a080a0adc65307ae5aa20a9c93500ee5182079c48715ee1212078c0ed0055025e00387ea80434ae44a5927d2b222422000c07d085e00041ee92c50802008404c802501e60c9407480590f4a32741cd877723ba56c2021c9012aa2286a010c00101e213c49628403085e5724a41965107ba00848458981124625e413c8938804300041ee9651258a100c21795c901e213c401292fb2bfe590caf8854303fa059ca8a8043012e0084464404380860a543a188e507860082078c75f01e1010e0218922812f0f0c4c040438d160d7a000c0f10ebe10bc0788001271e4b24201843b0086054c29f8025000e218404b887925f61d5c2a1875d11760c940a4815b259a0b120add2cd11fe293c468874307de3caa04bc0250f16529c04b415380024b24201842f061e03ce3ae80f0812f422c079404380024b24201842f014a02bc0a6878e800303c4217809705b6217404b83e101e211340a9875700020b6c217959b2702010c34184150c56096a0a9c09710ea03c204bc02507c203c42268007085e056c07781530002529c182825b0d0e05240a68097082a0dbc0b1815f28de21820b1d633294e08443df80f2812f025c4e8415382b605340ad80ef01aa0094078800707c210bc0a4875d0ebe0c3c167827110c205940b981530856058a0b9ce6509a1059626885fd146a1aa20b1c837129a204410787c30e8e0dd4527849881e703cc4c0415b81e210bc0ad875d0625056e012800702b607d40a7810309a235cc2fe8861146a196ca3993a71295056e16e840907c203c42688d731cca03442a1875d0ebe0c44861815a81a30e042ad80d082b7053c51c813109360e82078c0f1005610bc00397012b3a03041ee815b058a286c9668a1682b710bc06083dd2b3a5c04003958302b623d44d4869d12a9056eac1815b01e6273a0add2cd14a104d6af7832481e71094b09898511fe293c4af896104c21d0c447886f05261aba078c1332e02039a03ec02b01da03c4524807d004a03cc3c189ab2d8a23fa079c0f1005600943e087eb01e603b407387eb09a229348af8661036a5d2c9f340f3949200ac07686d481e3039c01580f3056603b44d9820101da0094215943f135e04d4330855311fe56444ae8837129a274cb398dcd2ba626f44df80d50e1e18fc97184670c6e13ac078413581da50fc4d7842b078a07244d6962f0342179c3a6895d12be27743328777106e253441881670a92274c6e695d3276626f406a870f03e618fca15821327e103ce07384d11ae6044448286570fba03cc4ae4111aad60092073c02b01da039c4e7802508464ae4b56894b139a03ee1dc836524fa222c3a288930fb60eac50d82cf2cc903ce4a692b90049039e701802b004a04240769617257223fa015c9910056272c012842b2d364b3426996128057006c509841d14920a3a00dc01b137210ec688890f2572252c93e81af0fb9006e073842d271e00ac0d787dd12ba2534ae9870f08561f0c3bb95ad13fe257c3fe888f12ca039c00d842d04020f7448d80fb01e60e7cadc819306c610344cf86610aa622749a682f105e60bb450485151fc503ee1ed95d30e1e10ac3e187772b5a27fc00d843b040200041c680fb05c2267c6c5934d14125bac39440e78876287c073895f12c2223c4378fc307620f741ed891b126e09841e095db209e06541f98193290e040c48f87430665006e7e181af02ce0f741ed838f123600ac49b87dd0856257441b894d041e574c06a870f0036267c52e82fd05f614dc46d80bf08e903ee67483872dc503ce3cd87ef17f9039eaa8891e81c3072481a903b206e40f40f785f7205901c63c9978680c317fc0fc4051887221ca022c41f0852264a013c2db29550096013802b00c20094076801f2f8227244d9804506aa0d3c5118a19257a11a43bb82390221011600f97c1139226cc1d992b2804b0184015802500a201c4382802b02660184012805101da01c439787af00fa01144f084e505b6035413389df13dd01f6211841d13550116012802b00a203b402287af130a24e44ac844313a50116012802b00c2014407687af026601c439780450622139403e90c3294e0f948e291c10a0625aa022c7af0e5e10dc07c804508d20c3c13a82dd2e0a) (ReplayFast.packedGroup 6 0x6a153c4b700350a8625c801a853b12d400d40898112006a14dc5ed00350206040801a8527179400d42918bc6006a147c5d900350a36259801a84f712c400d4273895e006a138c4ad0035099e255801a84cb12a400d42638976006a12ec6f3003507de0fb923884b70efcb624205840a264a12bd53705190026125800880bb0174369423b90ce2bc211ac6b7091108a62a781b280b710ac02d4215819e0b8a109c6b70065083e1b486ea8413211c50e834b12f5081e9f285530ad507fe2f7801a81f710acb4d89cf257203ec4a541f78b3e49220f9c1f310b22df20f9c10702122f8a0f6c65d14a5021e043801a83c7037406f8c1683bf0d545ad41dd86a60d5c61241c583fe071400f405f83f2017a0e6c51709f2033c0a741c7801e005c05e418780b2226a098c93b2201036606c801a803b007400b813080e3061c03841b3800e03c20d7c01b0eca44ca0d2c48f0035066e0108a1682e304cc03e416b887a4c6452f88d70742528a0b3c16f02e2307a0b1c7490df25a3a0a2c491028a3fa417c901a828b0bdc17d91888287039c03e412f87860f14bc54127878a1c02088c01b05364cbc230410593be2562045c08b003503b60b183c71391039e38b84d081b705ac00d40a988de006a051c0cf0d45009e2fa801b8036028c4e080db01ce31b42dc8c9301522b94076853b1912322c28c81cd1d022ea46118027136103b600d80a31382036c0738c6d0b72324c0548ae50e1e4efc0ee8c230e623222073c0a30036270406d80e70baa18142fc8b5301da323a073c01b014604146498c8b0cae039c3bb80a30036270406d863901522b943f1853b0f9e32244f4870f2ace13b434841058f06039e00d80a30222324c3dd89c101b618e407382010cbe13442fc85530c6e0414636814505ea2d4a082c5530bf21e4c21a8105104a144c33c40ed83421afa073c01b0146036c4e08ba901da18142fc80e716a503b6051801b0222324c4e087e30146006c06d80a90222324c5d481cd19122b944e087351846322c21380dd01da210c424883712c6081c0b381272c5e323a093c65d0aa635d42c441118222028c00d853b13810446051801b01522b944f486a881b71344051801b138204443f180a300362704088863d01b62ea4646812716a605c445f801b0146036c5d48111138218f40938b53191a17c40b8854f0eee050a093c5ff09dd044600d80a31926006c05180db175232340548ae5138250fc5a9853b04ca146206dc01b0146323432d80db192656b4ac9894a81b7006c05189c10a76028c00d89c10c7a02a45728c890fc6036c6118427035d039e0cd8c8e8153028c00d854513810146216843b0cbe3bb46c797d50a56515200dc0510a76014400d89d901ce02a46548dd3024d02a6028801b01ce37340888bdd0151049e5ee8c34803704bc0738df700360144093854515ad049e00d81272a2231d200dc111024e039c028801b034a1f9cb4d801f14f21cd4b398b36834b06cc09380e700a2006c0ef81671a9e06943f381c6834b069402841df89a2049c028801b250e1e4c2df81c7ad362d920a9c5f90cba4b440a9412780362c7c0738127177635445da80510fd2006cabf8208824f006c58f80e700a21f9c0938ba111f62ed434b95f31719049e00d8b1f1bee039e02880e7024e56fc4ec8ba100a2049cadf89d91376006c58f81510eee1f9c41c87fd11c620c441a927d11f62ed40b885f10ae215cc309854d0a8a2a440f18b8107462e5c1e287e10f6e1d0439e856c824f01443f48051038e55fc093812f003608220e3c127036704bc0d9943f2d362ed20d9c127025e5a6c5dd412780a21fa409341a3af0a07da093c0510a7615145ee80a9024d04be028801b0a76007a088c54500a1039ea60836508460dc441c888300a2006c1dc866301ce071c0d18cb481cf530402887e906e220e44418831003618e429d801f02de11e45ef877702a232e432e85f9104a154c9438a590b421adc4c385cb03121a140fb81df06810146073801b134204bc4218111085a525c02889d68223006c4d0811111a104be00d89a1106e04bc6fb88d0825f006c4d080e7085a525cb4d89d681cf006c4d087e511da55aca1f88d103e6280421680e7106e25346a7947302ce1ddcb4d89d70876113c93c84d1000624cc38b85530d860a8442794791482436ca1590f881cf2574ac888e480a307b49a9401b81ce58d4268801b098a039cabf8799104e457a00dc0e7025e006c46d80f103e603741079673107620e44358883140e084a00dc0e70036275c00388ed2c6a4b34468401b825e109c073843b2cb2234410781b30036560ca4b8a0712660fec2d4805110fe1b9c46441b3841e039c21d965911a223b4503821511c235cc4f5812f01ba06cc50080010182560c2e9893306a608ec8bd932b22f1085609780dd1b5225444a9888310d6084e1e795831265039e07387e7041f001c03e40e78fd20094097820f01ce031429f88e0841f1fa4012842b1ae627ac3a69483140d04be00088c681db028c75b8ba88147028c107821301da2bf461a8355025e32ba109c20f0146084c33e8bba8427083c05182291952080410a8c7b0426524cb88835718b6301421e80b28453085410780a318f6084c07a841d18b61dac450927d2aa232ba063c3e31e7d028e20f80a3077e298c06392b72d8a))))) (q (q (q (ReplayFast.packedGroup 6 0x401c830808d1012201c9969295048201748f441c5a6860712064c0c9272a1acc09542518d06128211bc0b500b108c6096812b00de5f52106c15b004a08c421983bf083e110422380f1256e228445189fd10da20dc4a6820d2e9a4c24969972d01aa1c3c486824504a20e1c189832512720fac16782dd069609841ac832b141a044c4ea4231ad5a26f2113c0e71219056e0ad8c390f3e228c113894d159a30fa113c995044e007c450927d2c5e30ec32e85ff0a51089e4b48c3882b7089c55e89950c7208c43f18925183a240c1e58237003e056c61d865d0bf21504013808710563e4a11bc9951ace25b45c7423191de096c61b42278a8a265210bc28f034a168a0fac089010e26320f7c541011106ce0e480bf010e3c1a092c1ef172227ec09295f3179104960928baf03de2e444fd81b3085e14ac92f8b9b07b610945d141ef83de04d454b81f5069204945d781b313f61fa492f83db11d6204c8f641ef824a07bc5d741f5824a2ebc4fd8b9b087207d4b2e8bc883eb04945d781b3173604d454b89fb0f821fa41d1881327c1049609a8a97024a07d4a498bbc83eb14ec4fd4125826a2a5c1aa8125172106ce10b8135152e2e1c0fa8baf06ae06ca10bc9fb042e14ec5de4217970e07d45d783d513f657cc5c88135152e0d5c6b541f5970e04d454b81f517220d4c23189fa83eb27ec3f4842f170e04d454b852b17360d3411341ef826a2a5cbe09277177a2e6c1188bc0824b27ecaf98bc9024a5ab45d1412583662f24092895728e6574c3bb870f03de277c06a96cf29b62e1c1a58b9a83df0ec41dd83f9170d0496455883f2f5237341d883bb01aa04945c341b39792107c09a8a972502552c224898b17222284451870f24fa20dc6e68bc101aa55445cd94db102504d62a289fa82630efc1e1895881ef27d4aa8892681c30c949804059805e150402c408388065a74192405980b200bc0fa81e90fd2067c2684059805e07bc09a805909a214ec10b4059805e15140f781f5005e04d4098805901c203dc04141318c72523431285530cea50e43af810e81ef14a4af9862701ee2a1c67a81751f95020e09a805901c200bc0fa81ef0392020c11b84d10b3a575c098853b10d21d7c3ae94db036508de0fa8135005e07a40c384d081071e640098baf170e2a5c5e48ba306ae4b2a02cc02f03d2516c02c80830a8255520fbc6cd2bad004e24f8012826304b4bc1903302621b1a0d9c17501fa0432087c1f7226e45041329128821b3edc7e98fd50bee3f3a070c4d1036604d4108802f03d207d40f783b10b3a19740c3853b0a52151443495d725761d7c30b821701c204345fa8c9515d2097406f8fd4821b0424086810f154a25d412e92cd21324504865941b2251085e02080f283ef07dc139829d224907de89a8267224d06ce1d8896c833f575c0c3c61d0d9a55bc2914181a07640e4132903682cb037c15a41358a8200ba069c041090a034631c84768163187c0b2409998a62bac1a68bf6810707a401780590cbe088c21e826928b501660a5945a80a7100c1fb8134805f13440b8802b005e0f7400094af000e0264058808303d207d40f7819f01a2014c02c832701a64c6c27e40d3864e4edc29385ce80a71e6451a8053142228ba068d4af000e181c0c08a35046a034c06841818b2e154ca158d7c81a752bc0038799146a034c132875f265248fa069d18f236e0a048ef40d1a30e474414091ae80b3154c2ca861b102d00be1f28171005600bc0038099014a02c40f481f503de10cc02c818729123274bcb94392532034202cc1f503d205c401580b1000e0164a448c9d2a4250e4068c7eb0f46490492a8265245901660b8802b014a02640178433119a016418980d10e1e203401240d182e200ac04c802f000e0294058808303d207d40f7823b08560f94031843304ba07dc068838701a633a44e6961312ba2534ad795d313ee1c3ca4480592581034e11c80b104ba1c741d8807b14760ab4829886281a310cc003818729125e5c26a8a3f050d00be0b8802b0366039c003808303d20ec41f282a901a2266c47a841b06a200bc22289fb114652244a68381269a034c4ea40d182e200ac058808304ba06cc1f282a901a2026405281e903ea07bc1d880250dc2060414d8217193a067c2e783f1067a1b7c20083f72822213c12c421786e207242b28216830345043048d7f067a1d4c14440d183d2039c0038099014a0ec4081811b0bba08dc0689489055e0aac4f3818113f50aae2b282aa855f291c4ed42ab941e0d440d589f085530f940b8802b0366039c0038099014a02c404181e903ea08ec4c989cd04ba07dc15481030236177411b80d12912278c22c89f68553039c4e6833d0e3a1ce432c87df12ba25349a6853f138507dea2e8609033e4bb40fb89e2836705c401580b101060ec403d8ec50366264c4838a3b068a0974157886310da0dac19681030e72001c104c7eb0e2106ce0418171005602c41d8807b041206cc0038a1d142e23c438a853f121906ce1048261004a107c22288a710ca0974157412180024ae44df408383ea020c1f283b112b227b40588099024225e40d9895506e2072495b82170cb2248a090c1b302421fac4c487a312464c740d29240810701f4003895507ba26143c1800112f65efc4a5927d01064b344bc40839ae658bc4c4401b8106) (q (ReplayFast.packedGroup 6 0x1d543ad875f019a04a409b8023020204b49a381391f0e3dfc7b08f911f1e0194281817903ba0c9496c41399e8209947c54023a5da132c19e8f2b1e463c7419080228253033414392ed09960cf40f98f02819b04ec09c80cd054e079c2658fa8819b04ec7bb901109960642044c067011204ec066818703010336153826320250226033813302fa0324044812d03e604fa044d2ed0a7604cc044954d00e604a406682af06761d743f187bf064a0592157cf97053a3e12044c085011105f60be81811efe099c7c342a981523dfa0bec17d03ce0aa20bec27304ca05f2154cf7d053a3e220f3c13b054e09ec807419184e240620c3c13b054240420c0d02102763e320becf810276404a0a9c29d1e8104fe791829d1e510266099801325760a3c0b8802d0062019c04c8ab501121b84154409982e214ec099801325760164147802d0062019caf980990ea21d6c09f82ab1d8a07cc334819102f904fe3ad813325762dd46958aa703e6079a04cc13300264aec147831116ea34ac04281f30301019e09980672576054a033c1330a7604fc543806702ca18f43f180990a0104fe09f853b02660c440c3935685574cd41fb930082a704cc49094b500d60224188813f8a764cba044c133156a2a1c19e853b00ce0db42ae4035811200c41478035027e0406080813902a504fe09f8035051e0aa6304810e832306441a780df17c1054eb6e810104f604ec7d5413f806a02240188171005a004c09f813703e60cf42ae8085954e0b6c042413f851e0602080d6dd050e04dc79282651e4500d60448171005a0a3c009813325da04fc55a81f30a7657cc01a855328725c6424c8100806b05c4016828f0062022409f8133156a57cc29d801303e64bb431c85930b2254ec188875d115a50e401a8100827f4bb403f88d7067a197441280770ed2054a044c1710c7200c4a97801302660224976954d00e604b498e8129263e19742a980cd0c6e101c19d4089820600c40b8802d051e004c099853b25760264080835701120a1c06f8bab027e3252143cf0f1e220994789413fad6e21244b1959082030644080866717050406b4980df106a20ec42088d51046233c09f96b7170a13b4080865704e214c20c8cbf516fe2fec5f9842b2d7d05960998a8702ca2fd45f98c2d2d7d05961aa847f083a5afc5eb409982662494af98a8700ce064404c835508fe146c5eb409997ea146c5f9406786ae0d4c0ee808902ca309a018c0130266019c31a813300ce004cbb6806702660a3c04c803100ce004c099828f01324e54096802d27760b6c03783e50e6219da04cc03b2aa9019e0b8813300ce02620f3c1e720da41c4133907483cf079c835829d20e5079e132827320dd060e7c98f9704e63e2a011c0230152313c1ab8be08133079c0b8802d051e004c099809903e604e403f81330a7603f40c18f451e8609947a041f383e60d5c3b141e782e20a3c0998f190a7603e40f0c1e103ce0a9c13d826320d64c9c83741e7a0da0a841389075264e41c20f0d51312221a0c98d81e120ea0a3483841e184f6098c839418385b6147445d80f907ee34ba0becfa91f5a0a747d7402d82e219ec001802d02e2004c099944b24be1fa42a083dd00b204b414395f30f46213cabf947927721efc3c38532805b05c492f8171087211ec0b881e1005a0f8402c817108725974962879905520a3c00981331e9a14cc09d9675272a3f6a016c3e100b205c421c965d258a04cc0f382ab005a1e647a6853302764e847ed402d83ce0f8402c817108725974962828f02fa060c268865d005a213c42b93b91c0e028c29942ab87c201640b88439051e1ddc15484d10cba00b441295e10982213c372951907425dc2154c3e100b205c4b2e92c50f0e1fa42a080891ea10a6eb7f842f08061722144cf291e2a14ec31a424185720902046c0cb0119090615f873683f309040fc4229925a08a2143c1330a7603f40969770846f40e4146903c83f33d047a382671e8506465f483552be62f420c3d76d2ee1026629d80f880cf14ec434401382e20a242688171030e0cd4099967b04d2019c00985410175008e0998099069e0d5c5f2401382e2061c0098023155606d419a967b00ce1fec05a819f0ebe0b1c1ca8912821b04341aa834f18310436614834918a5008e1ef8058802708040b8865f036a59ec19a81332e6659e420382690146061c29d818f0b3a14a40e48191155601641618237004612143cc801302e604320c3c1710cbe0cd41008133030e0a3c14383df09a259e40da967b080e07e4134973301460642147c171051317fc2684287830e05c419a81330a760a1c3f48ab507ca13442199679036a59ec201978d04d24b0a143c1710a8213bc30e82f509a1061e0b884d10bfe4b7a064cf4502763f4a011c65f040217fcb3c81b52cf609a4b9983f70806101c01183df014606440fc845726f9028e31c85532bc2028c31b4023acf2101c201967b036a17fc32f9761155607f401180c9016a033c95881870afa152a0cdc19b05890966087804b0c990906120912904e244da120c28d05424492046c51109f1017602e824105860232120c027011a016452580be811b023413d875f23ad017636d805d2802128404682a70ebe474a02ec05d058602363af8f7280bb09fc15c875f054e009c86e91d3234a544c26587550eb6) (ReplayFast.packedGroup 6 0x12544ac4085803a1514003853f01ce029caf18085006e03a400f8955124625e42738958810b052c0a6808481d303a43df40a78eae1d7405340e98eb61d54053d2d9067a0524192408982224c2c0e840378a8a000400e803701ce02244bc867d12b10226073854501121c7433e89008113151429f82e7011213b432b95e5003a1514033853f02020094173808911962534ae9870f0ec256d407483e5043a4c2c05340e9803a019c72194db02da1bfa01bc5450002001c29f82e7011200740338037004a04c421580e9020203bc484819b09da0974ac8895d12be232c4a687fd2b5e574ca3987b913ea1c3c3bb85d5030a042a077c06701de4c2c0e884cb041103a6491898109da195c3a195a911b20694081967b131100de2a280010a7e0b9c044801d006e248c4bc8279130100de2a28001000e007429f806701d2066c077930b006e074435c97da81df019c088875b0eaa03bc9979513062103be07881f306960462074c545003a14fc03380e9261655ec08840e98002019c01b81d1265e094c3aa86ff0db603c40f98119069619f450d40a78262025a04fd32f01b5007600e87570ea2151429f809f000210bc0ab94970245027e2a2801d0ea2027c518853f003e1d543ab8739014e001c4e3827f05ce04cc88891532ad60d844d58877048a4cb411f90ec814f260c20e86230be60354b6788fe813f151404f802504160aa4057801d0eaa027c033853f05924cbc3ab84d10bfa059204fc067261602bc00e87550eae1d442a2853f09a2027c2fe80db265e0c4407780e9122206c442785ce813f001c371930b015e095c04f93eb0e961a1416f87950bd203ea04fc09f05520092032c0a704ce44048968065206d029e8a6903d220e0196191852d121100760538065003a0b9c0338545023e029c0328545000e1fac00e853f00ce0ec40c6824900ce4cbc48887750599047e00387eb04fe04cc378911122b644fc7a8828d136e1c848a941198e3a1d0c48340a78a8a019400387eb0a7e007403380af029a029c5188887090e44cc3f586f1227e0b0c0a240fb946a06b204bd1ff027647e2032c5450a7e000400f801d012e0f6c00380fb033601940338119092a1e8c307835d23c24944191907a823310bca4b875f0eba1514000853f00ce052c0a4811906224cbc12380db022f045c30740fb8a7e1514000801f01ce019204bc09701821d743af96cf029a13c204bc53f0a8a000400f92c90876019200ec545000e019c985809701f60074b0e82cb09960cf4388819a8237241c38e89c304f2273203cc711081e241a00ec2bd076203ec033930b0a8a00742199305048a1d6c26597192a0a0c4471f8d1d290e03544ef8766803b0af40338545000e14fc1f38079003a066a03cc0252616001c16d92d9067a235c08d811f05520fdc1d080790bfa22ec1938596803b1514033806301f6025c98580070a7e0c6410484cb0742250c393876105921a3c34681cd048e00742be8661062e191438d401d887e007417442bd812e151429f8001085e525c1ed812380ca007a07dc0970a7e019c2a2814b029a03ec217887d018103eea1c80af003e1b84053930b000e08240cd92b108060b7422e88ae812f1514003875d012e05341888325057a4b243f5409780ce4c2c3af930505960b24123809700ce4c2c2a280070a7e0004356801f004a066c0918711089a053c07480fb022e1aaa091c545004a14fc000801f085e019c0a480731286048c3ae949701f5048e217831302460b7408b801c812f151404b42bf815227cc38a898e856b251405489388567243405489f4847f1a9c11f41a38272487c0d18f9285631e044a242a985525ab44f742a9946626ac95b89ae851f18e430185870aea1614bd34287a4be00aa10cc27b04e6099479e91071afa44020efc1df0e65083631c80b919f617e441541f585760cea0f9d229247a09c47ce415b8a060bf40ad41e7804e0e220d6c1ad1f3d077678f905504e2415a0d6d22b04e248fa01cc03908f904e609c827b054e48520d1c271246905ee2c595c280bb01740bd9000832319c42d5415b82b63092019c0330b1a05e63418179002a4c6a0c6cf51226609c489f418783023e3c7c1829d1f2906060c0921904c648820c0c2a1054e490a0bec6bd031a1b4485841798d0a120427c41719e8a09cc7a141539e8e054c7a24165a26645241538f50828b099c8a94143a64e068c98d413f92f2248c3bf8980827709c47bd412f93ee02a44e14129942e031450e410bab6a165a080c7570eaa0744976811081eb1c74276956281e3474c8eb82711ee5033600f853b019a288c4d289050ca258bc4b0886f01e228641688743147a0cb4512898d087649e44b389b281e32694b1789631092257c973801f0286289451b8219021200ac29c81a5052233ba066c01f019a268c321846a819b292c2178905003e00ac0668201087603c493c898d089e1cc407a88e714320b3c085834d1cb903c64d294d51365033601595111449031e18a827b0289026607e8fca811308344e140678a86150403e406581f60092011d7470359004e0b8854100260fac011403589961d5419e4023804600d40098065003e021c79f4065806a008c00981330a7607d407880c6806b004c097403183fe0aa2011c133017e004e04c8013051e05c4016803100ce00d4099853b0112))) (q (ReplayFast.packedGroup 6 0x27c2032c545006e03140124057806e151429f80010422009402b80212c2a252c35d96510241015e4bb8024808723d44cd848b120100de2a2853f006e039c4ea8043137a594435d4043800e4b3450a40378a8a14fc5068001121a55444b0886f12ba25343a18007142a265421480572e920cb44ea88552dbe24e200ec5450a7e000400e8025006e26544fe8a0d0cae10a403289fd000e039c4ea8535003e594403589bc806f00042a28025006e039c021899712ee2402021c03701ce151401280010a7e00740038043131e266c32b8535003e59444df806b946a0ee41b281772bd5010e01b80e70a8a00949a69617010900de03380010a7e1514012801d008600dc50e82b3013d00de01b84ed2aa21d0c4ae88d91196040cab18495014d00de4938037132d010e2a28025000214fc010934d129649f4b09804280cb20a448640378152027a010c995132e266c13c8a1c803b151429f800100ce0094010871d003a264a010c067000214fc2a2802500ca007c01b8021008a0eec03c80a5132a263c4cd80a901ce01ac05340a586a21114451894d269a28344ea837b044d01e62a2865b00ce14fc0008065003e00dc0128021008a01e41a8849680f3151400080251416263a032c545000204cc03280e7004a011403c820506fa266a03cc54500ca039c0008025008a01e429f8067010a0df400ec9c3025e0072042c5450a7e019c09a89d50152007203cc71d06fa2402032c545000204cc012853f00ce01e403282050ba2265a032c065269a02a40524079921a26544e18a0d068e0ef41bd40378a8a14fc0008067006e009403c8085014e0194057890c80cb1c5403240a7932e263c50e80a713e102160008545004a14fc03382b3010a02be4f289fd141a029e3a18216810b137c054857f131d01e62a28001000e0094022853f00ce021403c82bf01521f14052d2cf01ed027e072850c810b01ac03cc045121a26544e184a3141901ae0328715132e2874276874311b2040c089967b1335019602287c51296254c93e88cf0a0a18543ee401d803a4d32029d30b013d00de0578545000e14fc03387eb006e4c2c01a82cb05920f7c9978799146a496491582a11f3d00de2a280070fd602bc29f8067006e4d140c640378a8a019c00380af0fd60634057853f00ce08f499795370ec20b24a52814e805f060c7c9934502710086158897b12460ad449c8da9003b13b438a96088003000401b806a800301ac032800100ce0084985801d0a8a14fc0a5814d005e01e499794d100a6536c07087570f5e029c9024053829a0084032814b00f25344033853f265e01ac0528545003a014c387875d0e560c24af68155010a0092053d1f904ce47fa042c42b005e4c2c08781f107361ddc3e38085224644441519152810b585c4bc406b80ca0084033806b029605340ac8079ae420aaa035c0010a8a14fc00f806700424c2c00e806b086601e40fc932f010625644c1898480f3007403583f700ca0b6c01087550dba4e02035c0010a8a14fc00f806505b6019c010930b04be007445d81f90dda1d6c960968924ea035411c8025145a3734082883b0116219415640658042007403c806b09fe447c0a5854500ce014c98580851016056403290e3094a04fa042c54500ce14fc00e802100a601e4be5868300d613fc88f814b261600bc052848700ca04fc88a9103054644da03cc5450a7e0074010800100a601e4a91814f01aa00dc00f811b027e0f4c4ef40798a8a019c29f801d00a601e49978037003e04fc041c08b1e723d1c14c8f3c80f3019c010930b03f1014e03380212616007429f80e72af609d413b8ec500161a0c013c48703f10006010801d00f2009c2a2853f0002048a013c53f0a8a000400f806700424c2c00e8025004e1d5c029807981ce1372029c42f2d3625e448082952b221d0c4ae92d31435009e21795e3092655ec7628403117607e2010c53f0a8a0214013814b029a0084000842f003e014c041949709260c943a8871100f1020e2a280270042014c29f8001003e052c042801d00ce1d5c3ae813d27b651bc34c8079ad36286a029c021085e1514013814d0296021400e8007010611543ab8699033500862a280270296021400e8007014e008401787af0fd6066c8e588d320d10086013801d014e1514076814b010a00941f190ff00a643c481a831f0042293a029c0a7003a14fc00f8027029a052c042854500ce01e401f93db00a6087a03cc3110ea21d7403c40a7804e052c00e8067014e03a40e380bd2a2e100c944821f0cc24cc205ec0e90a8a029c013814d11ee052c042801d0a7e019c24393db017a087c03683250ea21d6c3ae8065227d03a62a28027003a001c01781310de1029e0138085003a1514003853f014e00bc08d813f07761bc2053c545010a007429f801f023604fc1e9841d088e228493e84e30085009e053802704c2019c29f80a7006e007c0458f670ebe09747b140278a8a0214003819b0a8a021448480a700ce14fc01b801f011610cc074825d004e0f6433f80ef14360804a4b843b0eba1d7c09e88e71f1a0b7408b40ef8cb206640ea40e98a8a001c05380670a7e00dc00f808b0fd63d4201bc5450002001c3f58036814f14fc2a2801d1272248c276800712aa02144c080670e86195caa888d912c2040c08987ff12f214bc0d283771312) (q (ReplayFast.packedGroup 6 0xa7485e413da17209cc85a413b8aa6047a09cca05006d04d606d857a81a304942a981e501a100860c8802082634bcc010401d803a0082030c061004104be14780208253067c0104125ad820082091c1f700410486291802081a3034401040d381a6008208fd48d0041028e0518020823b08c401040b18162008208dc1ed004103ce07980208233168401041178af20082089c5bf004104465ee802082171494010410988f60082083c5290041041649a8020820726c40104101904a008207dc55d004103debea802081eb34cc01040f19b1e0082077cd87004103b6af9802081d745a401040e9aafe0082073d45b0041039692f802081bb089401040db8cba0082062c66b004102f62fc8020815f180c01040a78bfe0082052c6390041027e3f180208137197c01040998fd20082048c53b0041022633a8020810b19cc010407d8cde008203cc63b004101c603891cd05423db2038c263053a3daa037c6db26160e8419e40138026010c072803680d7008431484130c6618bc31080650cea019c0c84065849a008202dc4e901b5008e0f2802280af204c36886671625014690e923104ce491a026c263054e4892022c2af1f2500ae01280450056497c1ee83b10a821fa4015804d03261e8c14892550ede592a026c02b1ae655fc54680510249011601587e90856007c0128045078a53dc026957f02490136015843b2afe124c4584045803e010c0c986530f4600ac3f4822d034200dc86c8bdd0381010e0218a930cb601344bf8045160e1f744ae8963106e253442495ad2d36380c02d8242808b013456c804515ce00ac3f388fb1602010c549865b2c26257c4b192e71092169c0c984c526a6007a026c043152601344b78ae6809b010c0128a928087010c56c804d003e0edc1b2804515ce05bc01589d92ee62c1a021c04515ce00ac216804d003e2764583842b1b1e5f54037819504062c0402186390b3a1d340e187770aae05fcbcb8595039e1662026c04515ce013456c83dd050d0136015804515ce35cc0c989d929aa2c1a022c41d04b62bfa01bc0371572107412d8abe801300240c9802b008a55fc5604045806e2ae402284cd158d011601b8ab90012064c0228ac1009a25a4538404d805618f4aeb4045aafe00aa01bc045158e00dc218965b005501160048193008a2b0402684c3151101460bb9606809b00ac6b997d502be29c2022c02b0012010e0ec8192806f10ec02140098056002455c8037156e1674021948300a1010e0128a8880130024563865306ed00260218ab7086a1eec2ce802b077e06ac54482010cbe1e8cb17895f111e4b9c0228999087a29c42678223032a0eb43278363158210546a38605001201c2022c441005610744cc976514e22ad43f181a880870d6c01bc0370846010c3a68ac6808700ac4ec864b151100de01587770f060544563402d81be037461b4025804214ec35d80210a76000492f867b00b2009401b802d008a2aa4032802124be19ec02c8025005a011429d80010fd200dc1ee819d00ce1d6c8688d870c0e010c02b87831f3e47b414b9198808b040c06a9770805b008429d802500021fa401b925f0cf601641ee8067008a1d6ca0e8d870c0e0134016836d03de3dc2026c19d0086015c3c1804d268e41fa022c001004214ec01280370cf6019c0228aa900cb019c010853b0fd2497c33d80590111015e58380e5158d011692f867b00b200b41b681ef04ba3dba01bc02501aa008492f867b00b20f7400087e90a76084403395f308f610bcaf18065080622ec096830d294e00dc24c8045005a21ec78f82a120a900de010867b24be1fa4af183dd004a0354217847b08060c34a5383250ea20844000812d00ca016429d8067006e02243888aa0804b008492f867b00b20f7400087e90a76019c01280572be60194044804480cb1d6c14d4057804a008492f867b00b20f7400087e90a7608442ae80fd0122015c0358065008601e47868f031e120a0414c8f0b268e0a2203cc07921ba3e9c142829f268e400a03cc2a505160a5c7f08fa5268e3fb2035c0fd24be0f741088adb15b22adc32c822d15c6019693b84c5025a1e8c7d9405780421fa492f867b000214ec07e80591e2e008492f867b00021fa429d80fd07ba15740488fcb004a3f647e38323052e2a845519277008501165518043a59a2aca012c021000214ec0168025013200de084810724be0f743f482112be6578c10792cd18910096010925f005a19ec02c80010fd214ec1088067004a11ec21795e3080622ec096905503ba3c7c7d382a101f24ca482d4025804200b400087e90a7603f48034021800201f200ec0690419001e384937901d500062a28025000e151400080670a7e007401b8043004204cc1028a1d132e011402b801f24d60de202bc995132e13b408e89f10ca206941df83a70a6214bc1919764800f151401b80430a7e001c38e89c30136241a003c0430a8a001c29f800100ae04a448640578a8a14fc46e84a71419010e2a280370002009407380070a7e010c02b899508be270a02bc545004a000429f8007006e039c0218057269a117c4a988cf01e9015e00380e7008604cc33e82048087010c4ea40378a8a001c000803700ae0194073804280cb015c01b85450002019c03289971336287427695510cae1d0c4b088d90ffe040c2978495034a) (ReplayFast.packedGroup 6 0x4d1405e903a808306fc01cc0bd007100b606f80d5014e008c048801f00ce0004043809f017e0104243888702ea00b40638d1481bf029c000812d01be008c048801f00ce00040728fa301f22014b6497b50d0a02340a5805903c2064c1498f2681cb0244033802300021fdc7d140df800204b40118091003e019c0438fa30fee3c62053c0a7000204b4048806700463e8c81c90370fee09c478c40a7800204b404880df000204b4033809f014e042c81b40df8086019c81b850302161d6c81f40c78122000406381750086009446f88f3068e09e455f40a78046000403380bf01221fdc096875b0ebe0b0418880a71f6a031e048800102ea037c0f1802503bd029e188809100023e9c82a905d21ba05d4012815a813f019c0118091003e021c000812d1e31020666a8cd70122019c019931b263a4ca4791868d1e52023414e80f51e4d01de06d86fc80bb03f416d86810ade1722011c4d10122019c011805d00df120c427800280c3010c01b87150cfa08ea02ec0e90aa602940118067014e000404f80990eba0174021857d00de2a7454a842b09da20bc030959080df044c33e861680c3257401b88cb2b69017603380630046029c06d80a510be00cc092810500af213c26d82fe8047008c0338057014e0132011c057014e019c011405780ee019c053875f00ba503c094811b036a07940f486d90f42039406d8107281e046c35a80010ee2020402b405d814e019c3af81a3014e019c000875f0eaa1d6c04880772616132c994950500de03e4091806103fa22d4bbc83dd07be0c4455a805c80ef029c05285530b22019c06d80770f2e081a03bc0a700ce036c063810700ed031e09d8001024a20cc02d4077814e04ec0c280a50aa61644193806701b6128498d80c7002a06dc03b809110ae4ee4290858a822b0db4554405780ae457a07dc09102ea03ea084c229026103fe0e5828d0e45033615d89710679031e06380cd1d960a9c74f40cd84c60a8474d40c799fa33e414e8cf0815f3f2405d40a9800602a427a80af000202fc05e917f1b2a07e2061c0851ea102a60428009812213d405e80a9019a161c0578001017e030c004843b07d207040474009818602bc99780c50b0e02a427a80bd019a15d42c28001017e0294084845501fa0ff42d580ad140a002404381b3278e0672061c0af265e02a42c385852f36124a054c4f501860fac05440c380ca03147078d08815313d400f812f07d902061cd839d086635fa015c02b1539006e7a4801b010244e413d9142813b031c01b4081810a455a03cc07d018a18dc0a58abb0d0e120a03ac07d018a1214241800d0d0e1a1455d84f90b55006e00d846d00ea061c0428f9b0542021492b40758ebe01d409986db07424c9c04e809101f101d600d80012e3203a436d83a1261602443aa8043006a02a43888ace8037024400d80751bfe44ac019c5a501b600cc079800d00164c6c3de8683090615ec08c40759dba3a9435b80fe803737fc00d8f831a0601d47cc808100f24552040c6c10466121c006800b0b4a1ef409a407980f2143c0bd407582aa1eac7c7401b829e006c03a85a51bfe054203ac1531bfe16ec0a895151035006e0a7826302a6021c040801b0186036c7678dff012201d4019c0332695030e4a791b31ebe16944a1947721aa147483b924d20460ca4061811482a7054cae1915482a7098c0a98ecf1bfe036c0ab80a50aa618dc2878179090e003400587bc82af157c7678dff00f2143c2c5915482a737fc0a8815282ab36548aa4153803e13d405384d682a301f4062850f029616ac2d6931d093a005cbbe414f8dda06040429226815b02b4494414d814a01e4a9b4115832e08ac2b1881f033204520a5c0a5018a15d42d54149a2060864882414583d616c40b09330827f4c2c25082c8823f121405d410ba072099c81e40e383b609ec0eb81d304c647f485e8db721a5016606d80a50aa616aa002c0c500fa003400584f9000a16aa026c15300b20a841319126808b0114026924b0542487a068c6310c5e034205dd13f0176099c1468f8481a315dc4a340bb9f2e09c491240b58aae1832056c00d2cdd02ae10080e7044601cc4a1843d28a6547202cc05902a501c603891cf23b20a9c7b740a18faa017a04ac15300b2098c150810a80b34504153912880ab05c4131828d226900e606d80a51055008e011848d021d008e0488039004602d405580a7090e121412880d0807b40dc81d829d207900e601180b5007255bc00140398072008c05a80a7021d00e63af940f227d008e01c80228077015404a841080730514053806900da028409f810e8047051402c80a7039202ec056803d03f6008c01c90ab215242b4a07829d215d00e62ce80390dda047c2e391f70bee445a01cc0390b8e445201cd119281e1d7c08d4023814e016405d803d03f6008c2e38002804700fc871803d212a029c0008145004600ec0a48609224a1ac487a91351fa20a0c2b380e3155a214c06f88b70071052602c80ad014e096208fd1f123f647f42fb90aa8177000403380ba8047036c0538001014a154c40c881d023e008c05d414581b6029c0008145103252d20a2c1490002051402c9114829308d40008145226e1ec411a80a700020514020922f09b24a643d69230828b010403684c7017504fe2e786d901b60eba09ec13d04ca)))) (q (q (ReplayFast.packedGroup 6 0x2ea012c00100ce0244003800b010a005c00d80230ec259bc00680150172030a00dc0010016008c00380eb024e100c06e809b04420244033875b01861fdc9e6935f29ca095401b884b017d005e01180cf0dae1ba4b3786950d0a1a343b086ff002e08bc3d08fa0802f1b5c38586e9087a08540fa82b9024e3dea005c00701360244033800101320304078843b08aa0fec1ff800b002e003c06786d70dd23b9cb3786850d1a598c3b082b90dfd005e021843b013211541ff83fb0926044407e96b901e2030404d82010046007c04480b10c3a029408b8019002e09a40b5801b017e034c16188eb162604f4028401b9e623c140ff8a56802f010c00f97d1090a3c140188a568017001c21d809908aa0ffc1fd809b1dda024400080f101ee0304011806700161d54a8293432cc604ac1178269019e51ec06c800f800e10ec07b809b0402008c03e85b71215002e003843b013211541ff83fb09260244000811101e203dc060820100ce008c005807d1f92003c0fc80bf045e0adc01482150b6d003e003843b013211541ff80f101ee0804048806700f202b43748760801703f404d8201003e0224058861d014a045c005800902e607fc0648f6c801708bc069816b021d002678a8f1319a609cc14e8f1100663c3a003c007001210e401280990046024400f80670002578c93b959d01fa05d407d802b07f6021c19f89711e2d00260058009005a003c02d875f00ce0024016800b0346003e0058009005a001c033804d00ce4c2c01a400b8022002c000802300fa0314032800f001200b4003809100ce1834135871b03165db4024801703f21d543ad8046802f008c033860d010a019470780f480170004011800b001e002401680070122019c98f801104d6005c0fc87bd001a5ef200bc0010095004604280e909a1002e042800f000e019c0118017001600440c580e911ad00460428009005a019c0c6400f801200b400380230122007c0338011010a031403e803d001e051c2d5801b002a4d240c6930b00e60cf200dc011018a00f4033807d005a008c048801f001e051c2d5808f000e000498f801b263623f41f5401b80020044062803d00ce01f401680230122007c00781470b564c7c047801b0012001c0fc804b8eaa1d6c19e859b008d003e01e8001002201f4062800f001200b4003809100ce3f240fc87550eb60d0cbc785ab263e0cf470e940b008f5dc40708138807b008c0088009005a001c033803d0c1a15649c180070c5a004403286310046019c0168009007a183407a85af0ab207e43ad80470122007c1f5808e808f058c023403d8c5a01f403280670152155401e81f90eb61be4023c6fb007501062ad80b4807b18c4316951d11ad006e0008011010a003c004802d000e0244033939b01fa01fc0fc87550eb6090402e40118022008c000801b26e20e6200dc011000e00b4004801b06860244033833d00fe071402d401b80ce1d543a4858f00b50046016809100bd003e01193d3005a008c048801f011e0004bb6800b001200b4003809100ce008c1f583e70496013c03f80fd03f21d6c7274009805a024403380090e1e4d5c11e8011001a003cb37814a80130004011806701224cbc0168007003e006c004803d090a121c052868509a2036c079806301060d040c48e4f01fa045450281b3153d00f601680230002006c004806701224cbc00f800b0096011c007808500fa02a46ce84830a021a0c98d803d00ea03fc7a8403d88160ff40d38e07073e2c4a007c04b0016003c0118091037a017a004c09100ce008c3af9345042651ec00480e90141006e000806701224cbc016801b2a2651ec1888a052eda5dc401b401b800e019c000802d0036008c048932f003e09bc16682c9027e09b4bc78041010a3674a8a83e70ec25e6c19b803c808301548a080e31e8d00f63ab80070002008c016809107ce02cc08480fd01f65dc4030402d804602440338001007a01040168085000e008c000806712e21b840d740418046000403380bf000e1d54066403d80821342016c4d1000e008c0008067017e25c437088fd005a02e40078076805b019c000802301b602fc37088fd00d20eba003c091000200b401e804300da0094003808100022b2413c8ae8810300042d98368800f010c011801f01da001c264803680db00f4000806d151e10740118091152a2a2c0a0801e80db0004048803d005600040488043152a13b407680ef02ea2524bd2403d80ce008c048801f010e00b4000806d007a02040428f51005a0004011809100ce01b401e8081010a1fdc7ef802d0002019c036803d0102021409b91108103019c0118091003e021c0008f450fee3f4c09b8148807b000403380230122007c016806d010e00f47a287f71fa604dc882406d8046079a01ec02300ce024400f8087010a3d44032809100ce008c00087f70d8a50e4036952f001a027a016c001025a008c048801f00ce00b404080871aae355478c80330d8a50e4036940f001a00f404fc7bd01e902060168001025a024403380231aae35540199037013e3e8c07c87f726520204150903c813f019c6aa80911aae00cc81b80010086140c81f875d208d00b606f802d013e0244000802502ea03b4015409f805a029c000812d004602440339039013e064c0d28ae90122008c2ed409fa072010478c823704f6) (q (ReplayFast.packedGroup 5 0x244002809b020e17040dd942d26361a34004800b8dae008402c81428013006c033800703764c6c34685c1040202440358033002a001404d81070016008c00080eb080600940528039027603a402c810100e21d74046832715e6002418997a1059a004a012c00701d61004033931b04020244035803326160054002809b020e002c01180012f0a013405f86c5118610141f3401b802a00140488067003601bc00ec007013608040488067014a016408295e10c66015a00dc067021d005600280070136041c00580230122007c03380010eaa1d6c3af80890c3a0294268800d0242046c0dd81b90db21ad442787a10dfe1dc400d821b003a02dc017818f02d20b0ca09882d03ea5e1c00a401d845e00ba00dc09b0112029400f80dd005e1fdc05c803f0586504c4168405002b281413e81672121003600380672a0a132c0734005800e026c100809100ce008c000806500fa00142d5800d003608840a28fc900f24e0c054801d0eaa1d6c00a401d80ce07e200dc07d000e026c0338201000a16ac04280650016008c0008017003600743a88025045e09a449480272a3a02ea013c01d0002002c002801700fa001c04d8067040216ac00d8751004a09a44948023045e02144a180ba804b001c011806700fa026c10085ab008201949c480d70b6e070a00ec00b00fa001c04d8067040200142d5801b002e008c0068041010a01943b0801d01ae024c05b83370b6e0344127401d80ce02140058005002e1d84aa6802300fa001c04d82010b560244000822f04d2047c2ba80ba8037008c033800d0082001c04d8091003e000405f801a802f008c033807d000e026c10085ab001a01040328091003e00043aa875b002e005400dc0a92706035c1f582690316023a00ac023001a026c37c86fb002a226438682e50e4900362ac800c802b026c10080230029005e04d8201004602fc11786f90df6005606b803b0b6e00362aa860c800b0214003809100ce008c0008005019e1b5c374966f0d0a1a3438587610dfe030c117843d03e9001600b862d0016001c04d809100020884075810301ba1004201800d0eb60014bb880fd01965402002c08500fa1d6c97881950baa001c04d80230122007c0338001017e1fdc9e6935f10665394425801d000a0e5c4959529021a09f4232817c801b019c003809b04423f240428091000200543b080ad2cde07e4006935e802b001c033809b04423f24081862d00fa0804048802300025a2c68693490e96001400a86830172009a00bc62d00fa021400580070136080404880670046000400b822102063f2400d80252d1634349a4874b000a005434180b9090e) (ReplayFast.packedGroup 4 0x1f4035800500f6001c100951d03f10036003809101d600444288009000e021400680670136088c7e4806b0122001403d8201001d004600680670012001c04d82231f9203ac042806b0122001403d82010ec21ba4007c079017500360338009000e026c1118fc91dda03ac00580850046024400f800500f600043aa80170dae033c342868d0e1604ac37f833b05720f140069345012d0036008800880170024042806b000e024400080c101ee03c421d800f08aa1ba436b80cf07f61c1c08e87612686598a004c00100ce02440038005001201ac011801f010e01ec005800d0eba004c02d932f09a2007440287890139004e00080670122001c002806b0012002c006807b040200cc04a400d813601ec0448045014a008c00f808704024cbc019814d0f125e7404e400b80ce02440038005013601ec3af800d011202949a281a28013001c04d810700d6019c0118091003e001404382010002002404480b1022e02943cc80191165002603380230122007c0028087011601ec00080990ebe0f9c0048aa513062a8a004c2cd00a60b2a002c4d1000a001c04d810704020244033801b002617040dd942d00124c6c06e868d0015004e03580070136080404880670046000407380d70fe615841178269014617340ae805e8013006c03380070402))) (q (ReplayFast.packedGroup 2 0x6349a2947b017a33ea000c007001a10f40088009010a00040488067000a01ec0738269000651ec0c64003800e003421e8009010a000c3d19457017a003c3b04011801201f403580070136019c0008fc90155003e3ad8007001202140488067000a01ec04d823d001e21440578220801f002401180670c1a) (q (ReplayFast.packedGroup 1 0x1ec00180bb00060004003800d00160024002807b040202440338023265e3674a8a80752f36256c054400380020024011809100ce0014008808500f6) (ReplayFast.packedGroup 0 0x2200240428067000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38322 : (runProg 6 (evenMask 217) (s38322,get4 s38322 0) p38322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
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
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h27 h46 h60 h63 h64 h78 h80 h88 h91 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u63 (R u60 (R u27 Z3006 27) 60) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38322 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3337,(R Z6975 u88 88),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4383,Z7712,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1489 93),Z5376,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2277,(R (R Z6332 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z150,Z3564,(R (R Z7173 u16 16) u80 80),Z150⟩,⟨Z990,Z4745,Z990,Z990⟩,⟨Z1755,(R Z5627 u103 103),Z1755,Z1755⟩,⟨(R u49 Z2505 49),Z6498,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3758,(R (R (R Z7424 u16 16) u80 80) u88 88),(R Z299 u78 78)⟩,⟨Z1117,Z4869,Z1117,Z1117⟩,⟨Z1934,Z6010,Z1934,Z1934⟩,⟨(R u49 Z2682 49),(R (R Z6712 u59 59) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z499,Z4015,Z7517,Z499⟩,⟨Z1329,Z5198,Z1329,Z1329⟩,⟨Z2174,Z6172,Z2174,Z2174⟩,⟨(R u60 Z2958 60),Z6842,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,Z7016,(R u65 Z32 65)⟩,⟨(R Z772 u80 80),Z4533,Z7754,(R Z772 u80 80)⟩,⟨(R u29 Z1505 29),Z5438,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2316 109),Z6366,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z176,Z3614,(R (R (R Z7201 u16 16) u64 64) u80 80),Z176⟩,⟨Z1006,Z4785,Z1006,Z1006⟩,⟨(R Z1814 u103 103),Z5736,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2523 49),Z6548,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z334,Z3800,(R (R (R Z7442 u16 16) u59 59) u80 80),Z334⟩,⟨Z1155,Z4928,Z1155,Z1155⟩,⟨Z1969,Z6050,Z1969,Z1969⟩,⟨(R u120 Z2762 120),Z6737,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u27 Z522 27),Z4083,(R Z7575 u88 88),(R u27 Z522 27)⟩,⟨Z1359,Z5237,Z1359,Z1359⟩,⟨Z2204,Z6210,Z2204,Z2204⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z6883 u59 59) u64 64),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R (R Z7078 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z906,(R Z4592 u103 103),(R (R Z7796 u59 59) u64 64),Z906⟩,⟨Z1606,(R Z5483 u103 103),Z1606,Z1606⟩,⟨(R u109 Z2361 109),Z6416,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z193,Z3649,(R (R Z7294 u16 16) u80 80),Z193⟩,⟨Z1031,Z4806,Z1031,Z1031⟩,⟨(R u104 Z1845 104),Z5802,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2556 113),Z6588,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3860,(R (R Z7468 u16 16) u80 80),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1199 u88 88),(R Z4971 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6088,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u63 Z2805 63),(R (R Z6783 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z561 u91 91),Z4219,(R Z7633 u88 88),(R Z561 u91 91)⟩,⟨(R u27 Z1421 27),(R Z5285 u103 103),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨Z2230,Z6254,Z2230,Z2230⟩,⟨Z3158,(R Z6916 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3506,(R (R Z7117 u64 64) u88 88),(R u1 Z102 1)⟩,⟨(R u27 Z941 27),Z4675,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5560 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2421 109),(R Z6458 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z263,Z3708,(R (R Z7401 u16 16) u80 80),Z263⟩,⟨(R u93 Z1082 93),Z4833,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1861 104),(R (R Z5972 u16 16) u80 80),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2613 113),Z6660,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3884,(R (R (R (R Z7488 u16 16) u59 59) u64 64) u80 80),(R u65 Z447 65)⟩,⟨(R Z1227 u56 56),Z5014,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2145,Z6128,Z2145,Z2145⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6811,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z590 u16 16),Z4316,(R (R Z7671 u59 59) u88 88),(R Z590 u16 16)⟩,⟨Z1456,Z5331,Z1456,Z1456⟩,⟨Z2249,(R (R Z6296 u16 16) u80 80),Z2249,Z2249⟩,⟨(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),Z6946,(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,Z6987,(R u1 Z18 1)⟩,⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4403,(R Z7730 u59 59),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1493 93),(R Z5392 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2289 u124 124),(R (R Z6340 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z160,Z3570,Z7182,Z160⟩,⟨Z994,Z4769,Z994,Z994⟩,⟨Z1762,Z5708,Z1762,Z1762⟩,⟨(R u113 Z2509 113),Z6512,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z309,Z3762,(R (R (R Z7429 u16 16) u80 80) u88 88),Z309⟩,⟨Z1139,(R Z4877 u103 103),Z1139,Z1139⟩,⟨(R (R Z1948 u40 40) u46 46),Z6020,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u113 Z2719 113),Z6717,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4023,Z7534,(R Z506 u78 78)⟩,⟨Z1337,Z5203,Z1337,Z1337⟩,⟨Z2178,Z6180,Z2178,Z2178⟩,⟨Z2965,Z6850,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3413,(R Z7026 u64 64),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4555,(R Z7765 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1509 29),Z5457,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2320 109),Z6378,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z180,Z3618,Z7238,Z180⟩,⟨Z1010,Z4790,Z1010,Z1010⟩,⟨Z1820,Z5759,Z1820,Z1820⟩,⟨(R u49 Z2528 49),Z6556,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3816,(R (R Z7447 u16 16) u80 80),(R Z348 u103 103)⟩,⟨Z1167,Z4939,Z1167,Z1167⟩,⟨Z1994,Z6060,Z1994,Z1994⟩,⟨(R u120 Z2771 120),Z6742,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u27 Z529 27),(R Z4092 u103 103),(R Z7586 u59 59),(R u27 Z529 27)⟩,⟨(R u27 Z1374 27),Z5258,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2214 u59 59),Z6218,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R (R Z3051 u91 91) u127 127),Z6891,(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,Z7082,(R u65 Z69 65)⟩,⟨Z922,Z4600,(R Z7821 u59 59),Z922⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z5513 u103 103),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨(R u45 Z2383 45),Z6428,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3671,(R (R Z7300 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R Z1038 u88 88),Z4815,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z1849 104),(R Z5830 u103 103),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2575,(R Z6600 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u104 Z383 104),Z3868,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u104 Z383 104)⟩,⟨Z1204,Z4980,Z1204,Z1204⟩,⟨Z2083,(R Z6096 u59 59),Z2083,Z2083⟩,⟨(R u120 Z2820 120),(R (R Z6788 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z565,Z4231,(R (R Z7641 u59 59) u88 88),Z565⟩,⟨Z1425,Z5296,Z1425,Z1425⟩,⟨Z2236,Z6266,Z2236,Z2236⟩,⟨Z3195,(R (R Z6933 u16 16) u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3528,(R Z7127 u64 64),(R u65 Z116 65)⟩,⟨(R u27 Z954 27),Z4702,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5572,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R Z6470 u88 88),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩⟩,⟨⟨Z276,Z3716,(R (R Z7407 u16 16) u80 80),Z276⟩,⟨Z1096,(R Z4851 u103 103),Z1096,Z1096⟩,⟨Z1868,Z5980,Z1868,Z1868⟩,⟨(R u113 Z2617 113),(R Z6668 u59 59),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u14 Z460 14),Z3938,Z7495,(R u14 Z460 14)⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5022,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨Z2152,Z6136,Z2152,Z2152⟩,⟨(R u113 Z2921 113),(R Z6818 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z599,Z4333,(R Z7678 u88 88),Z599⟩,⟨(R (R Z1463 u91 91) u124 124),Z5341,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u60 Z2254 60),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u120 Z3310 120),Z6950,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3366,Z6994,(R u65 Z22 65)⟩,⟨Z724,Z4436,Z7737,Z724⟩,⟨(R u93 Z1497 93),Z5410,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2294 u124 124),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z164,Z3577,(R (R Z7191 u16 16) u80 80),Z164⟩,⟨Z998,Z4774,Z998,Z998⟩,⟨Z1772,Z5712,Z1772,Z1772⟩,⟨(R u113 Z2513 113),Z6524,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z319,Z3769,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z319⟩,⟨(R Z1144 u88 88),Z4884,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1954 104),Z6034,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2742,Z6722,Z2742,Z2742⟩⟩,⟨⟨(R Z510 u78 78),Z4029,(R Z7551 u64 64),(R Z510 u78 78)⟩,⟨Z1348,Z5215,Z1348,Z1348⟩,⟨Z2183,(R Z6188 u88 88),Z2183,Z2183⟩,⟨Z2990,Z6865,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3434,(R (R Z7069 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4563,Z7779,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1530 93),(R Z5465 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2324 109),Z6392,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z185,Z3633,Z7245,Z185⟩,⟨Z1017,Z4794,Z1017,Z1017⟩,⟨Z1827,Z5768,Z1827,Z1827⟩,⟨(R u49 Z2532 49),(R Z6568 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3821,(R (R (R Z7451 u16 16) u59 59) u80 80),(R Z352 u103 103)⟩,⟨(R Z1173 u31 31),Z4947,(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R Z1999 u40 40),Z6068,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u120 Z2776 120),Z6757,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z542,Z4104,Z7612,Z542⟩,⟨Z1413,Z5263,Z1413,Z1413⟩,⟨Z2219,(R Z6232 u64 64),Z2219,Z2219⟩,⟨(R u60 Z3072 60),Z6896,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨Z88,Z3491,(R Z7106 u64 64),Z88⟩,⟨Z926,Z4615,(R Z7828 u59 59),Z926⟩,⟨(R Z1654 u88 88),(R Z5534 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u45 Z2393 45),Z6436,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3677,Z7323,(R u65 Z239 65)⟩,⟨(R u29 Z1044 29),Z4820,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1853,Z5954,Z1853,Z1853⟩,⟨(R u49 Z2587 49),Z6638,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z406,Z3876,(R (R (R Z7477 u16 16) u59 59) u80 80),Z406⟩,⟨Z1212,Z4989,Z1212,Z1212⟩,⟨Z2107,Z6106,Z2107,Z2107⟩,⟨(R u120 (R u104 Z2869 104) 120),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z573,Z4254,(R Z7649 u88 88),Z573⟩,⟨(R u60 Z1429 60),Z5314,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2240,Z6276,Z2240,Z2240⟩,⟨Z3206,(R (R Z6937 u16 16) u80 80),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3542,Z7138,(R u65 Z126 65)⟩,⟨Z972,Z4736,Z972,Z972⟩,⟨Z1725,Z5603,Z1725,Z1725⟩,⟨(R u104 Z2475 104),(R Z6478 u88 88),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z286,Z3726,(R (R Z7412 u16 16) u80 80),Z286⟩,⟨Z1102,Z4857,Z1102,Z1102⟩,⟨(R u45 Z1886 45),Z5990,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u60 Z2643 60),Z6678,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u14 Z472 14),Z3991,(R Z7501 u88 88),(R u14 Z472 14)⟩,⟨Z1307,(R Z5031 u103 103),Z1307,Z1307⟩,⟨(R Z2159 u46 46),Z6148,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u113 Z2934 113),(R (R Z6827 u59 59) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z606,(R Z4340 u103 103),Z7688,Z606⟩,⟨(R u29 Z1470 29),Z5350,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2258 60),(R (R Z6312 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3319,(R Z6958 u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,Z7002,(R u65 Z26 65)⟩,⟨(R (R Z750 u13 13) u31 31),Z4519,Z7749,(R (R Z750 u13 13) u31 31)⟩,⟨(R u29 Z1501 29),Z5424,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z6358,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩⟩,⟨⟨Z172,Z3594,(R (R Z7196 u16 16) u80 80),Z172⟩,⟨Z1002,Z4778,Z1002,Z1002⟩,⟨Z1791,(R Z5727 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2518 113),Z6536,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z328,Z3793,(R (R Z7438 u16 16) u80 80),Z328⟩,⟨Z1148,Z4896,Z1148,Z1148⟩,⟨(R u104 Z1961 104),(R (R Z6042 u16 16) u80 80),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z2756 u56 56),(R (R Z6733 u16 16) u80 80),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z4064,(R Z7565 u64 64),(R u27 Z518 27)⟩,⟨Z1355,(R Z5227 u103 103),Z1355,Z1355⟩,⟨Z2187,Z6198,Z2187,Z2187⟩,⟨(R Z2995 u124 124),Z6875,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3454,(R (R Z7073 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z883,Z4572,(R Z7785 u59 59),Z883⟩,⟨(R u93 Z1581 93),Z5474,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2356 109),Z6408,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z189,Z3641,Z7251,Z189⟩,⟨Z1024,Z4802,Z1024,Z1024⟩,⟨Z1834,Z5777,Z1834,Z1834⟩,⟨(R u113 Z2552 113),Z6580,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z359,Z3840,(R (R Z7456 u16 16) u80 80),Z359⟩,⟨(R Z1195 u88 88),Z4957,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 Z2069 104),Z6080,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2787,(R (R Z6779 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z551,Z4211,(R Z7617 u64 64),Z551⟩,⟨(R u60 (R u27 Z1417 27) 60),Z5272,(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨Z2223,Z6242,Z2223,Z2223⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),Z6903,(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,(R Z7111 u88 88),(R u1 Z92 1)⟩,⟨Z932,(R Z4632 u103 103),(R Z7841 u64 64),Z932⟩,⟨(R (R Z1658 u80 80) u88 88),Z5546,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u45 Z2397 45),(R Z6450 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u14 Z255 14),Z3684,(R (R Z7397 u59 59) u64 64),(R u14 Z255 14)⟩,⟨(R u29 Z1057 29),Z4829,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u104 Z1857 104),Z5962,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2603 113),(R Z6652 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R (R (R Z7484 u16 16) u59 59) u80 80),(R u65 Z434 65)⟩,⟨(R Z1223 u56 56),Z5005,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u109 Z2121 109),Z6114,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2877 120),(R Z6805 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z581,(R Z4281 u103 103),(R Z7667 u88 88),Z581⟩,⟨(R u60 Z1433 60),(R Z5319 u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2244,Z6284,Z2244,Z2244⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R Z6942 u16 16) u80 80),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3547,Z7154,(R u65 Z130 65)⟩,⟨Z985,Z4741,Z985,Z985⟩,⟨Z1735,Z5612,Z1735,Z1735⟩,⟨(R u49 Z2491 49),(R (R Z6488 u59 59) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3738,(R (R Z7419 u16 16) u80 80),(R Z295 u78 78)⟩,⟨Z1108,Z4862,Z1108,Z1108⟩,⟨(R Z1920 u103 103),Z6002,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2661 120),(R Z6696 u59 59),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z483,Z4010,(R Z7509 u88 88),Z483⟩,⟨Z1322,Z5049,Z1322,Z1322⟩,⟨Z2166,(R Z6162 u59 59),Z2166,Z2166⟩,⟨(R u60 Z2947 60),Z6833,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4350,(R Z7696 u64 64),(R Z613 u80 80)⟩,⟨(R u93 Z1485 93),Z5368,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2269,(R (R Z6324 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3327,Z6966,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3339,(R Z6976 u88 88),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4384,(R Z7716 u59 59),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),Z5377,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2279,(R (R Z6334 u16 16) u80 80),Z2279,Z2279⟩⟩,⟨⟨Z156,Z3566,Z7175,Z156⟩,⟨Z991,Z4746,Z991,Z991⟩,⟨Z1759,Z5633,Z1759,Z1759⟩,⟨(R u113 Z2506 113),Z6500,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z300,Z3759,(R (R (R Z7425 u16 16) u80 80) u88 88),Z300⟩,⟨Z1119,Z4870,Z1119,Z1119⟩,⟨Z1943,Z6012,Z1943,Z1943⟩,⟨(R u49 Z2688 49),Z6713,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z500,Z4016,(R Z7520 u59 59),Z500⟩,⟨Z1330,Z5199,Z1330,Z1330⟩,⟨Z2175,(R (R Z6174 u16 16) u80 80),Z2175,Z2175⟩,⟨(R u60 Z2959 60),Z6843,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3395,Z7017,(R u65 Z34 65)⟩,⟨(R Z773 u80 80),Z4534,Z7755,(R Z773 u80 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5454,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2317 109),Z6368,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z177,Z3615,Z7224,Z177⟩,⟨Z1007,Z4786,Z1007,Z1007⟩,⟨Z1815,Z5738,Z1815,Z1815⟩,⟨(R u49 Z2524 49),Z6550,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z340,Z3810,(R (R (R Z7443 u16 16) u64 64) u80 80),Z340⟩,⟨Z1158,(R Z4929 u103 103),Z1158,Z1158⟩,⟨Z1975,Z6052,Z1975,Z1975⟩,⟨(R u120 Z2764 120),Z6738,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u27 Z524 27),Z4084,(R (R Z7576 u59 59) u88 88),(R u27 Z524 27)⟩,⟨(R u27 Z1362 27),Z5240,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R Z2210 u59 59),Z6212,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z6886 u16 16) u80 80),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3462,(R (R Z7079 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z907,Z4595,Z7818,Z907⟩,⟨(R (R Z1627 u16 16) u31 31),Z5489,(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨(R u109 Z2363 109),Z6422,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3651,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u1 Z195 1)⟩,⟨Z1035,Z4807,Z1035,Z1035⟩,⟨Z1846,Z5809,Z1846,Z1846⟩,⟨(R u113 Z2557 113),Z6592,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3861,(R (R Z7469 u16 16) u80 80),(R (R Z378 u16 16) u40 40)⟩,⟨Z1200,Z4973,Z1200,Z1200⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6090,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u63 Z2807 63),(R (R Z6784 u16 16) u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z562 u91 91),Z4220,(R Z7637 u88 88),(R Z562 u91 91)⟩,⟨(R u60 (R u27 Z1422 27) 60),(R Z5287 u103 103),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨Z2231,Z6256,Z2231,Z2231⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z6920 u88 88),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3508,Z7118,(R u1 Z103 1)⟩,⟨(R u27 Z945 27),Z4676,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5561 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2456 u40 40) u46 46) u64 64),(R Z6460 u88 88),(R (R (R Z2456 u40 40) u46 46) u64 64),(R (R (R Z2456 u40 40) u46 46) u64 64)⟩⟩,⟨⟨(R u14 Z265 14),Z3710,(R (R Z7402 u16 16) u80 80),(R u14 Z265 14)⟩,⟨(R u93 Z1083 93),Z4836,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1862 104),Z5974,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2614 113),Z6662,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3885,(R Z7489 u88 88),(R u65 Z452 65)⟩,⟨Z1254,Z5016,Z1254,Z1254⟩,⟨Z2146,Z6130,Z2146,Z2146⟩,⟨Z2893,Z6812,Z2893,Z2893⟩⟩,⟨⟨(R Z591 u16 16),Z4319,(R (R Z7672 u64 64) u88 88),(R Z591 u16 16)⟩,⟨(R Z1460 u91 91),(R Z5332 u103 103),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u60 Z2250 60),(R (R Z6298 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u120 Z3304 120),(R Z6947 u88 88),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3353,(R Z6990 u59 59),(R u65 Z19 65)⟩,⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4404,(R (R Z7732 u59 59) u64 64),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1494 93),Z5398,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2291 u124 124),(R (R (R Z6342 u16 16) u59 59) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z161,Z3572,(R (R Z7188 u16 16) u80 80),Z161⟩,⟨Z995,Z4770,Z995,Z995⟩,⟨Z1763,(R Z5709 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2510 113),Z6516,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z310,Z3763,(R (R (R Z7430 u16 16) u80 80) u88 88),Z310⟩,⟨Z1140,(R Z4878 u103 103),Z1140,Z1140⟩,⟨(R Z1949 u46 46),(R Z6024 u59 59),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u113 Z2726 113),Z6718,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4024,Z7546,(R Z507 u78 78)⟩,⟨Z1342,Z5211,Z1342,Z1342⟩,⟨Z2179,Z6182,Z2179,Z2179⟩,⟨Z2978,(R Z6855 u64 64),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,(R Z7030 u64 64),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4556,(R Z7767 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5459,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2321 109),Z6382,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z181,Z3619,Z7239,Z181⟩,⟨Z1011,(R Z4791 u103 103),Z1011,Z1011⟩,⟨Z1821,(R Z5761 u103 103),Z1821,Z1821⟩,⟨(R u49 Z2529 49),Z6560,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3817,(R (R Z7448 u16 16) u80 80),(R Z349 u103 103)⟩,⟨(R Z1169 u31 31),Z4941,(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z1995,Z6062,Z1995,Z1995⟩,⟨(R u120 Z2773 120),Z6744,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u27 Z531 27),Z4095,(R Z7587 u64 64),(R u27 Z531 27)⟩,⟨(R (R (R u27 Z1382 27) u31 31) u59 59),Z5259,(R (R (R u27 Z1382 27) u31 31) u59 59),(R (R (R u27 Z1382 27) u31 31) u59 59)⟩,⟨(R Z2215 u59 59),Z6220,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R u60 Z3066 60),Z6892,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,(R Z7095 u88 88),(R u65 Z70 65)⟩,⟨Z923,Z4602,(R Z7822 u64 64),Z923⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),Z5516,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨(R u45 Z2384 45),Z6430,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3672,(R (R Z7301 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R Z1040 u88 88),Z4816,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 Z1850 104),Z5838,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2576 49),Z6630,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3873,(R (R Z7474 u16 16) u80 80),(R u104 Z386 104)⟩,⟨Z1206,Z4981,Z1206,Z1206⟩,⟨(R u45 Z2084 45),(R Z6098 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6789 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z567,Z4235,(R (R Z7642 u64 64) u88 88),Z567⟩,⟨(R u60 Z1426 60),Z5298,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2237,Z6268,Z2237,Z2237⟩,⟨Z3196,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3531,Z7128,(R u65 Z117 65)⟩,⟨Z959,Z4704,Z959,Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5579,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u104 Z2466 104),(R Z6472 u88 88),(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z277,Z3718,(R (R (R Z7409 u16 16) u59 59) u80 80),Z277⟩,⟨Z1098,Z4852,Z1098,Z1098⟩,⟨Z1871,(R Z5982 u88 88),Z1871,Z1871⟩,⟨Z2626,(R Z6672 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u14 Z465 14),Z3954,Z7498,(R u14 Z465 14)⟩,⟨(R u93 Z1286 93),Z5023,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z6142,Z2156,Z2156⟩,⟨(R u113 Z2927 113),(R Z6819 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z600,Z4334,(R (R Z7684 u64 64) u88 88),Z600⟩,⟨(R (R Z1464 u91 91) u124 124),Z5342,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨Z2255,(R (R Z6306 u16 16) u80 80),Z2255,Z2255⟩,⟨(R (R Z3313 u124 124) u127 127),Z6952,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3368,Z6995,(R u65 Z23 65)⟩,⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z4451,(R Z7739 u59 59),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1498 93),Z5418,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2302 45),Z6350,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z165,Z3589,(R (R Z7192 u16 16) u80 80),Z165⟩,⟨Z999,Z4775,Z999,Z999⟩,⟨Z1783,Z5715,Z1783,Z1783⟩,⟨(R u113 Z2514 113),(R Z6528 u59 59),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z320,Z3771,(R (R Z7434 u16 16) u80 80),Z320⟩,⟨(R Z1145 u88 88),Z4887,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1956,Z6036,Z1956,Z1956⟩,⟨Z2751,Z6724,Z2751,Z2751⟩⟩,⟨⟨(R Z511 u78 78),Z4031,Z7554,(R Z511 u78 78)⟩,⟨Z1349,Z5217,Z1349,Z1349⟩,⟨Z2184,Z6192,Z2184,Z2184⟩,⟨Z2991,(R Z6868 u64 64),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3437,(R (R (R Z7070 u16 16) u80 80) u88 88),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4564,(R Z7780 u59 59),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),Z5468,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2325 109),(R Z6394 u59 59),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z186,Z3635,(R Z7246 u59 59),Z186⟩,⟨Z1018,Z4797,Z1018,Z1018⟩,⟨Z1828,Z5769,Z1828,Z1828⟩,⟨(R u113 Z2549 113),Z6574,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z353,Z3823,(R (R (R Z7452 u16 16) u64 64) u80 80),Z353⟩,⟨(R Z1174 u31 31),Z4950,(R Z1174 u31 31),(R Z1174 u31 31)⟩,⟨(R Z2001 u40 40),Z6074,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2778,(R (R Z6764 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z543,Z4115,Z7613,Z543⟩,⟨(R u27 Z1414 27),Z5266,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨Z2220,(R (R Z6234 u16 16) u80 80),Z2220,Z2220⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R Z6899 u59 59),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,(R Z7107 u88 88),(R u1 Z89 1)⟩,⟨Z927,(R Z4627 u103 103),(R Z7829 u64 64),Z927⟩,⟨(R Z1655 u80 80),Z5535,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6440,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z244,Z3679,Z7364,Z244⟩,⟨(R u29 Z1050 29),Z4821,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1854,Z5956,Z1854,Z1854⟩,⟨(R u49 Z2588 49),Z6640,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3877,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z408 1)⟩,⟨Z1213,Z5002,Z1213,Z1213⟩,⟨(R u109 Z2110 109),Z6108,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2871 120),(R Z6794 u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z574,Z4256,(R (R Z7651 u64 64) u88 88),Z574⟩,⟨Z1430,Z5316,Z1430,Z1430⟩,⟨Z2241,Z6278,Z2241,Z2241⟩,⟨Z3207,(R (R Z6939 u16 16) u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3543,Z7139,(R u65 Z127 65)⟩,⟨Z981,Z4737,Z981,Z981⟩,⟨Z1729,Z5606,Z1729,Z1729⟩,⟨(R u104 Z2478 104),(R Z6480 u88 88),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z289,Z3733,(R (R Z7413 u16 16) u80 80),Z289⟩,⟨Z1105,Z4859,Z1105,Z1105⟩,⟨(R u109 Z1905 109),Z5992,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u60 Z2648 60),Z6680,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z475,Z3992,(R Z7503 u88 88),Z475⟩,⟨Z1316,(R Z5034 u103 103),Z1316,Z1316⟩,⟨(R Z2162 u46 46),Z6150,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u113 Z2939 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z607,Z4343,Z7690,Z607⟩,⟨(R u29 Z1477 29),Z5364,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2261 60),(R (R Z6314 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3320,(R Z6959 u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3378,Z7004,(R u65 Z27 65)⟩,⟨Z767,(R Z4523 u103 103),Z7750,Z767⟩,⟨(R u29 Z1502 29),Z5426,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),Z6360,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z173,Z3595,(R (R Z7197 u16 16) u80 80),Z173⟩,⟨Z1003,Z4779,Z1003,Z1003⟩,⟨Z1811,(R Z5730 u103 103),Z1811,Z1811⟩,⟨(R u113 Z2519 113),Z6542,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z329,Z3794,(R (R Z7439 u16 16) u80 80),Z329⟩,⟨Z1149,Z4923,Z1149,Z1149⟩,⟨(R u104 Z1962 104),(R (R Z6044 u16 16) u80 80),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2757 u56 56),Z6734,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z519,Z4072,(R Z7567 u88 88),Z519⟩,⟨Z1356,Z5228,Z1356,Z1356⟩,⟨Z2188,Z6200,Z2188,Z2188⟩,⟨(R Z2996 u124 124),(R Z6877 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3455,(R (R Z7075 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z894,Z4583,(R Z7786 u64 64),Z894⟩,⟨(R u93 Z1582 93),Z5475,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2357 109),Z6410,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z190,Z3642,Z7254,Z190⟩,⟨Z1025,Z4803,Z1025,Z1025⟩,⟨Z1838,Z5781,Z1838,Z1838⟩,⟨(R u113 Z2553 113),Z6582,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z365,Z3854,(R (R Z7458 u16 16) u80 80),Z365⟩,⟨(R Z1196 u88 88),Z4961,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6082,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u63 Z2801 63),(R (R Z6780 u16 16) u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z556,Z4213,Z7620,Z556⟩,⟨(R u27 Z1418 27),Z5275,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨Z2224,(R Z6246 u88 88),Z2224,Z2224⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6905 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3501,(R Z7112 u88 88),(R u1 Z99 1)⟩,⟨Z933,(R Z4643 u103 103),(R (R Z7842 u59 59) u64 64),Z933⟩,⟨Z1659,Z5549,Z1659,Z1659⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6452 u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R u14 Z256 14),Z3688,(R (R Z7398 u16 16) u80 80),(R u14 Z256 14)⟩,⟨(R u93 Z1070 93),(R Z4830 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,Z5964,Z1858,Z1858⟩,⟨(R u113 Z2604 113),Z6654,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z440 65)⟩,⟨(R Z1224 u56 56),Z5006,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u109 Z2122 109),Z6118,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z6806 u88 88),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z585,Z4294,(R Z7668 u88 88),Z585⟩,⟨Z1450,Z5322,Z1450,Z1450⟩,⟨(R u60 Z2245 60),(R Z6286 u59 59),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R (R Z6943 u16 16) u80 80),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3550,(R Z7156 u59 59),Z141⟩,⟨(R Z986 u91 91),Z4742,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1736,Z5615,Z1736,Z1736⟩,⟨(R u49 Z2495 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z296,Z3739,(R (R (R Z7421 u16 16) u59 59) u80 80),Z296⟩,⟨Z1111,Z4863,Z1111,Z1111⟩,⟨Z1924,Z6004,Z1924,Z1924⟩,⟨(R u120 Z2667 120),(R Z6700 u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z488,Z4011,(R (R Z7510 u59 59) u88 88),Z488⟩,⟨Z1323,Z5193,Z1323,Z1323⟩,⟨Z2170,(R Z6164 u59 59),Z2170,Z2170⟩,⟨(R u60 Z2949 60),(R Z6838 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4351,Z7698,(R Z614 u80 80)⟩,⟨(R u93 Z1486 93),Z5371,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2270,(R (R Z6326 u16 16) u80 80),Z2270,Z2270⟩,⟨Z3328,(R Z6970 u64 64),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3341,(R (R Z6980 u59 59) u88 88),(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4388,(R Z7722 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),Z5380,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2281,(R (R Z6336 u16 16) u80 80),Z2281,Z2281⟩⟩,⟨⟨Z158,Z3568,(R Z7176 u88 88),Z158⟩,⟨Z992,Z4749,Z992,Z992⟩,⟨Z1760,Z5638,Z1760,Z1760⟩,⟨(R u113 Z2507 113),Z6508,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z306,Z3760,(R (R (R Z7427 u16 16) u80 80) u88 88),Z306⟩,⟨Z1127,Z4871,Z1127,Z1127⟩,⟨(R (R Z1945 u40 40) u46 46),Z6014,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u113 Z2708 113),Z6714,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z501,(R Z4019 u103 103),Z7524,Z501⟩,⟨Z1333,(R Z5200 u103 103),Z1333,Z1333⟩,⟨Z2176,(R (R Z6176 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u60 Z2961 60),(R Z6847 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨Z35,Z3397,(R Z7021 u64 64),Z35⟩,⟨(R Z774 u80 80),Z4535,(R Z7758 u64 64),(R Z774 u80 80)⟩,⟨(R u29 Z1507 29),Z5455,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2318 109),Z6374,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z178,Z3616,(R Z7225 u59 59),Z178⟩,⟨Z1008,Z4788,Z1008,Z1008⟩,⟨(R Z1817 u103 103),Z5745,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2525 49),Z6552,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z343,Z3811,(R (R Z7444 u16 16) u80 80),Z343⟩,⟨Z1160,Z4932,Z1160,Z1160⟩,⟨Z1989,(R Z6054 u88 88),Z1989,Z1989⟩,⟨Z2769,Z6739,Z2769,Z2769⟩⟩,⟨⟨Z525,Z4087,(R (R Z7577 u64 64) u88 88),Z525⟩,⟨(R u27 Z1363 27),Z5242,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2211,Z6214,Z2211,Z2211⟩,⟨(R (R Z3049 u91 91) u124 124),Z6887,(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R (R (R Z7080 u16 16) u59 59) u80 80),(R u65 Z67 65)⟩,⟨Z920,Z4596,Z7819,Z920⟩,⟨(R (R Z1628 u31 31) u64 64),Z5494,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩,⟨(R Z2381 u78 78),Z6424,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u1 Z201 1),Z3653,(R (R Z7296 u16 16) u80 80),(R u1 Z201 1)⟩,⟨(R Z1036 u88 88),Z4808,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1847,(R Z5818 u103 103),Z1847,Z1847⟩,⟨(R u113 Z2558 113),(R Z6594 u59 59),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3864,(R (R Z7471 u16 16) u80 80),(R (R Z379 u16 16) u40 40)⟩,⟨Z1202,Z4974,Z1202,Z1202⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6092,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R Z2810 u56 56),(R (R Z6786 u16 16) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z563 u91 91),(R Z4224 u103 103),(R Z7638 u88 88),(R Z563 u91 91)⟩,⟨(R u60 (R u27 Z1423 27) 60),(R Z5290 u103 103),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨Z2232,Z6258,Z2232,Z2232⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z6931 u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3512,Z7119,(R u1 Z104 1)⟩,⟨Z946,Z4687,Z946,Z946⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5564 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6466 u88 88),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u14 Z267 14),Z3712,(R (R Z7405 u16 16) u80 80),(R u14 Z267 14)⟩,⟨(R u93 Z1088 93),Z4849,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u104 Z1863 104),Z5976,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2615 113),Z6664,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z455,Z3886,Z7490,Z455⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5019,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2150,Z6132,Z2150,Z2150⟩,⟨(R u49 Z2901 49),(R Z6816 u59 59),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z593,Z4331,(R Z7675 u88 88),Z593⟩,⟨(R (R Z1461 u91 91) u124 124),Z5333,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨Z2251,(R (R Z6300 u16 16) u80 80),Z2251,Z2251⟩,⟨(R u120 Z3305 120),Z6948,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R Z6991 u64 64),(R u65 Z20 65)⟩,⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4416,Z7734,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1495 93),Z5401,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2292 u124 124),(R (R (R Z6344 u16 16) u59 59) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z162,Z3574,(R (R Z7189 u16 16) u80 80),Z162⟩,⟨Z996,Z4771,Z996,Z996⟩,⟨Z1765,Z5710,Z1765,Z1765⟩,⟨(R u113 Z2511 113),Z6518,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z315,Z3765,(R (R (R Z7431 u16 16) u80 80) u88 88),Z315⟩,⟨(R Z1142 u88 88),(R Z4881 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z6028 u64 64),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z2731,(R Z6719 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R Z508 u78 78),Z4027,Z7547,(R Z508 u78 78)⟩,⟨Z1344,Z5212,Z1344,Z1344⟩,⟨Z2180,Z6184,Z2180,Z2180⟩,⟨Z2979,Z6863,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3424,(R (R Z7038 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4559 u103 103),(R (R Z7768 u59 59) u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1527 93),Z5462,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),Z6384,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z182,Z3620,Z7241,Z182⟩,⟨Z1013,Z4792,Z1013,Z1013⟩,⟨Z1822,(R Z5763 u103 103),Z1822,Z1822⟩,⟨(R u49 Z2530 49),(R Z6564 u59 59),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3818,(R (R Z7449 u16 16) u80 80),(R Z350 u103 103)⟩,⟨(R Z1170 u31 31),Z4942,(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z1996,Z6064,Z1996,Z1996⟩,⟨(R u120 Z2774 120),Z6748,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z534,Z4101,Z7590,Z534⟩,⟨(R (R (R u27 Z1383 27) u31 31) u59 59),(R Z5260 u103 103),(R (R (R u27 Z1383 27) u31 31) u59 59),(R (R (R u27 Z1383 27) u31 31) u59 59)⟩,⟨Z2217,Z6224,Z2217,Z2217⟩,⟨(R u60 Z3067 60),Z6894,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,Z7100,(R u65 Z71 65)⟩,⟨Z924,Z4603,Z7823,Z924⟩,⟨Z1639,Z5532,Z1639,Z1639⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6432,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3674,(R (R Z7302 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R Z1041 u88 88),(R Z4818 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 Z1851 104),Z5845,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2578 49),Z6632,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3874,(R (R Z7475 u16 16) u80 80),(R u104 Z392 104)⟩,⟨Z1207,Z4982,Z1207,Z1207⟩,⟨(R u45 Z2089 45),(R Z6100 u64 64),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 Z2867 120),(R (R Z6790 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z568,Z4236,(R Z7645 u88 88),Z568⟩,⟨Z1427,Z5305,Z1427,Z1427⟩,⟨Z2238,Z6270,Z2238,Z2238⟩,⟨Z3197,(R (R Z6935 u16 16) u80 80),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,Z7130,(R u65 Z118 65)⟩,⟨Z968,Z4734,Z968,Z968⟩,⟨Z1712,Z5598,Z1712,Z1712⟩,⟨(R u104 Z2469 104),(R Z6474 u88 88),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z283,Z3719,(R (R (R Z7410 u16 16) u64 64) u80 80),Z283⟩,⟨Z1099,Z4853,Z1099,Z1099⟩,⟨(R u45 Z1873 45),(R Z5984 u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2628,Z6674,Z2628,Z2628⟩⟩,⟨⟨(R u14 Z466 14),Z3975,(R Z7499 u59 59),(R u14 Z466 14)⟩,⟨(R u93 Z1287 93),Z5024,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2157 u46 46),Z6144,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u113 Z2928 113),(R Z6822 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z601,Z4336,(R (R Z7686 u64 64) u88 88),Z601⟩,⟨(R Z1465 u124 124),Z5345,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u60 Z2256 60),(R (R Z6308 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3317,Z6953,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3372,Z6996,(R u65 Z24 65)⟩,⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z4452,(R Z7740 u64 64),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1499 93),Z5420,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2303 45),(R Z6354 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z166,Z3591,(R (R Z7193 u16 16) u80 80),Z166⟩,⟨Z1000,(R Z4776 u103 103),Z1000,Z1000⟩,⟨Z1788,(R Z5717 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2515 113),(R Z6532 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z321,Z3773,(R (R Z7435 u16 16) u80 80),Z321⟩,⟨Z1146,Z4889,Z1146,Z1146⟩,⟨Z1957,Z6038,Z1957,Z1957⟩,⟨Z2754,Z6725,Z2754,Z2754⟩⟩,⟨⟨Z512,Z4032,(R Z7555 u59 59),Z512⟩,⟨Z1353,Z5224,Z1353,Z1353⟩,⟨Z2185,Z6194,Z2185,Z2185⟩,⟨(R Z2993 u124 124),Z6869,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3451,(R (R Z7071 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4567,(R Z7781 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),Z5471,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2326 109),(R Z6402 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z187,Z3637,Z7248,Z187⟩,⟨Z1019,Z4799,Z1019,Z1019⟩,⟨Z1832,Z5772,Z1832,Z1832⟩,⟨(R u113 Z2550 113),Z6576,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z354,Z3825,(R (R Z7454 u16 16) u80 80),Z354⟩,⟨Z1192,Z4955,Z1192,Z1192⟩,⟨Z2003,Z6076,Z2003,Z2003⟩,⟨Z2780,Z6766,Z2780,Z2780⟩⟩,⟨⟨Z545,Z4194,Z7614,Z545⟩,⟨(R u27 Z1415 27),Z5270,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨Z2221,(R (R Z6236 u16 16) u80 80),Z2221,Z2221⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R Z6900 u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,(R Z7108 u88 88),(R u1 Z90 1)⟩,⟨Z930,(R Z4628 u103 103),(R (R Z7832 u59 59) u64 64),Z930⟩,⟨(R (R Z1656 u80 80) u88 88),Z5537,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u45 Z2395 45),(R Z6444 u59 59),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z247,Z3680,Z7378,Z247⟩,⟨(R u29 Z1051 29),Z4824,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u104 Z1855 104),Z5958,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2591 49),Z6644,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3878,(R (R (R Z7481 u16 16) u59 59) u80 80),(R u1 Z415 1)⟩,⟨Z1215,Z5003,Z1215,Z1215⟩,⟨(R u109 Z2115 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 (R u104 Z2872 104) 120),Z6795,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z579,Z4276,(R Z7655 u88 88),Z579⟩,⟨(R u60 Z1431 60),Z5317,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2242,Z6280,Z2242,Z2242⟩,⟨Z3208,(R (R Z6940 u16 16) u80 80),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3545,Z7152,(R u65 Z128 65)⟩,⟨(R Z983 u91 91),Z4738,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1730,(R Z5609 u103 103),Z1730,Z1730⟩,⟨(R Z2484 u80 80),(R Z6484 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z292,Z3735,(R (R Z7414 u16 16) u80 80),Z292⟩,⟨Z1106,(R Z4860 u103 103),Z1106,Z1106⟩,⟨(R u109 Z1906 109),Z5994,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2651 u56 56),(R Z6688 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u14 Z476 14),Z4005,(R Z7505 u88 88),(R u14 Z476 14)⟩,⟨Z1317,Z5036,Z1317,Z1317⟩,⟨Z2164,Z6154,Z2164,Z2164⟩,⟨Z2942,Z6829,Z2942,Z2942⟩⟩,⟨⟨Z611,Z4347,Z7691,Z611⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R Z5365 u103 103),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R u60 Z2262 60),(R (R Z6316 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3323,Z6962,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3382,(R Z7007 u59 59),(R u65 Z28 65)⟩,⟨Z768,Z4527,Z7751,Z768⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5434,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2314 109),Z6362,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z174,Z3596,(R (R Z7199 u16 16) u80 80),Z174⟩,⟨Z1004,Z4782,Z1004,Z1004⟩,⟨(R Z1812 u103 103),Z5732,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2521 113),Z6544,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z331,Z3795,(R (R Z7440 u16 16) u80 80),Z331⟩,⟨Z1152,Z4926,Z1152,Z1152⟩,⟨(R u104 Z1963 104),Z6046,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2758 u56 56),Z6735,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u27 Z520 27),Z4077,(R Z7571 u88 88),(R u27 Z520 27)⟩,⟨Z1357,Z5230,Z1357,Z1357⟩,⟨Z2189,Z6206,Z2189,Z2189⟩,⟨(R Z2998 u124 124),(R Z6880 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,(R (R Z7076 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z904,Z4584,(R Z7793 u64 64),Z904⟩,⟨(R u93 Z1593 93),Z5476,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2358 109),Z6412,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z191,Z3644,Z7259,Z191⟩,⟨Z1029,Z4804,Z1029,Z1029⟩,⟨(R Z1840 u40 40),(R Z5791 u103 103),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2554 113),Z6584,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3858,(R (R (R Z7459 u16 16) u59 59) u80 80),(R Z374 u16 16)⟩,⟨(R Z1197 u88 88),Z4968,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 Z2071 104),Z6084,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u63 Z2802 63),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z559 u91 91),Z4215,(R Z7622 u64 64),(R Z559 u91 91)⟩,⟨(R u27 Z1419 27),Z5278,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨Z2225,(R Z6248 u88 88),Z2225,Z2225⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6908,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3503,(R Z7113 u88 88),(R u1 Z100 1)⟩,⟨Z934,Z4651,(R (R Z7852 u59 59) u64 64),Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5554,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2409 109),(R Z6454 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u14 Z261 14),Z3703,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u14 Z261 14)⟩,⟨(R u93 Z1076 93),Z4831,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,Z5968,Z1859,Z1859⟩,⟨(R u113 Z2605 113),Z6656,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3882,(R (R (R Z7486 u16 16) u59 59) u80 80),(R u65 Z441 65)⟩,⟨(R Z1225 u56 56),Z5007,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2133,Z6120,Z2133,Z2133⟩,⟨(R u120 (R u104 Z2880 104) 120),Z6808,(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨(R Z586 u16 16),Z4296,(R Z7669 u88 88),(R Z586 u16 16)⟩,⟨Z1451,Z5329,Z1451,Z1451⟩,⟨Z2246,(R Z6288 u59 59),Z2246,Z2246⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R (R (R Z6944 u16 16) u59 59) u80 80),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z147,Z3551,(R Z7169 u64 64),Z147⟩,⟨(R Z988 u91 91),(R Z4743 u103 103),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1737,Z5618,Z1737,Z1737⟩,⟨(R u49 Z2497 49),Z6494,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3741,(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z297 u78 78)⟩,⟨Z1114,Z4866,Z1114,Z1114⟩,⟨Z1930,Z6006,Z1930,Z1930⟩,⟨(R u120 Z2673 120),(R Z6704 u59 59),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z489,Z4012,(R (R Z7511 u64 64) u88 88),Z489⟩,⟨Z1327,Z5194,Z1327,Z1327⟩,⟨Z2171,(R Z6166 u64 64),Z2171,Z2171⟩,⟨(R u60 Z2950 60),Z6839,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z616 u80 80),Z4352,Z7699,(R Z616 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5374 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2272,(R (R Z6328 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3333,(R Z6971 u88 88),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3351,(R (R Z6981 u64 64) u88 88),(R u1 Z11 1)⟩,⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4399,(R Z7728 u59 59),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1492 93),Z5385,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2283,(R (R Z6338 u16 16) u80 80),Z2283,Z2283⟩⟩,⟨⟨Z159,Z3569,Z7181,Z159⟩,⟨Z993,Z4768,Z993,Z993⟩,⟨Z1761,Z5645,Z1761,Z1761⟩,⟨(R u113 Z2508 113),Z6510,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z308,Z3761,(R (R (R Z7428 u16 16) u80 80) u88 88),Z308⟩,⟨Z1128,Z4874,Z1128,Z1128⟩,⟨(R (R Z1946 u40 40) u46 46),Z6016,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u113 Z2713 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z505,(R Z4020 u103 103),Z7528,Z505⟩,⟨Z1335,Z5201,Z1335,Z1335⟩,⟨Z2177,Z6178,Z2177,Z2177⟩,⟨(R u60 Z2962 60),Z6849,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3412,(R Z7025 u59 59),(R u1 Z36 1)⟩,⟨Z776,Z4536,(R Z7762 u64 64),Z776⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5456 u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2319 109),Z6376,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z179,Z3617,(R Z7227 u88 88),Z179⟩,⟨Z1009,Z4789,Z1009,Z1009⟩,⟨Z1818,Z5756,Z1818,Z1818⟩,⟨(R u49 Z2526 49),Z6554,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z347,Z3813,(R (R Z7446 u16 16) u80 80),Z347⟩,⟨Z1161,Z4938,Z1161,Z1161⟩,⟨Z1990,Z6058,Z1990,Z1990⟩,⟨Z2770,Z6741,Z2770,Z2770⟩⟩,⟨⟨(R u27 Z528 27),Z4088,Z7582,(R u27 Z528 27)⟩,⟨(R u27 Z1368 27),Z5245,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2212 u59 59),Z6216,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R Z6889 u88 88),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3464,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z68 65)⟩,⟨Z921,Z4599,Z7820,Z921⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5501,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨Z2382,Z6426,Z2382,Z2382⟩⟩,⟨⟨(R Z218 u13 13),Z3654,(R (R Z7298 u16 16) u80 80),(R Z218 u13 13)⟩,⟨(R Z1037 u88 88),Z4811,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1848,(R Z5823 u103 103),Z1848,Z1848⟩,⟨Z2574,(R Z6596 u59 59),Z2574,Z2574⟩⟩,⟨⟨Z380,Z3866,(R (R (R Z7472 u16 16) u59 59) u80 80),Z380⟩,⟨Z1203,Z4977,Z1203,Z1203⟩,⟨(R u104 (R Z2078 u103 103) 104),(R Z6094 u59 59),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u120 Z2817 120),(R (R Z6787 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z564 u91 91),Z4227,(R Z7639 u88 88),(R Z564 u91 91)⟩,⟨Z1424,Z5293,Z1424,Z1424⟩,⟨Z2235,Z6260,Z2235,Z2235⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z6932 u16 16) u80 80),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3527,(R Z7126 u59 59),(R u65 Z115 65)⟩,⟨(R u27 Z953 27),Z4701,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5567,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R Z6468 u88 88),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩⟩,⟨⟨Z270,Z3715,(R (R Z7406 u16 16) u80 80),Z270⟩,⟨Z1095,Z4850,Z1095,Z1095⟩,⟨Z1864,Z5978,Z1864,Z1864⟩,⟨(R u113 Z2616 113),(R Z6666 u59 59),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z459,Z3934,Z7494,Z459⟩,⟨(R u29 Z1261 29),(R Z5021 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2151,Z6134,Z2151,Z2151⟩,⟨(R (R Z2916 u59 59) u61 61),(R Z6817 u64 64),(R (R Z2916 u59 59) u61 61),(R (R Z2916 u59 59) u61 61)⟩⟩,⟨⟨Z594,Z4332,(R (R Z7677 u64 64) u88 88),Z594⟩,⟨(R (R Z1462 u91 91) u124 124),Z5335,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u60 Z2252 60),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3306,Z6949,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,Z6992,(R u65 Z21 65)⟩,⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4432,Z7735,(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u93 Z1496 93),Z5403,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2293 u124 124),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z163,Z3575,(R (R (R Z7190 u16 16) u80 80) u88 88),Z163⟩,⟨Z997,Z4773,Z997,Z997⟩,⟨Z1770,Z5711,Z1770,Z1770⟩,⟨(R u113 Z2512 113),Z6520,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z318,Z3767,(R (R (R (R Z7432 u16 16) u59 59) u80 80) u88 88),Z318⟩,⟨(R Z1143 u88 88),Z4883,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1951 104),Z6030,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2734,Z6721,Z2734,Z2734⟩⟩,⟨⟨Z509,Z4028,Z7549,Z509⟩,⟨Z1347,Z5213,Z1347,Z1347⟩,⟨Z2182,(R Z6186 u88 88),Z2182,Z2182⟩,⟨Z2989,Z6864,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3433,(R (R Z7053 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4560 u103 103),Z7776,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1528 93),Z5464,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2323 109),Z6386,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z184,Z3632,Z7242,Z184⟩,⟨Z1014,Z4793,Z1014,Z1014⟩,⟨Z1826,(R Z5766 u103 103),Z1826,Z1826⟩,⟨(R u49 Z2531 49),(R Z6566 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3820,(R (R Z7450 u16 16) u80 80),(R Z351 u103 103)⟩,⟨(R Z1172 u31 31),Z4946,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R Z1998 u40 40),Z6066,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u120 Z2775 120),(R (R Z6749 u16 16) u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z539,Z4103,Z7594,Z539⟩,⟨(R (R (R u27 Z1385 27) u31 31) u59 59),Z5261,(R (R (R u27 Z1385 27) u31 31) u59 59),(R (R (R u27 Z1385 27) u31 31) u59 59)⟩,⟨Z2218,(R Z6228 u59 59),Z2218,Z2218⟩,⟨(R u60 Z3068 60),Z6895,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨Z87,Z3489,Z7101,Z87⟩,⟨Z925,Z4604,(R Z7826 u64 64),Z925⟩,⟨(R (R Z1653 u80 80) u88 88),Z5533,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2386 45),Z6434,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3675,(R (R (R Z7305 u16 16) u59 59) u80 80),(R u65 Z233 65)⟩,⟨Z1042,Z4819,Z1042,Z1042⟩,⟨Z1852,Z5855,Z1852,Z1852⟩,⟨(R u49 Z2579 49),Z6636,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3875,(R (R Z7476 u16 16) u80 80),(R (R Z400 u80 80) u88 88)⟩,⟨Z1209,Z4986,Z1209,Z1209⟩,⟨(R u45 Z2096 45),Z6102,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 Z2868 120),(R (R (R Z6791 u16 16) u59 59) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z569,Z4247,(R Z7646 u88 88),Z569⟩,⟨(R u60 Z1428 60),Z5313,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2239,Z6272,Z2239,Z2239⟩,⟨Z3205,(R (R Z6936 u16 16) u80 80),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3540,Z7131,(R u65 Z125 65)⟩,⟨Z969,Z4735,Z969,Z969⟩,⟨Z1723,Z5601,Z1723,Z1723⟩,⟨(R u104 Z2472 104),(R Z6476 u88 88),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z285,Z3722,(R (R (R Z7411 u16 16) u80 80) u88 88),Z285⟩,⟨Z1101,Z4854,Z1101,Z1101⟩,⟨(R u45 Z1879 45),Z5988,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u60 Z2637 60),Z6676,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u14 Z471 14),Z3990,(R Z7500 u64 64),(R u14 Z471 14)⟩,⟨(R Z1304 u91 91),Z5027,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R Z2158 u46 46),Z6146,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u113 Z2933 113),(R Z6823 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z605,(R Z4338 u103 103),(R (R (R Z7687 u59 59) u64 64) u88 88),Z605⟩,⟨(R u29 Z1469 29),Z5347,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2257,(R (R Z6310 u16 16) u80 80),Z2257,Z2257⟩,⟨Z3318,Z6954,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R Z7000 u64 64),(R u65 Z25 65)⟩,⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z4515,Z7748,(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨Z1500,Z5422,Z1500,Z1500⟩,⟨(R u45 Z2306 45),(R Z6356 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z167,Z3593,(R (R Z7195 u16 16) u80 80),Z167⟩,⟨Z1001,Z4777,Z1001,Z1001⟩,⟨Z1789,Z5720,Z1789,Z1789⟩,⟨(R u113 Z2516 113),Z6534,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z323,Z3774,(R (R Z7437 u16 16) u80 80),Z323⟩,⟨(R Z1147 u88 88),Z4892,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1960,Z6040,Z1960,Z1960⟩,⟨(R Z2755 u56 56),(R Z6730 u64 64),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u27 Z515 27),Z4043,(R Z7556 u64 64),(R u27 Z515 27)⟩,⟨Z1354,Z5225,Z1354,Z1354⟩,⟨Z2186,Z6196,Z2186,Z2186⟩,⟨(R Z2994 u124 124),(R Z6873 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,(R (R Z7072 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4568,Z7783,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1535 93),(R Z5473 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2328 109),(R Z6404 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z188,Z3639,Z7250,Z188⟩,⟨Z1023,Z4800,Z1023,Z1023⟩,⟨Z1833,Z5774,Z1833,Z1833⟩,⟨(R u113 Z2551 113),Z6578,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z356,Z3830,(R (R Z7455 u16 16) u80 80),Z356⟩,⟨Z1193,Z4956,Z1193,Z1193⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6078,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z2785,Z6770,Z2785,Z2785⟩⟩,⟨⟨Z547,Z4196,Z7615,Z547⟩,⟨(R u27 Z1416 27),Z5271,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨Z2222,Z6238,Z2222,Z2222⟩,⟨(R u60 (R Z3076 u59 59) 60),(R (R Z6902 u16 16) u80 80),(R u60 (R Z3076 u59 59) 60),(R u60 (R Z3076 u59 59) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,(R Z7109 u88 88),(R u1 Z91 1)⟩,⟨Z931,(R Z4631 u103 103),(R Z7836 u64 64),Z931⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5543 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6448 u64 64),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩⟩,⟨⟨(R u14 Z249 14),Z3682,(R Z7386 u59 59),(R u14 Z249 14)⟩,⟨(R u29 Z1056 29),Z4828,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u104 Z1856 104),Z5960,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2602 113),(R Z6648 u59 59),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3879,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z420 1)⟩,⟨Z1218,(R Z5004 u103 103),Z1218,Z1218⟩,⟨(R u109 Z2116 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R u104 Z2874 104) 120),(R Z6804 u59 59),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨Z580,Z4280,(R (R Z7659 u64 64) u88 88),Z580⟩,⟨(R u60 Z1432 60),Z5318,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2243,Z6282,Z2243,Z2243⟩,⟨Z3209,(R (R Z6941 u16 16) u80 80),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3546,Z7153,(R u65 Z129 65)⟩,⟨(R Z984 u91 91),Z4740,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1733,Z5610,Z1733,Z1733⟩,⟨(R u49 Z2490 49),(R (R Z6486 u59 59) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3737,(R (R Z7417 u16 16) u80 80),(R Z294 u78 78)⟩,⟨Z1107,Z4861,Z1107,Z1107⟩,⟨(R u109 Z1917 109),Z5996,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2660 120),Z6692,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u14 Z478 14),Z4007,(R Z7506 u88 88),(R u14 Z478 14)⟩,⟨Z1321,Z5042,Z1321,Z1321⟩,⟨Z2165,Z6156,Z2165,Z2165⟩,⟨Z2946,Z6830,Z2946,Z2946⟩⟩,⟨⟨(R Z612 u80 80),Z4349,(R Z7695 u59 59),(R Z612 u80 80)⟩,⟨(R u93 Z1484 93),Z5366,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2264,(R (R Z6322 u16 16) u80 80),Z2264,Z2264⟩,⟨Z3325,Z6965,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3384,(R Z7008 u64 64),(R u65 Z30 65)⟩,⟨(R Z771 u80 80),Z4531,(R Z7753 u64 64),(R Z771 u80 80)⟩,⟨(R u29 Z1504 29),Z5436,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2315 109),Z6364,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z175,Z3613,(R (R (R Z7200 u16 16) u59 59) u80 80),Z175⟩,⟨Z1005,Z4784,Z1005,Z1005⟩,⟨(R Z1813 u103 103),Z5733,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2522,Z6546,Z2522,Z2522⟩⟩,⟨⟨Z332,Z3799,(R (R Z7441 u16 16) u80 80),Z332⟩,⟨Z1154,Z4927,Z1154,Z1154⟩,⟨(R u104 Z1966 104),Z6048,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2760 u56 56),(R Z6736 u88 88),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z521,Z4079,(R Z7572 u88 88),Z521⟩,⟨Z1358,Z5233,Z1358,Z1358⟩,⟨Z2198,Z6208,Z2198,Z2198⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6882 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,(R (R Z7077 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z905,(R Z4591 u103 103),(R Z7795 u64 64),Z905⟩,⟨(R (R Z1604 u91 91) u127 127),Z5479,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u109 Z2360 109),Z6414,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z192,Z3645,(R Z7291 u64 64),Z192⟩,⟨Z1030,(R Z4805 u103 103),Z1030,Z1030⟩,⟨(R Z1844 u40 40),Z5797,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2555 113),Z6586,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3859,(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1198 u88 88),Z4970,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6086,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u63 Z2804 63),(R (R Z6782 u16 16) u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z560,Z4216,(R Z7629 u64 64),Z560⟩,⟨(R u60 (R u27 Z1420 27) 60),Z5280,(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨Z2229,Z6252,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6915 u59 59),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3505,(R (R Z7116 u59 59) u88 88),(R u1 Z101 1)⟩,⟨Z936,Z4656,Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5559 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2412 109),(R Z6456 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u14 Z262 14),Z3707,(R (R Z7400 u16 16) u80 80),(R u14 Z262 14)⟩,⟨(R u93 Z1077 93),Z4832,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,(R (R Z5970 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u113 Z2612 113),Z6658,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3883,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z446 65)⟩,⟨(R Z1226 u56 56),Z5010,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2136,(R Z6122 u88 88),Z2136,Z2136⟩,⟨(R u120 (R u104 Z2883 104) 120),Z6809,(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨(R Z588 u16 16),Z4314,(R Z7670 u88 88),(R Z588 u16 16)⟩,⟨Z1453,Z5330,Z1453,Z1453⟩,⟨(R u60 Z2248 60),(R (R Z6294 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z149,Z3563,(R Z7171 u64 64),Z149⟩,⟨Z989,Z4744,Z989,Z989⟩,⟨Z1749,Z5620,Z1749,Z1749⟩,⟨(R u49 Z2498 49),Z6496,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3756,(R (R (R Z7423 u16 16) u80 80) u88 88),(R Z298 u78 78)⟩,⟨Z1116,(R Z4868 u103 103),Z1116,Z1116⟩,⟨Z1931,Z6008,Z1931,Z1931⟩,⟨(R Z2678 u124 124),(R Z6708 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z495,Z4013,Z7516,Z495⟩,⟨Z1328,Z5197,Z1328,Z1328⟩,⟨Z2173,Z6170,Z2173,Z2173⟩,⟨(R u60 Z2957 60),Z6841,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4379,(R Z7704 u64 64),(R Z617 u80 80)⟩,⟨(R u93 Z1488 93),Z5375,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2275,(R (R Z6330 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3335,(R Z6973 u88 88),Z3335,Z3335⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38322 ok38322)
