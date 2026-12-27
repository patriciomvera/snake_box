import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s15733 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 6198817663272125448220) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 101164465455116) (lf 15772000427) (lf 15772000427)) (lf 761941) (lf 3449251)) (node (node (lf 6198790635083801870468) (lf 8264952079822667284510) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3825655833) (lf 101166076067876) (lf 3825655833) (lf 3825655833)) (lf 15638257831) (lf 963877533110681628)) (node (node (lf 12013723795) (lf 8265006130714777223212) (lf 12013723795) (lf 12013723795)) (lf 581699) (lf 7852564533) (lf 109962102210632)) (node (node (lf 104464276177038) (lf 963882476215304246) (lf 104464276177038) (lf 104464276177038)) (lf 1974477) (lf 3440925) (lf 702645108377616408))) (node (node (node (lf 1089541) (lf 774704903452196892) (lf 1089541) (lf 1089541)) (node (lf 11142112669538808283150) (lf 91268994875406) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 15101321431) (lf 3539327)) (node (node (lf 42334217805837) (lf 7896125284738862252062) (lf 42334217805837) (lf 42334217805837)) (node (lf 1548467) (lf 129755526299716) (lf 1548467) (lf 1548467)) (lf 7449976939) (lf 1080950779504255006)) (node (node (lf 99516339626117) (lf 95663149203502) (lf 99516339626117) (lf 99516339626117)) (lf 14430052551) (lf 16577872086) (lf 131954482479188)) (node (node (lf 88255274378863047984037892) (lf 8265060184905422045248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14430134419) (lf 3359023) (lf 8264852997332330070040))) (node (node (node (lf 13221666949) (lf 1080949679992520732) (lf 13221666949) (lf 13221666949)) (node (lf 93091568025198314593337380) (lf 9002902903167637831702) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1925351) (lf 734172511369134104)) (node (node (lf 7526974222789667537028) (lf 7379508369780556333096) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 499741) (lf 9076897071433748742214) (lf 499741) (lf 499741)) (lf 1080994217999302828) (lf 1008900885470511148)) (node (node (lf 118208171532435) (lf 1008901980485746734) (lf 118208171532435) (lf 118208171532435)) (lf 13490512009) (lf 210014640652382) (lf 6346391609265000529936)) (node (node (lf 88859811120682653817520134) (lf 8265105227498765598796) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1108003719927611542) (lf 3195205) (lf 7895990173451506008088))) (node (node (node (lf 1122313) (lf 8855401011470265925660) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424645268) (lf 1998964) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15638241477) (lf 878288799225069596)) (node (node (lf 11745353871) (lf 8855446054063609479208) (lf 11745353871) (lf 11745353871)) (lf 516143) (lf 1974511) (lf 117658683621430)) (node (node (lf 101165338640520) (lf 963869282075836468) (lf 101165338640520) (lf 101165338640520)) (lf 15906480325) (lf 3293443) (lf 963849490866290704)) (node (node (lf 57728185999397) (lf 127552476479496) (lf 57728185999397) (lf 57728185999397)) (lf 778333) (lf 3490145) (lf 8265006119719660945432)))) (node (node (node (node (lf 1335429) (lf 711654508668895260) (lf 1335429) (lf 1335429)) (node (lf 11068316684945203691532) (lf 7231871351402665394188) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 761885) (lf 3391869)) (node (node (lf 7379454317793767399558) (lf 1008893184392478750) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 106115288703145) (lf 9076897052742051069988) (lf 106115288703145) (lf 106115288703145)) (lf 15503777959) (lf 783715955963707422)) (node (node (lf 29139004497941) (lf 8855337969871575646252) (lf 29139004497941) (lf 29139004497941)) (lf 1630403) (lf 134706416615604) (lf 1080973869248479299)) (node (node (lf 999903581552427150) (lf 123151745450038) (lf 999903581552427150) (lf 999903581552427150)) (lf 1646737) (lf 3359007) (lf 7895909108658213191704))) (node (node (node (lf 1409392645) (lf 783712102706954268) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664260774) (lf 135249460641806) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 14967038111) (lf 756694357259911184)) (node (node (lf 112710479093899) (lf 1080950779504394270) (lf 112710479093899) (lf 112710479093899)) (node (lf 1466539) (lf 127556637229126) (lf 1466539) (lf 1466539)) (lf 7315742765) (lf 92369915920424)) (node (node (lf 810731505810817156) (lf 7379562416274619760686) (lf 810731505810817156) (lf 810731505810817156)) (lf 4899528773) (lf 974953) (lf 6420151563962208682000)) (node (node (lf 95119098552453) (lf 8855401031261475225664) (lf 95119098552453) (lf 95119098552453)) (lf 64327135043605) (lf 3408183) (lf 8264898033328603856920))) (node (node (node (lf 1543626759) (lf 8265006121918684200988) (lf 1543626759) (lf 1543626759)) (node (lf 101716973740181) (lf 108862657576996) (lf 101716973740181) (lf 101716973740181)) (lf 1990891) (lf 783709901133471768)) (node (node (lf 1171471) (lf 1008898681950617640) (lf 1171471) (lf 1171471)) (lf 12685058221) (lf 132507192058031) (lf 1008913530592428078)) (node (node (lf 1253401) (lf 1008905279020384308) (lf 1253401) (lf 1253401)) (lf 15638012041) (lf 16175079617) (lf 6641602564839673528336)) (node (node (lf 783718705347707014) (lf 1080981565829988436) (lf 783718705347707014) (lf 783718705347707014)) (lf 712789) (lf 3391821) (lf 810731501447970840))) (node (node (node (lf 84122371432583) (lf 8264898036627138740254) (lf 84122371432583) (lf 84122371432583)) (node (lf 30239992635415) (lf 134152767569976) (lf 30239992635415) (lf 30239992635415)) (lf 16443547813) (lf 810737553593761820)) (node (node (lf 1224988445433233416) (lf 7527082324569524437036) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 12819226783) (lf 1974505) (lf 123151745310774)) (node (node (lf 1279072875734867988) (lf 8855446060660679245876) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 8707854107422429315212) (lf 3547567) (lf 864770298930003984)) (node (node (lf 128104447402121) (lf 108860778528776) (lf 128104447402121) (lf 128104447402121)) (lf 1827037) (lf 3195235) (lf 8265042148516679974936)))) (node (node (node (node (lf 1335431) (lf 7379454319987958022172) (lf 1335431) (lf 1335431)) (node (lf 846771849111306380) (lf 127552744914956) (lf 846771849111306380) (lf 846771849111306380)) (lf 123160135041180) (lf 3506557)) (node (node (lf 11476787339) (lf 7896071241543333707806) (lf 11476787339) (lf 11476787339)) (node (lf 105565532881064) (lf 127554489745446) (lf 105565532881064) (lf 105565532881064)) (lf 7047028777) (lf 900806791725080606)) (node (node (lf 46732801187861) (lf 963864884029325356) (lf 46732801187861) (lf 46732801187861)) (lf 1026932878649893058) (lf 2023543) (lf 112163272949836)) (node (node (lf 417827) (lf 1080987063388209206) (lf 417827) (lf 417827)) (lf 15101173961) (lf 3522847) (lf 6420178589958019465240))) (node (node (node (lf 9463472261) (lf 7527082315773431414812) (lf 9463472261) (lf 9463472261)) (node (lf 1466419) (lf 134150351650836) (lf 1466419) (lf 1466419)) (lf 1843423) (lf 864780748316999696)) (node (node (lf 95118293082253) (lf 7379472340983537303592) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362575917) (lf 135253218738246) (lf 4362575917) (lf 4362575917)) (lf 7315693645) (lf 1080956280485314600)) (node (node (lf 30238650343447) (lf 7527172397661583638574) (lf 30238650343447) (lf 30238650343447)) (lf 4899528713) (lf 958521) (lf 7526956208386795044880)) (node (node (lf 125906229502117) (lf 8855355999663247949896) (lf 125906229502117) (lf 125906229502117)) (lf 5839052823) (lf 3506491) (lf 7084324427007554584600))) (node (node (node (lf 10134560903) (lf 8265042150715703230492) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025317) (lf 127554489745446) (lf 134702591025317) (lf 134702591025317)) (lf 1990819) (lf 864780748853870616)) (node (node (lf 9731956875) (lf 8265006128515753967656) (lf 9731956875) (lf 9731956875)) (lf 4362592311) (lf 1974385) (lf 98961684070435)) (node (node (lf 84122774184073) (lf 7896071253637961613364) (lf 84122774184073) (lf 84122774184073)) (lf 1679437) (lf 16107962560) (lf 783705505637187600)) (node (node (lf 1035923583015338118) (lf 81372987424776) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6510256153) (lf 3211609) (lf 864774695634255896))) (node (node (node (lf 84122371432581) (lf 774706002963824670) (lf 84122371432581) (lf 84122371432581)) (node (lf 93696104730989123407855638) (lf 134153572876356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7449927751) (lf 864780749122306076)) (node (node (lf 79724190736521) (lf 900814488306368556) (lf 79724190736521) (lf 79724190736521)) (lf 1441187619047702584) (lf 16577880243) (lf 105564055699520)) (node (node (lf 103364630315148) (lf 1008911876090232886) (lf 103364630315148) (lf 103364630315148)) (lf 1958087) (lf 3375377) (lf 8265042144118633463824)) (node (node (lf 1044936279962468516) (lf 134149546344456) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1728715) (lf 3211631) (lf 8265060162915189489688)))) (node (node (node (node (lf 1597579) (lf 6641602571436743295004) (lf 1597579) (lf 1597579)) (node (lf 8707709974640019669132) (lf 82472901722126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6510338079) (lf 3408255)) (node (node (lf 24740957921293) (lf 7896107270340352737310) (lf 24740957921293) (lf 24740957921293)) (node (lf 516139) (lf 127555697705016) (lf 516139) (lf 516139)) (lf 1080992019110461640) (lf 89620801552414)) (node (node (lf 99516339626131) (lf 8855446056262632734764) (lf 99516339626131) (lf 99516339626131)) (lf 1630279) (lf 7986667575) (lf 117660831105108)) (node (node (lf 1466531) (lf 8265042170506912530496) (lf 1466531) (lf 1466531)) (lf 15101141137) (lf 3211559) (lf 7379409281792660979736))) (node (node (node (lf 10000375941) (lf 900805692213346332) (lf 10000375941) (lf 10000375941)) (node (lf 16308920467) (lf 9076536757075279380502) (lf 16308920467) (lf 16308920467)) (lf 1925349) (lf 1008885487810928656)) (node (node (lf 112710479093893) (lf 7379481348182792060968) (lf 112710479093893) (lf 112710479093893)) (node (lf 4094074909) (lf 9003056044246666379320) (lf 4094074909) (lf 4094074909)) (lf 132507057627309) (lf 864785697394393132)) (node (node (lf 118207768879251) (lf 8855337970971087274030) (lf 118207768879251) (lf 118207768879251)) (lf 57729259970569) (lf 208914994790460) (lf 5829873768000938803216)) (node (node (lf 8412526040113556504708) (lf 8855401035659521736776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 135804116066455) (lf 3408193) (lf 8855211858086892765208))) (node (node (node (lf 11208351879) (lf 8265060165114212745244) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759972) (lf 1622086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7315693605) (lf 107212584943640)) (node (node (lf 10671497359) (lf 7896125290236420390952) (lf 10671497359) (lf 10671497359)) (lf 4228309039) (lf 132507192107241) (lf 1008905283517022260)) (node (node (lf 828746454143238280) (lf 8855337974269622157364) (lf 828746454143238280) (lf 828746454143238280)) (lf 12249124496039062568972) (lf 3195139) (lf 810727103401459728)) (node (node (lf 57727112241189) (lf 1114120) (lf 57727112241189) (lf 57727112241189)) (lf 794697) (lf 3318163) (lf 1080947480969265176))) (node (node (node (lf 92919001391241) (lf 7895990176750040891422) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825655861) (lf 134156257230956) (lf 3825655861) (lf 3825655861)) (lf 6912794663) (lf 918820090991370268)) (node (node (lf 1543675923) (lf 1008900880973873196) (lf 1543675923) (lf 1543675923)) (lf 12953575609) (lf 958579) (lf 1008911876090257472)) (node (node (lf 1302559) (lf 963880277192015926) (lf 1302559) (lf 1302559)) (lf 16040648847) (lf 3277077) (lf 5829873772398985314328)) (node (node (lf 1400875) (lf 7231790286609372577804) (lf 1400875) (lf 1400875)) (lf 6510321741) (lf 3408241) (lf 1080947480969510936))))) (node (node (node (node (node (lf 1106053) (lf 6346391615862070296604) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 108861046964236) (lf 11745452171) (lf 11745452171)) (lf 6241820701) (lf 3187075)) (node (node (lf 7379382255801213173892) (lf 900806791724974110) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4362543157) (lf 127554355527716) (lf 4362543157) (lf 4362543157)) (lf 16577847527) (lf 1008895937198424092)) (node (node (lf 14161207443) (lf 7527172396562072010796) (lf 14161207443) (lf 14161207443)) (lf 614467) (lf 7852433461) (lf 109956800512067)) (node (node (lf 122056462221454) (lf 1008918473160097846) (lf 122056462221454) (lf 122056462221454)) (lf 1679505) (lf 3473693) (lf 7084252369413516525592))) (node (node (node (lf 872488965) (lf 7895981168451274506268) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594852390) (lf 101164599672846) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1843423) (lf 734170311808974864)) (node (node (lf 86321394720907) (lf 8265060166213724373022) (lf 86321394720907) (lf 86321394720907)) (node (lf 1548459) (lf 130855037943876) (lf 1548459) (lf 1548459)) (lf 16040960235) (lf 774711505823563816)) (node (node (lf 6641530511650192507012) (lf 963865983540707374) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 15503909063) (lf 16577773782) (lf 1008923970718318659)) (node (node (lf 88255274414891845003001860) (lf 963875879145603136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 7852433477) (lf 3457327) (lf 8855148807692109463576))) (node (node (node (lf 13221798021) (lf 7379562406379015110684) (lf 13221798021) (lf 13221798021)) (node (lf 93091568025198314593337364) (lf 9076897045045469675542) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1990887) (lf 702645109250031640)) (node (node (lf 7527046280383705464964) (lf 810740297540993064) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953559221) (lf 9076897090125446414440) (lf 12953559221) (lf 12953559221)) (lf 1957999) (lf 810743601377476654)) (node (node (lf 118208171532423) (lf 8265105211006091182126) (lf 118208171532423) (lf 118208171532423)) (lf 15638012101) (lf 210014640652350) (lf 7379409277394614468624)) (node (node (lf 96218610196615) (lf 8855401037858544992332) (lf 96218610196615) (lf 96218610196615)) (lf 1108007568553853078) (lf 3162439) (lf 8264925054926368129048))) (node (node (node (lf 22541666230281) (lf 8855446047466539712540) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339772698647) (lf 2015350) (lf 31339772698647) (lf 31339772698647)) (lf 15638241445) (lf 756694358065217564)) (node (node (lf 6420178585566483398790) (lf 783720898799976492) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 516127) (lf 16175177961) (lf 117660831105078)) (node (node (lf 101165338624136) (lf 1008905279020630068) (lf 101165338624136) (lf 101165338624136)) (lf 13758931085) (lf 3449251) (lf 1008885487811084304)) (node (node (lf 57728185999369) (lf 135249057988616) (lf 57728185999369) (lf 57728185999369)) (lf 761931) (lf 3514795) (lf 8855301930079440338968)))) (node (node (node (node (lf 1597573) (lf 7895918118056491204636) (lf 1597573) (lf 1597573)) (node (lf 11068532865973856059404) (lf 7305658327697637818380) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 15101305037) (lf 3416479)) (node (node (lf 7379454317793767399556) (lf 1080950779504148510) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 106115288703129) (lf 101166210285606) (lf 106115288703129) (lf 106115288703129)) (lf 7584161865) (lf 810737553727979550)) (node (node (lf 46731190542357) (lf 918828887621337132) (lf 46731190542357) (lf 46731190542357)) (lf 1663171) (lf 16443654324) (lf 1080973874818842696)) (node (node (lf 303139) (lf 131948912214070) (lf 303139) (lf 303139)) (lf 1974497) (lf 3408159) (lf 8264843990133075312664))) (node (node (node (lf 2483134469) (lf 7895990175650529263644) (lf 2483134469) (lf 2483134469)) (node (lf 1071952929991475342) (lf 1212436) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1826975) (lf 774708755769425936)) (node (node (lf 112711552835723) (lf 8265105202209998159902) (lf 112711552835723) (lf 112711552835723)) (node (lf 104466222563498) (lf 129755660517446) (lf 104466222563498) (lf 104466222563498)) (lf 7584194637) (lf 918826693899681832)) (node (node (lf 810733704834072708) (lf 864786791604420654) (lf 810733704834072708) (lf 810733704834072708)) (lf 57729259987013) (lf 7986815033) (lf 6641512492847125954576)) (node (node (lf 99517145063557) (lf 918844280784126024) (lf 99517145063557) (lf 99517145063557)) (lf 102762974726246480931749908) (lf 3424567) (lf 6420241640352802766872))) (node (node (node (lf 2617368583) (lf 7527172387765978988572) (lf 2617368583) (lf 2617368583)) (node (lf 103916265447589) (lf 135250937036836) (lf 103916265447589) (lf 103916265447589)) (lf 1925315) (lf 783715955561054232)) (node (node (lf 25840603766799) (lf 1080956277062287400) (lf 25840603766799) (lf 25840603766799)) (lf 12685058205) (lf 16175194287) (lf 98966985687092)) (node (node (lf 1677893641) (lf 1080962874132054068) (lf 1677893641) (lf 1677893641)) (lf 1044945627757707400) (lf 1966304) (lf 7379472327789397770256)) (node (node (lf 1035923583082487970) (lf 1080987063388209236) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 794711) (lf 3457357) (lf 7896017195049270280216))) (node (node (node (lf 92918464454791) (lf 8855193846986918133790) (lf 92918464454791) (lf 92918464454791)) (node (lf 65424633258007) (lf 135252279214136) (lf 65424633258007) (lf 65424633258007)) (lf 15369543845) (lf 878300893853155356)) (node (node (lf 149534722342924) (lf 810742496564248620) (lf 149534722342924) (lf 149534722342924)) (lf 1581121) (lf 7986913395) (lf 123158389325878)) (node (node (lf 1279072875734867980) (lf 900825483422728246) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 1663175) (lf 3178761) (lf 8265006115321614434320)) (node (node (lf 128104447385737) (lf 127552476479496) (lf 128104447385737) (lf 128104447385737)) (lf 1810643) (lf 3228003) (lf 8855337958876459368472)))) (node (node (node (node (lf 1597575) (lf 7895963154052764991516) (lf 1597575) (lf 1597575)) (node (lf 1062952877763674276) (lf 134149814779916) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1826911) (lf 3539325)) (node (node (lf 909820592747806859) (lf 8265006123018195828766) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 101716906541208) (lf 134151559610406) (lf 101716906541208) (lf 101716906541208)) (lf 132506789388457) (lf 900827138461597726)) (node (node (lf 83418980840614172431630340) (lf 1008900880974118956) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 918844288368394372) (lf 7986896951) (lf 963882481382768716)) (node (node (lf 1351843) (lf 7527172407557188288576) (lf 1351843) (lf 1351843)) (lf 15101173905) (lf 3178789) (lf 6641539518842936737816))) (node (node (node (lf 10000343173) (lf 810733700471226396) (lf 10000343173) (lf 10000343173)) (node (lf 3691421747) (lf 9002839851673342902292) (lf 3691421747) (lf 3691421747)) (lf 1843421) (lf 918841536031588368)) (node (node (lf 112710479126669) (lf 774711500521963560) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362575901) (lf 134155988795496) (lf 4362575901) (lf 4362575901)) (lf 7315497005) (lf 783720904101576748)) (node (node (lf 47832447049751) (lf 900815588623450158) (lf 47832447049751) (lf 47832447049751)) (lf 57729259986953) (lf 860217) (lf 684626313834856464)) (node (node (lf 6641602578041397330052) (lf 1008916274136907848) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7986667543) (lf 3522875) (lf 7527046284777389129752))) (node (node (node (lf 11208302727) (lf 8855337961075482624028) (lf 11208302727) (lf 11208302727)) (node (lf 134702591025301) (lf 135251071254566) (lf 134702591025301) (lf 134702591025301)) (lf 8929278100447367282850) (lf 918841536568459288)) (node (node (lf 87420906365063) (lf 900812290088566824) (lf 87420906365063) (lf 87420906365063)) (lf 4362592303) (lf 202317723713644) (lf 98966985932852)) (node (node (lf 101715094462613) (lf 8265006135112823734324) (lf 101715094462613) (lf 101715094462613)) (lf 59928551661581) (lf 16107962560) (lf 8264925050528321617936)) (node (node (lf 1384489) (lf 82472499068936) (lf 1384489) (lf 1384489)) (lf 696393) (lf 3359067) (lf 918817891968008216))) (node (node (node (lf 92918464454789) (lf 8264916051025648255006) (lf 92918464454789) (lf 92918464454789)) (node (lf 1515577) (lf 127556637229126) (lf 1515577) (lf 1515577)) (lf 7449927719) (lf 900809546141335580)) (node (node (lf 9731940489) (lf 918828887084285996) (lf 9731940489) (lf 9731940489)) (lf 175926223028284) (lf 16309182643) (lf 105558753960000)) (node (node (lf 120956816359564) (lf 1080969471201902646) (lf 120956816359564) (lf 120956816359564)) (lf 1630351) (lf 3408145) (lf 8855337954478412857360)) (node (node (lf 1044928033423917192) (lf 135249057988616) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 122060556353738) (lf 3244399) (lf 8855355973274968883224)))) (node (node (node (node (lf 1335443) (lf 774704901438930972) (lf 1335443) (lf 1335443)) (node (lf 1062952877763625100) (lf 1163278) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 778327) (lf 3441023)) (node (node (lf 42333143965709) (lf 8265042151815214858270) (lf 42333143965709) (lf 42333143965709)) (node (lf 417835) (lf 134152767569976) (lf 417835) (lf 417835)) (lf 1080992019110461608) (lf 86867056287774)) (node (node (lf 86321931657349) (lf 810743596075876398) (lf 86321931657349) (lf 86321931657349)) (lf 12027736542807803314182) (lf 7986667575) (lf 123151745450051)) (node (node (lf 1351717) (lf 8855337980866691924032) (lf 1351717) (lf 1351717)) (lf 16174882961) (lf 3326247) (lf 7526983234382605828120))) (node (node (node (lf 11074117765) (lf 85767544553500) (lf 11074117765) (lf 11074117765)) (node (lf 1089970077883973778) (lf 91269531746326) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1990885) (lf 1008913528579162128)) (node (node (lf 112711552835717) (lf 7895990182247599030312) (lf 112711552835717) (lf 112711552835717)) (node (lf 499765) (lf 9076843020541638803512) (lf 499765) (lf 499765)) (lf 1080994218402152652) (lf 900827139401121836)) (node (node (lf 87421443301511) (lf 918829987132964910) (lf 87421443301511) (lf 87421443301511)) (lf 7047028745) (lf 208914994659388) (lf 6641530507245635469328)) (node (node (lf 1368103) (lf 963882476215369804) (lf 1368103) (lf 1368103)) (lf 1108007568553951430) (lf 3506497) (lf 783709901670432792))) (node (node (node (lf 11208417415) (lf 963856087936303132) (lf 11208417415) (lf 11208417415)) (node (lf 9002857885867424759956) (lf 1900648) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6778560549) (lf 1008895936929988632)) (node (node (lf 11745239183) (lf 8265060171711282511912) (lf 11745239183) (lf 11745239183)) (lf 4228309023) (lf 16175194349) (lf 1008913530995081268)) (node (node (lf 84122707067016) (lf 918833285667848244) (lf 84122707067016) (lf 84122707067016)) (lf 12249124504285601153036) (lf 3219847) (lf 8264952072126085890064)) (node (node (lf 31338833174537) (lf 101164197019656) (lf 31338833174537) (lf 31338833174537)) (lf 794649) (lf 3375457) (lf 7379562404179991855128))) (node (node (node (lf 110511187435657) (lf 8264925058224903012382) (lf 110511187435657) (lf 110511187435657)) (node (lf 35737953558553) (lf 135255768875116) (lf 35737953558553) (lf 35737953558553)) (lf 16040927463) (lf 918841536836894748)) (node (node (lf 10134659219) (lf 1080958476085542956) (lf 10134659219) (lf 10134659219)) (lf 12953559225) (lf 7852679221) (lf 1008913531800387648)) (node (node (lf 1288063580368977934) (lf 1008916274136809526) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 1071978770662473870) (lf 3211543) (lf 6346382606463792283672)) (node (node (lf 3154485291) (lf 7305577262904345001996) (lf 3154485291) (lf 3154485291)) (lf 794717) (lf 3482023) (lf 8265105198911463276568))))) (node (node (node (node (node (lf 1138821) (lf 711654506655629340) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 129751768203276) (lf 1417261) (lf 1417261)) (lf 761933) (lf 3219847)) (node (node (lf 7379454313395251101828) (lf 86867056181278) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3825639449) (lf 134151425392676) (lf 3825639449) (lf 3825639449)) (lf 16040911015) (lf 1080949679992627228)) (node (node (lf 945853788350218387) (lf 900814489111822380) (lf 945853788350218387) (lf 945853788350218387)) (lf 680003) (lf 7852433461) (lf 109964249694280)) (node (node (lf 122058542669974) (lf 1080976068271767606) (lf 122058542669974) (lf 122058542669974)) (lf 1843401) (lf 3490077) (lf 7379400274593406222360))) (node (node (node (lf 1409359877) (lf 8264916049926136627228) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594852366) (lf 107761669537806) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 15101321375) (lf 878287698908119056)) (node (node (lf 95117487743115) (lf 963857187447930910) (lf 95117487743115) (lf 95117487743115)) (node (lf 1564851) (lf 134153572876356) (lf 1564851) (lf 1564851)) (lf 1941613) (lf 783718705078321192)) (node (node (lf 702645114753925252) (lf 1008901980485500974) (lf 702645114753925252) (lf 702645114753925252)) (lf 14430036103) (lf 135805928259798) (lf 5756068777307456864272)) (node (node (lf 88255274414894044026257412) (lf 1008911876090396736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 5704818709) (lf 3375413) (lf 7379454317788934766616))) (node (node (node (lf 1006706695) (lf 864776895999770652) (lf 1006706695) (lf 1006706695)) (node (lf 93091568025196665124454420) (lf 1343524) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1892547) (lf 711652308504789016)) (node (node (lf 7527046286980976582794) (lf 8264952085320225423400) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 12953559213) (lf 7584210991) (lf 95668450803758)) (node (node (lf 711652314142883974) (lf 8855401021365870575662) (lf 711652314142883974) (lf 711652314142883974)) (lf 13490495625) (lf 210014640521278) (lf 8264852992934283558928)) (node (node (lf 127005338443943) (lf 8855446073854818779212) (lf 127005338443943) (lf 127005338443943)) (lf 9076798001593970114710) (lf 3211591) (lf 8855220865286147522584))) (node (node (node (lf 40133852274697) (lf 6641584558137745408030) (lf 40133852274697) (lf 40133852274697)) (node (lf 65424767508519) (lf 108863999754296) (lf 65424767508519) (lf 65424767508519)) (lf 15906676901) (lf 774708756574732316)) (node (node (lf 1187857) (lf 8264925065921484406828) (lf 1187857) (lf 1187857)) (lf 12953575599) (lf 16175177961) (lf 123151745204259)) (node (node (lf 1286173) (lf 1080962874132299828) (lf 1286173) (lf 1286173)) (lf 14832738445) (lf 3482023) (lf 1080943082922754064)) (node (node (lf 101716168335525) (lf 91268592222216) (lf 101716168335525) (lf 101716168335525)) (lf 778315) (lf 3539297) (lf 900803493995544600)))) (node (node (node (node (lf 1138823) (lf 8264852999531353325596) (lf 1138823) (lf 1138823)) (node (lf 95119232770189) (lf 107761535320076) (lf 95119232770189) (lf 95119232770189)) (lf 15101304989) (lf 3441021)) (node (node (lf 1006739467) (lf 7379562407478526738462) (lf 1006739467) (lf 1006739467)) (node (lf 101716973658265) (lf 107763280150566) (lf 101716973658265) (lf 101716973658265)) (lf 7584161833) (lf 810734798842003486)) (node (node (lf 46732801155093) (lf 7896125292435443646508) (lf 46732801155093) (lf 46732801155093)) (lf 1728707) (lf 134706416615604) (lf 112161125466188)) (node (node (lf 319523) (lf 1008923970718318646) (lf 319523) (lf 319523)) (lf 1843345) (lf 3473695) (lf 8855139800492854706200))) (node (node (node (lf 4630683653) (lf 8264925057125391384604) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260750) (lf 101165002326036) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1843297) (lf 810737552788455440)) (node (node (lf 86321394720901) (lf 8855401012569777553438) (lf 86321394720901) (lf 86321394720901)) (node (lf 1548349) (lf 130855172161606) (lf 1548349) (lf 1548349)) (lf 7584194605) (lf 963877533915988008)) (node (node (lf 810733705035423876) (lf 7896071250339426730030) (lf 810733705035423876) (lf 810733705035423876)) (lf 40136939708425) (lf 974905) (lf 684626311821590544)) (node (node (lf 125906229469349) (lf 7896125307828606435400) (lf 125906229469349) (lf 125906229469349)) (lf 1761367) (lf 3359035) (lf 6641602569237720039448))) (node (node (node (lf 4765048839) (lf 900805693018800156) (lf 4765048839) (lf 4765048839)) (node (lf 103916265447573) (lf 1359910) (lf 103916265447573) (lf 103916265447573)) (lf 1925283) (lf 810737553325326360)) (node (node (lf 9961448974183116652550) (lf 7379562412976084877352) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 12684992669) (lf 16040911023) (lf 864790095440904244)) (node (node (lf 3825410069) (lf 7379562419573154644020) (lf 3825410069) (lf 3825410069)) (lf 1679563) (lf 1966272) (lf 774698306382430224)) (node (node (lf 8486285992611741450374) (lf 76974940848136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 712777) (lf 3490125) (lf 8264952076524132401176))) (node (node (node (lf 92919001325703) (lf 774706000950558750) (lf 92919001325703) (lf 92919001325703)) (node (lf 65424633159703) (lf 108864805060676) (lf 65424633159703) (lf 65424633159703)) (lf 1892455) (lf 89620667088924)) (node (node (lf 149534722342920) (lf 8264952087519248678956) (lf 149534722342920) (lf 149534722342920)) (lf 1441187619047702584) (lf 16577896691) (lf 131952334995510)) (node (node (lf 10478164998020038557708) (lf 105558753935414) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1663119) (lf 3211529) (lf 7527172381168909221904)) (node (node (lf 128105521160329) (lf 129751499767816) (lf 128105521160329) (lf 128105521160329)) (lf 1810635) (lf 3309923) (lf 918817892505059352)))) (node (node (node (node (lf 1204363) (lf 8264898035527627112476) (lf 1204363) (lf 1204363)) (node (lf 1062944631225090188) (lf 9076897039547911536652) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6510338135) (lf 3359103)) (node (node (lf 1155085) (lf 7527172388865490616350) (lf 1155085) (lf 1155085)) (node (lf 516157) (lf 135251071254566) (lf 516157) (lf 516157)) (lf 128108474212521) (lf 918821190502998046)) (node (node (lf 86321931657363) (lf 1080958476085788716) (lf 86321931657363) (lf 86321931657363)) (lf 8412634141899923931268) (lf 974935) (lf 963882483530252364)) (node (node (lf 1368227) (lf 900825484228100160) (lf 1368227) (lf 1368227)) (lf 16174915729) (lf 3195173) (lf 711652307632373784))) (node (node (node (lf 11074084997) (lf 7896017197248293535772) (lf 11074084997) (lf 11074084997)) (node (lf 12148170899) (lf 1228822) (lf 12148170899) (lf 12148170899)) (lf 106994141370981130044981282) (lf 89619862028304)) (node (node (lf 112711552868493) (lf 8264916056523206393896) (lf 112711552868493) (lf 112711552868493)) (node (lf 532541) (lf 130857722298476) (lf 532541) (lf 532541)) (lf 132507057873069) (lf 810742501865848876)) (node (node (lf 84023517546404981246148614) (lf 7896107279136445759534) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 7047028805) (lf 1693418338862825528) (lf 8264825971336519286800)) (node (node (lf 8412490009117514285188) (lf 1080973869248577608) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 135804116164807) (lf 3350935) (lf 7895981166252251250712))) (node (node (node (lf 13355786375) (lf 918820091528314908) (lf 13355786375) (lf 13355786375)) (node (lf 134702859460757) (lf 1507384) (lf 134702859460757) (lf 134702859460757)) (lf 7047258181) (lf 89620398899224)) (node (node (lf 9731956871) (lf 8265042157312772997160) (lf 9731956871) (lf 9731956871)) (lf 4362592287) (lf 202317723713640) (lf 107214463991860)) (node (node (lf 101715094462601) (lf 900818887158333492) (lf 101715094462601) (lf 101715094462601)) (lf 12249124504285601153092) (lf 16107962560) (lf 7379508356586416799760)) (node (node (lf 31338833174565) (lf 90169080578056) (lf 31338833174565) (lf 31338833174565)) (lf 5704851481) (lf 3391835) (lf 963853888912801816))) (node (node (node (lf 92919001325701) (lf 7379481342685233922078) (lf 92919001325701) (lf 92919001325701)) (node (lf 35737953558581) (lf 129755660517446) (lf 35737953558581) (lf 35737953558581)) (lf 7986798663) (lf 900805692213452828)) (node (node (lf 79724123619464) (lf 94563637575724) (lf 79724123619464) (lf 79724123619464)) (lf 175926223028280) (lf 1108019665060905138) (lf 107215269298240)) (node (node (lf 120958896808084) (lf 918844280247222326) (lf 120958896808084) (lf 120958896808084)) (lf 1826959) (lf 3457297) (lf 918813494458548240)) (node (node (lf 1044936279962468488) (lf 6124985642184786214924) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1810525) (lf 3285391) (lf 963853888913047576)))) (node (node (node (node (lf 1597587) (lf 7084324429206577840156) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 108861181181966) (lf 1433647) (lf 1433647)) (lf 6376054815) (lf 3473791)) (node (node (lf 42334217707533) (lf 8855337962174994251806) (lf 42334217707533) (lf 42334217707533)) (node (lf 1414164371881738282) (lf 135252279214136) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1080992019110232232) (lf 963877533244899358)) (node (node (lf 99516339658901) (lf 8264952088618760306734) (lf 99516339658901) (lf 99516339658901)) (lf 98531217821732469624815622) (lf 135805928259798) (lf 123158389325908)) (node (node (lf 29140078370853) (lf 918839882737614912) (lf 29140078370853) (lf 29140078370853)) (lf 1080987069563076752) (lf 3391789) (lf 711652309645639704))) (node (node (node (lf 13221601413) (lf 963856087936057372) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 101165136543766) (lf 1482805) (lf 1482805)) (lf 1876163) (lf 1080943082922860560)) (node (node (lf 112711552966797) (lf 8264925063722461151272) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094009373) (lf 9003074058645175894072) (lf 4094009373) (lf 4094009373)) (lf 1080994218402152620) (lf 94568939421740)) (node (node (lf 118208171548823) (lf 7896125293534955274286) (lf 118208171548823) (lf 118208171548823)) (lf 128106595147973) (lf 208914457788476) (lf 7379400270195359711248)) (node (node (lf 30239724216359) (lf 1008918473160163404) (lf 30239724216359) (lf 30239724216359)) (lf 999917328870719638) (lf 3522881) (lf 7527055291976643887128))) (node (node (node (lf 13356032135) (lf 1008892084881096732) (lf 13356032135) (lf 13356032135)) (node (lf 9002839869819446395028) (lf 1933420) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15906709733) (lf 1008889885857701912)) (node (node (lf 10671480971) (lf 1008898681950863400) (lf 10671480971) (lf 10671480971)) (lf 516151) (lf 16175194345) (lf 1080962877555081268)) (node (node (lf 101165338640532) (lf 8265060178308352278580) (lf 101165338640532) (lf 101165338640532)) (lf 12249124504285601103884) (lf 3227907) (lf 900799095143579664)) (node (node (lf 57728185999399) (lf 107761266884616) (lf 57728185999399) (lf 57728185999399)) (lf 598041) (lf 3408225) (lf 7527136356769936703512))) (node (node (node (lf 110512261177481) (lf 7379508364282998194206) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362543159) (lf 135256305746036) (lf 4362543159) (lf 4362543159)) (lf 16577798375) (lf 89620667334684)) (node (node (lf 12013707411) (lf 864785692092792876) (lf 12013707411) (lf 12013707411)) (lf 106115624304824) (lf 958549) (lf 918844280247222339)) (node (node (lf 1288081174635470870) (lf 1080973869248479286) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 1679561) (lf 3375389) (lf 6420169582758764707864)) (node (node (lf 11745468587) (lf 90169349013516) (lf 11745468587) (lf 11745468587)) (lf 6510321693) (lf 3252619) (lf 8855401009271242670104))))) (node (node (node (node (node (lf 1204357) (lf 7379409283991684235292) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 134149814779916) (lf 59926403915789) (lf 59926403915789)) (lf 6241755165) (lf 3375485)) (node (node (lf 7379454317793297612932) (lf 963857187447685150) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4362543129) (lf 9076689887159191650340) (lf 4362543129) (lf 4362543129)) (lf 16577781927) (lf 756694358199435294)) (node (node (lf 1220629) (lf 8265042159511796252716) (lf 1220629) (lf 1220629)) (lf 1614019) (lf 16443654372) (lf 963880277192015939)) (node (node (lf 122058542669966) (lf 117653516222518) (lf 122058542669966) (lf 122058542669966)) (lf 1974473) (lf 3522845) (lf 7526974227183351070744))) (node (node (node (lf 2483101701) (lf 7379481341585722294300) (lf 2483101701) (lf 2483101701)) (node (lf 855780147877691534) (lf 127552879132686) (lf 855780147877691534) (lf 855780147877691534)) (lf 1827031) (lf 878288798419763216)) (node (node (lf 95118293049483) (lf 1008893184392724510) (lf 95118293049483) (lf 95118293049483)) (node (lf 1564843) (lf 135253084520516) (lf 1564843) (lf 1564843)) (lf 7315742797) (lf 810740302842593320)) (node (node (lf 810733705035423890) (lf 1080959575597170734) (lf 810733705035423890) (lf 810733705035423890)) (lf 1646665) (lf 974965) (lf 5829855753602429288464)) (node (node (lf 99517413531813) (lf 8265105220901695832128) (lf 99517413531813) (lf 99517413531813)) (lf 7852433429) (lf 3424565) (lf 7895963151853741735960))) (node (node (node (lf 2617319431) (lf 7896071240443822080028) (lf 2617319431) (lf 2617319431)) (node (lf 101716973740197) (lf 107763145932836) (lf 101716973740197) (lf 101716973740197)) (lf 1892515) (lf 756694357796782104)) (node (node (lf 7527046286980976582788) (lf 92364614320168) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 12953559197) (lf 13503521126143666995246) (lf 107214061338670)) (node (node (lf 963853893275631750) (lf 98961684086836) (lf 963853893275631750) (lf 963853893275631750)) (lf 128106595131529) (lf 210014103650366) (lf 756683907872915472)) (node (node (lf 127005338427527) (lf 1008923970718318676) (lf 127005338427527) (lf 127005338427527)) (lf 6510272597) (lf 3375437) (lf 7527082313574408159256))) (node (node (node (lf 79790579942186610048679940) (lf 7379454321087469649950) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 65424767508503) (lf 127555697705016) (lf 65424767508503) (lf 65424767508503)) (lf 16443547845) (lf 878297595318222876)) (node (node (lf 9346855575561) (lf 7379508371979579588652) (lf 9346855575561) (lf 9346855575561)) (lf 12953575583) (lf 1974509) (lf 123156241842230)) (node (node (lf 1279055281468375052) (lf 8265105214304626065460) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 15906480269) (lf 3514795) (lf 7379562399781945344016)) (node (node (lf 128105521160359) (lf 107761266884616) (lf 128105521160359) (lf 128105521160359)) (lf 1558297154291384394) (lf 3162467) (lf 7896107267041817853976)))) (node (node (node (node (lf 1204359) (lf 756690502929416220) (lf 1204359) (lf 1204359)) (node (lf 130303739125925) (lf 108861046964236) (lf 130303739125925) (lf 130303739125925)) (lf 14832738461) (lf 3473789)) (node (node (lf 9597722763) (lf 864777995511398430) (lf 9597722763) (lf 9597722763)) (node (lf 106115288604825) (lf 108862791794726) (lf 106115288604825) (lf 106115288604825)) (lf 62129453998121) (lf 89620801306654)) (node (node (lf 29139004465157) (lf 8265060173910305767468) (lf 29139004465157) (lf 29139004465157)) (lf 97926681115941660810297348) (lf 16443539636) (lf 112155823800387)) (node (node (lf 352291) (lf 1080981565829988406) (lf 352291) (lf 352291)) (lf 1974417) (lf 3490079) (lf 6346391613663047041048))) (node (node (node (lf 4630814725) (lf 7379508363183486566428) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664227982) (lf 107762072190996) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 193520556818524) (lf 89619861782544)) (node (node (lf 95117487743109) (lf 8855446048566051340318) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362575925) (lf 134153707094086) (lf 4362575925) (lf 4362575925)) (lf 62129722466349) (lf 1008913530189774888)) (node (node (lf 1237015) (lf 8265006131814288850990) (lf 1237015) (lf 1237015)) (lf 7047028807) (lf 958569) (lf 7379382255796850196496)) (node (node (lf 99517413499013) (lf 8265060189303468556360) (lf 99517413499013) (lf 99517413499013)) (lf 7986667591) (lf 3391803) (lf 774702702415675416))) (node (node (node (lf 9597689991) (lf 7896107269240841109532) (lf 9597689991) (lf 9597689991)) (node (lf 101716973625493) (lf 101166210285606) (lf 101716973625493) (lf 101716973625493)) (lf 1990851) (lf 89620398653464)) (node (node (lf 87420906365067) (lf 864783493069537320) (lf 87420906365067) (lf 87420906365067)) (lf 1564735) (lf 1080995317913796782) (lf 900818892459933748)) (node (node (lf 3825410057) (lf 864790090139303988) (lf 3825410057) (lf 3825410057)) (lf 1663115) (lf 1835200) (lf 8264916043329066860560)) (node (node (lf 1035920284480454790) (lf 78074452492296) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 794709) (lf 3375445) (lf 8855247886883911794712))) (node (node (node (lf 110511187370119) (lf 7379472335485979164702) (lf 110511187370119) (lf 110511187370119)) (node (lf 93696104730989123407855654) (lf 127556503011396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7986864231) (lf 107212853133340)) (node (node (lf 149534722326536) (lf 8855247897879028072492) (lf 149534722326536) (lf 149534722326536)) (lf 1441187619047702584) (lf 16443662547) (lf 900825483422752832)) (node (node (lf 103914386137229) (lf 963875879145439286) (lf 103914386137229) (lf 103914386137229)) (lf 1827015) (lf 3244303) (lf 900799095949033488)) (node (node (lf 828755251310133384) (lf 130851011411976) (lf 828755251310133384) (lf 828755251310133384)) (lf 1827027) (lf 3342691) (lf 7896125281440327368728)))) (node (node (node (node (lf 1335435) (lf 8855193845887406506012) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674252) (lf 82472901722126) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 794719) (lf 3383707)) (node (node (lf 15944059559947) (lf 900806792530427934) (lf 15944059559947) (lf 15944059559947)) (node (lf 499755) (lf 9076897053841562697766) (lf 499755) (lf 499755)) (lf 132506789159081) (lf 918841536971112478)) (node (node (lf 99516071190675) (lf 8855401020266358947884) (lf 99516071190675) (lf 99516071190675)) (lf 1026930679425286276) (lf 974903) (lf 117653516222531)) (node (node (lf 1400995) (lf 7896107289032050409536) (lf 1400995) (lf 1400995)) (lf 16175079625) (lf 3162407) (lf 7084261376612771282968))) (node (node (node (lf 13221568645) (lf 8264952078723155656732) (lf 13221568645) (lf 13221568645)) (node (lf 16308936883) (lf 7305649325995941199894) (lf 16308936883) (lf 16308936883)) (lf 1892581) (lf 107212048072720)) (node (node (lf 95118293049477) (lf 6641611585233067819048) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094074925) (lf 135256305746036) (lf 4094074925) (lf 4094074925)) (lf 132507057823917) (lf 94568939175980)) (node (node (lf 87421443301523) (lf 8265042160611307880494) (lf 87421443301523) (lf 87421443301523)) (lf 4899512329) (lf 208914994790492) (lf 8855121781696298680336)) (node (node (lf 8412526037914533249156) (lf 8265105225299742343240) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 118211661586583) (lf 3375425) (lf 8264916047727113371672))) (node (node (node (lf 10134610055) (lf 7896125283639350624284) (lf 10134610055) (lf 10134610055)) (node (lf 6936804533563976614036) (lf 1605700) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7852630117) (lf 83568521404440)) (node (node (lf 96217938927759) (lf 8855337967672552390696) (lf 96217938927759) (lf 96217938927759)) (lf 532543) (lf 202317723697256) (lf 963869287243235380)) (node (node (lf 101715094446217) (lf 8265042163909842763828) (lf 101715094446217) (lf 101715094446217)) (lf 12249052438445024641036) (lf 3187075) (lf 7527082309176361648144)) (node (node (lf 22542605918217) (lf 91268592222216) (lf 22542605918217) (lf 22542605918217)) (lf 696345) (lf 3473755) (lf 1008889885857595416))) (node (node (node (lf 110511187370117) (lf 783713202218582046) (lf 110511187370117) (lf 110511187370117)) (node (lf 31339772813337) (lf 134155988795496) (lf 31339772813337) (lf 31339772813337)) (lf 7986798631) (lf 900827138327379996)) (node (node (lf 1204243) (lf 963864884029079596) (lf 1204243) (lf 1204243)) (lf 175926223011896) (lf 2007157) (lf 1008911880586788928)) (node (node (lf 120958896808076) (lf 109956800512054) (lf 120958896808076) (lf 120958896808076)) (lf 1958031) (lf 3490065) (lf 1008885487811330064)) (node (node (lf 1044936279962452104) (lf 81373255860236) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 6510321749) (lf 3375473) (lf 1008889885857841176)))) (node (node (node (node (lf 7158066364012550996100) (lf 7379472334386467536924) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 127552879132686) (lf 61026049777679) (lf 61026049777679)) (lf 778271) (lf 3506559)) (node (node (lf 42333143932933) (lf 918821191039942686) (lf 42333143932933) (lf 42333143932933)) (node (lf 1564861) (lf 108864805060676) (lf 1564861) (lf 1564861)) (lf 1080992018976014504) (lf 1008893184392585246)) (node (node (lf 99516071190661) (lf 900815587817996334) (lf 99516071190661) (lf 99516071190661)) (lf 12027736550504384708614) (lf 16577872102) (lf 131948912214083)) (node (node (lf 88253503491431971867082756) (lf 7896125303430559924288) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16309215443) (lf 3457325) (lf 7895918115857467949080))) (node (node (node (lf 11074183301) (lf 1008892084880850972) (lf 11074183301) (lf 11074183301)) (node (lf 64325255864357) (lf 135249997512726) (lf 64325255864357) (lf 64325255864357)) (lf 1876131) (lf 1080971122617221136)) (node (node (lf 6346382602072256233604) (lf 810740295527727144) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 499757) (lf 9076897063737167347768) (lf 499757) (lf 499757)) (lf 1080994218401956012) (lf 963864889196724268)) (node (node (lf 118207768879239) (lf 963865983540953134) (lf 118207768879239) (lf 118207768879239)) (lf 110514274869385) (lf 1711431637323710524) (lf 8264843985735028801552)) (node (node (lf 88859811084653856798556166) (lf 1080976068271833164) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1108007568553951382) (lf 3547567) (lf 783709903683698712))) (node (node (node (lf 7305658333200028598407) (lf 8265105201110486532124) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9002857884217955877012) (lf 1949806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 16443580645) (lf 711654507528044572)) (node (node (lf 10671480967) (lf 8855401018067335692328) (lf 10671480967) (lf 10671480967)) (lf 4228243487) (lf 16175194345) (lf 5637693494)) (node (node (lf 828746454143238280) (lf 8855355988668131672116) (lf 828746454143238280) (lf 828746454143238280)) (lf 13758980237) (lf 3260675) (lf 79170474786832)) (node (node (lf 57727112241161) (lf 108860778528776) (lf 57727112241161) (lf 57727112241161)) (lf 12691792315561036808216) (lf 3473761) (lf 7896071238244798824472))) (node (node (node (lf 110512261243017) (lf 810734799982854174) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825655849) (lf 91270471270436) (lf 3825655849) (lf 3825655849)) (lf 15638257863) (lf 963856087935901724)) (node (node (lf 14161191059) (lf 7896071249239915102252) (lf 14161191059) (lf 14161191059)) (lf 565315) (lf 958517) (lf 918844288233209928)) (node (node (lf 1288081174635470862) (lf 112155823800374) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 1843405) (lf 3391773) (lf 6641530511643681980440)) (node (node (lf 11611234443) (lf 1146892) (lf 11611234443) (lf 11611234443)) (lf 6241820749) (lf 3424633) (lf 8855446045267516456984))))))
set_option maxRecDepth 524288 in
private def p15733 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x186a5b8c40d1471146e28d854496df0b7428b854496db2db41ab43ff856e0ffc050816d822205b25b6c5cb0b0517362e6861096d7183c2e5835a96d302c40bb4b678422080425d4b65881a2c8a5b1c40d02ed2b8e2ba858c8b9f015c57143ab8b5e173c1d540fd81fa08ea5a6c03b0369137e26f84c0969310a40c34b4380b6073a593c0fb049e04a21a1c20d055500f6230834300790f9e1ad85cb07cd122622f8498839b12240e64b0985922c02575c13902092a1e16282fd054e085a541c03706252a060288155010106ce01a81b294ff109c1dd41a38b2a068a534c11d0596103c0ba4553885a154a30bc3b10c2d28de22084ba8c17182c51b44d988f6117426c849a8543170c18d40cd8542033251cc2c702e9185e1d78a388af308d4082455d8af22a02150c2a10ab9182e1d883b3150d156604685588c0311842e045fb8856060a2f7c3cb07b61f9a27ac4f508a517b6051801e8bd710940c345799506077453f40018af200022f1c42b030d049e1fe81268bc3121c28f42f7857a0bda2ecc2bf16c5127e24f8a688b7f106c5a641a5831606920cfc18b033d068e0c581a2863f0c0418f402d866a00b22c3c5bf0b0d175e2f185e08b9b178c2e645618bb215822e5c5fb0b9515d62fd85748b4f18042d3455f8c16157a14ec60b0539172630585c88b5f185c2d744358bde10d22eac5ed0869174e2f5843487cf175c1f345af8ba60f9a2afc5d507cd0a762d7829c8003157c000455d8aba00022b0c561000100ae22c802a8637013418d45f5860e2d222dac2e5161111ae183846a839b06540e641cb832a072a0dcc193037106de0c981b6836b064c0da41c9832a0722189c307062508ee0cc823a8367064c0d945b185822baa22ac05b0be50a8e02e85f480870c1c021421b803e11140e64215842a0a8c10d402d805a11522c2c585053a178c2d8459b8b6a166a516c417164d18161f883c48bfb065424381ca8be706545a1445585fe115451642ed95fa0bb20dfc18d043e06fa187c2ff061d07060c681c08be3016c0e845e9898e10d42f886050bd10c5e2fe85f2807b0c1c01e83168b5b185c2d6829c867b11fc19e4b2d8592097a285c1950a15021e0a880868b830c1c18b424d87e20eea124c24d04920aaa241cb5f16c10cf6230833c839f06540e7433d867a126223ac57f0b150c761808475075e0c72224c5c10b890f0e2418b110892133a1e0c3c107de0f0a516c3a5061d15be01880f10a450a862fe856e84c3001c001814484bb0984150825c8a1f109c19083ba8a17017459644c18686118424c414f829e052c51644bf8a1e10ec2854439898210e425f4b63880a02745a584b304162b9e307859f8bf6167a112c0dd003d068657382248057062c015820703412d8604780e28a47023c06145218a42110c29141d1832a121c0e84b3585ca2cd25afc42b030916ce310829d0b7e16ca2d5c6010b552cbe1748b2e96bb023c0604b5b832e07fc00f4b5985ca0bf25abc01108a50c6e23c830106350c46183831096ab14bc2998abe96a713fc27e8758918707f4113460389fe13f446145ff85a60bba2b1c5630bfd170e30185c296a3291452d81d9149914e60c581a089df0aec29c40c78a0e13bc1f9409183fa024407140c5818a00140634b4f85b604c40be4b4d8a2a15025a5c2bf096614f21f1c42f05e60d762f085e30b750d661ac83e306b904b620284ab15c1049e1d381688117049c003812c8113022c001808896930104189455b87420dcc1de45598002156c2ac4b27885e151c2f2cad70bb511ae230831086df07f4108431586d60dbc1db83f2808711ac02183148b2b18142ca459181fa0aaa2c4cb270b1115a62c8842f0ad2179259bcb370b112d1e261822c968b176c2174b43890e073a5a0c19503a12cfe0808144967b03ec0a24b3b881a2b2a59cc0e104592cde30b85da966b07f41164b33965210ba598ca1b06e62962597c42b01c2061a2fac195091207422bcc5f50af1170630285c0965b12240e74b2b8afe17722cec60b0b392ca630485dc964f185c3034b25881e2c8e163817696430b1458045d18b8218142e840bd881e02f22c0c5a70c02160258fc4ff057614ea58ec61509a52c6e0fe8228963311f424c4a7d8a2e29f258bc4370a3d127e297853114cd127624e8437093d29a6534853314ed2c565628610962702542528b009623120c28f46158c2a185c2fb4b0f80c6276257bc2bd15ed2c3656b8606961718643048afe96130b1417e4aff85722bfa583c28f05f92c161458ad09607065c0cc82aa960307f410b4aff881213fc29d45658aca15d40754afd8b7215fe305857e8aef2bc417745678ace15da57dc1a70592084257cc30b061a0fca56fcadf09ad2bde20484ad0a792bd60fe82c905552bce204816895e318242dc4aef859604740ba4aed837a2932575c4090a752ba62c985978c06165a2f3c0cb143516f62b485bc8aaf155c2f3843495cf151c30e85a38bf6168a572c2250bee168630b85a095c703ec00f4ae189a614f456fc5f90c13182c3044add8b6e2b6e30b858895b3187c2c7c5e30b1d2b5e30b861495ab025410b4ad385122b4616182fc959f0b241094acd8c2a185c2db40bd817a2b2e166817695930acc17980990b762b1e0b58ac58ace161217bc09902d603ac2bf860b0ae50bd617b829505e9) (q (ReplayFast.packedGroup 6 0x29461608af30b0e2c724a1c04f010a001407148e1990621ea20ec925128621ec099c41d05c6146c09988e083bb29440ee81db13c1294652881e313ad30d61708bae91b70b040b28c35162a236a641c1bd1905312621581851892061a63fc2df18fd3236028814699170a043f04c898062084256cc1fd044e2c6c06484c315b23002643c2e705f932160e48bd500b60602641c27f149d314e0538c5299030bac2a74c7f898a13d456ccad90a8d31f62c7861f17792a061308a80967307f41748b3884e304c41384afb95f60aa412b4b4f883e2d3a63dc5fd0546072402d83c098f304c451a4c77846a03ec12b4c75856a14ea639c87309ea239259cc4cb167131c6112818688eb11d427a45438a2e150a637c13d02b9312609b822482f7032c0bd49139892302a0b3c10702d2059c2018099122531b645e80cb10d131ae027805702b522be43988af184e20322b3c56711f1238656c817c91b723845e688da968f151c5a38c00831304f40c44c69962a05aa584c6090afe10240b5853d012a129458445a189ee14ec2d883e116de20fa100c201055505ee56d85a102f616b22b3cbbd10e513d620f84f481db159c0764c43856a310c1794c67809e02122b2c5650b1931964398be91019318e4728be91059315e62b88f8844b037c1124c6185be05fa62fc03b0a452bd611a8af498bb10241608c5b02d1288e5118bd51515316e58a85b098b3167c2c14c5797d220fa62ac83f1816260a629c0b7003d31462838258989f0464090801e989b141c12e4c4b850e09f43eb4c4995fa0bca487cadd05e509a6256890e84431014204885882f70884134817a988f2fa42c3861316ee2692622c2bf08122fa458a853c8acf159c2dd4c41845231041164c3f82ea30fc0bb4c438b72182460945f380b217ca620c059039d30fe01c80c2987b05dc0ba80390a4530ee0488b6115f530e60478afa986f08dc15544f5819605fa0d8c19304a206c427a4c2f859230ba61ac8db18162052619c1bd18632764526829b80a60722111c29b044530be1098c2d848e0aaa105c4b3041530ae1688576985315fc6054adf89562b7c5e6c4ab17992fa62048be8984f2bdc2048b1517d1082e04e820a984b0b2c0ba4c23834e07da610c1fd04252dce16e8b72978b0b845e24b9d85962e725c1c2b9170517be1ec85ee880f0af42034c1b883e306a28dc2dd0a3505ae160816a868301541a0453f857e14fa5b4c2cd16d1307e17385ea96ab14a45aa4189885606225fcc2e315b62b5c5fc4c1d85ce2fc25fcc41f183605f4288812f077d101e2038bf898370b8c2a24b9b858210242bf860902d22e6c2d84c198802042c16081688a37106c28d4c0b880e302a0c4c2e901c206225dbc2cd176d13260588bd0838b07142648b1a95c705fc57180ec800302340148000982f10ac60ac0d9030d17962f28544972708a4116808f1725304e15a8b7a82d710240b54c118972085a607c8430136264a606c40f02ed302e04d816a98070fe421743418682300a187c02f08b60c3a604c05101f605440a3436186c212ea603c28f03dd02d605a84ba96af004c5ab4c0586fa12ea5ffc4bb017612f2599cb330a791d5e22e8bfe8e931d2405087568a732ba429c4c0381e600c40424c01883e05fa0e6c409058214f202ec05d0399044e20f8bbd15b22d3a000c00102252ffe271849a8e971db439e80a10e952e1620f8b8497fb06bc10844df88f6137a477c4ab11dd2fee16a82f097f302840b54bf78282050c00f4203840608b25fac443086e14325f9c429027a060a5f8c429027a06125f7c3fd17d12fb61fe8be916572cac2174beb95ae2b6c171854702fe130c064837a8c0b109c302837a97d30af404c816a85df16e4177422f823a0972115c22f054e08aa5e8c2cb17a1036e06d84cb04592f9e1c5854c97cb18245bb4be3881a2bba5f0c2ef17bf2b342a24bdd87f62c7a5edc1fb0bb12f661d0810497af0b945834bd580b207225e9c4c50a8f0b8c20f854697a304740b84b9b820e2e6a5e7c2e516092f36202853c8b67145c11985b30a892f2e0e182928fcb0f3c3f240fd89e203f25a3c0c9168d150e2628542848308cc13c824089df13fc2774b4b81662c922eac1fb041514fe25984050a7d15862028b4a81a30d3c06844b78ac2175225ac4b7096a114a5d7c41b175d2e1e16b8544963b184c5bb45f9963a134c1f28b870bf12f26262812c9787105c5b740af815e2f0a5e3c1a704ad2f1626285469787029400f40d181a2024a5e0c5770a752efe28284d6977b107c5b74bbb95e214f25dcc5cd06a92ede2068b3b02ea00e40538115003d2ed611984d6976706ec13744d78576135a5d8c48503952dce28b854516e614d25d6c2cd17592ebe28a8544975b10345b44bab879e21325d4c607163d2e9e1088ba588ca06da26bc2430b4e183429d448d891a135a5d1c28f00da05825d0cadf0a6d2e7e1608409094a14f25cec11d04b52e6e27b825a973306f41374b978a2e25e25cac6190c1216c427e89b49727016400f4b91898a2c725c7c325027e0f025c6c4fd09fe25525c5c5b109fa1f925c4c401163d2c7658e8546970f17241ad4b8585c6151456c817e970704240b44b818c32182458f4b7f8552084a5bec2fd054e084a5bdc40109fa14ea5bcc3e506b52dde27e85b096eb2c3429d4b738ac6) (ReplayFast.packedGroup 6 0x13a417e8167023a0b2c1528b9d099a295452d85070a5613b453144cd84ae11a412d44b78a220f12241c34f06f50c6e15f8b7a80a707c40fb80531681091e06582e1048e24bc2b8806301d1098618d82319306044c45141db8fae076c3d0420995ae306a0b3c54f02ce0824161882d190e0982104c2c3190e059c41682e10042209415f81fb101a13d42c5859d04160e0442c41679902059a0bdc2d705e5059e0108167188e24020b3c2c30906321c0bd82e1096e07ec0b3823103f60af42d6857d17d1059e04c82bd0042096412d819b0412059a25bc0210541120e0108c630b0e184c5bb894082f705ec2a7448195e20bca23acaf10b6111b617381868687042c528431b857e14fc573820a85030b9c568417b8586321c0bd426180420a0417088af04c231fc431428190e631fc48c425198b62fa20bdc28109ee0084170824f054205ec128880c82f70afc0fd817b09ea181c2c7861f0b41082662c8208854331cc2c7861f0acd0a0627b802105010a6e1738b0483c307845484281905a316c631426188ea2fa2128cc5b18c9093e62b88890afa0b84123cadb09e907760ee89db149e077c533423785c213142fc420188060802107cb6100062d72106c13b0bf50806085816883b7032c37b41c7809e014c11341b1899a073c11341a595ae2ef20c6c2d90a8501964ec806500c61f0a02dc2c9035e3222010c02100b60b942a74147814e024a081c2c1181502461608af280b7153c01082f900b50176492887b02261f0a02dc54b00420a9c164805b034e139c109405b8042016c173829b00b9020608e815880b7008415382c90a96016c0d3821309c607c202dc54b00420b9c16782a70592016c49288c91112032c20f84f50b1616342bf85750102024408e817114aa293404a81db01d1024646482cf0fae018c5714081907e0b040b5808118a9016e01082e700b5020604a8c1080b7016c636827f14a9016e37d86f711c10086010808109960084640805b12e20694449841f05c607f411680c918fa05fa040c55100b7020402d818d032a00840fe82c90206051c222848515ea2e4c108824f02e102060d2805b05120a2c0c6802103fa03940a38485038e2cd404080c9012e2c3c04887a0828f008402d828903fa051c62041a5965e0082040c2c9083a02020cfc515131902461718c010b16163c30f8091177a20fa0c6c0211636051e265854a820b0b8c56c409185822c22040cbfd0101016e2da8021850200842a781bb05160a2414d81c917aa016c64280910349025e43487a902262322048cc31143631b406580630f4100862a7828100420244144828b012e08040cf804f143631b40658aed1111025e0288057028d02461648289051603940c68097020a084410a80910362080649287c318f221ea0d8c0f7143613645a88c6c820b03945b0841d020a069645e89250f8621ec031813113a5025e1458289031a03940d78081012e067e03287a9119231e4434418d81ca09840a28081002a038c0a3c097020b01946368a1a80430084215802480cb2bb458787d6804b061402b818680430a0414482c9051608dc01080250556040c357806482070b2409080b702e1019607282c900ca2d6c08c810480cb020420e803302e100961648281049e0d0c0b8402196be009411b828105121abc164828b040a08f408182ab031a001c0108147149a276452281d7033e1ea42c98065054223541908a58831b2d6c07d81048297181c56b851a820b29344ec8a2b148a075c0a587a88207081411e80e5011202041938007004200dc0a38321149a291452b8a590636116c2e285950349009611b828105121abc16481af049e0aac5ad8025020a0fbc0c2402585020394144828b035e020404b80250bc503de5268a1b043e297a04bc8bd161e1f0a012c0e505020a2414581af0102093c12882370d5e0b24081846d05562d6c106820f01ee032452689d9145629844ff8a5d031a011c012845716620ddc1808a5f0942025c57680630fad025e40a84f9012e12da081c1af03260b2410082ab03fe2d6c5fb81030a4206c211bc28105121abc164828b01ca06641548237046a091c10982110906314c240448389060602240c6af028e10a40c3808f09011abe36486eb15da1aba240c01f0176120421b844117fe138c5a885fd8f520f5c46e44818eae12d45a888db10291076018808083c708940c041cb87d20fb41bd405d80ba06ec0e58bb10bfa07245ea848100b6107450e81e301962224302827f1156146454e4a1d919231b450c8a2304ce28a20f1c9cf1446078c5134a1781222d8410b492f919231b437dc8690def145c5c242819902320c0d3828105920bf449786f703ee12045a0805900b606042f388928def0b2417e89711906069c140892f0dee1bec0728053143a1f8450f88931876032c0988a1718ee051250fcb5f15f6069c1648c77191a10a450f818695f7069c164803300622bea50fcbf716b630e250ec28100a6320c0f482a305920bf449780e500ea01fc4cc8c8f112630ec0658a1d065e287a641c28105920bf44688a550376072c618848103c6296a140c2c905fa25c416482fd19061f841408a54992300c40414c8385920bf44978c83034e07bc072807500da323c4498c3b0bcd323e37b86fb1891320e16482fd11a22bb44b8441d8c0a107258ec6190a35))) (q (q (ReplayFast.packedGroup 6 0x6bc5bf854281030f641ed872e80af276452d81df1499003e1c08af3001e0e1c1fd837509ce13a41b9836d01c22c24164828b0b6a2a1c50b820f00ae0202070c0e101ba0b9c5828ad3030a2f5438085ef0f4a0f145fb81af16a10f16186844f088a147c1dd43118a3e0f1217bc1970425091e16b82f082f70ad40bd41f78a5e296a0d6c3a115d5031e158817a801f003c063828d085a153c16184e903ea07dc02c81ad17ae2d042218507093d06ae0d5809b17de0f6448141ab835602741ec881e83570f6442540c7801e0e1c06484e915e60b0c1458b0507f60a941728bd503b6077445881ab05ee031a0d5c3d91021031e1e78746801f2bf41c3838109d2091c0fb81ab06da0dcc1ba842d0a9e0b0c188841115a60a9417382e5001e031a188c42d0a9e0b0c0fb81ab0a4607d402c8ad302ee05c417383eb167a0c42233c5610e810c461de85ee8087010c18885f508ce0972583c417085d2bf62168afd048f0e1c58384e906e6091c5784b098f3a10642178beb0bb5091e21380590be631ec1dd83c101c2091a583c3870bdd003e007812495fb0a242a74afb8a2e20f2452c3cb079e229257ac3f907ee1c42579c42d0a9d17c62f883ba95cf064c5734aeb846a2baa578ca5b13b229340ef87a4800b001400180e28e030f641e7870095db0f645d54ae7832a07ba56cc3db15b12b8e02a803501092b7659b817c95b30f2c17a4ad1806a319a125c24b1859047e08f811704491e961ed83d90f492a461e58a81879e268a52cc13d0779293e0ea8a44944f0f3c1ec876e9447110c21b8506943f064c50ec19913d51e761ed83cf0f39120615a848118e902ce0598c0c93d7114421f8c509167304c15a85768e9b0f3c3a648b191620f4c45944158832105444c83d31149227e1e7889e93af0fc41bd49d389d2127a17ac3cf0fe903b607682f48b5303645f9425b880e2bf412d450d889e10f42864469842e00fc5d2427184e208cc23485a8938b2f145868bcc924b10ac1738c14920308cc234445389fe240213fc92504fe114a4dec0b71313046c0b8498393fe27640738a1a802b05540c2400f802a003c071427f96ae0064071423b83e207bc03f849882030404278823a82db0ae4201816c844706f413f82231731250604b85608173103c08d80b8925f032c57144f585c213d242ec10910b902e605c817280bf0c9402f491993d60cbc4f4420d844a083400f446983f60adc14e4271846609dc138426b88d2014a134c26b095609a2135c26b1231216615c88591815249600b801101c5244e25f8a60920313f44b146af85821aba279c4f3074208ea47cc2750df517f617282c50bf922be5668bbc85070a0c457895285070a0c13c8970899b0b8c26648e597e2148211cc2390555238600a800701811b2656d8ad70d91135e2828401021a135a113c2af044d236e159891290bb043442e48d585762f3245ec7a9162a2e2245ac193032a07c22c0c1110b0122ae01880c08b8b12ac11b450185ce2c1a27dc4090b89089e16b88aa83f3145c16e82790466107c60d8b850b66186c06481f90b562ecc113443589f6140421a48af84fa2522276c4ed17ea147a045c08b145522ae14182f0914700ec43dc463036d17f60fe85fd0c32162c364487388c608522c4c589163d21662c3861315fd17162e28afe8f530ae4201811102d11d5e2048111177d1bee16882f08bfb0b04204857f0c1217f2364c2e3168d1abe0818b15179917f60b58b130a7917e620485e397022ef22e6c45f0a1116062c082428b8b18445628b828b43005c00480c08a8700ec01c8256833f145c0cf44f9841216da26ccbdf05e91076006800301850a8600c800b017d098620f82e302f901761718c00804301745978020846313e426c422d846200d412b41db823a09845e841a5834a0f741eb89b2834b1fdc1e987e8812f069430340218a9e107414580210fae0f5c4c44021883a0084145805d045a0afc14482e5012e1e841eb88a6812f025c2a187f703b60a822a1c0e50262018c51a8a8113b113e66258c8a86b30d642e6856089b3312c4b844cd85e22b745a7441d8a9e017416dc2c316b109ae25989c4849f076c303424787420512118c257099a06d2116c7b710e6044c47c41db95ae076c261854683b70b6c56d8ad71802072406485ad03f208b20e4c2dd083e306c135817c836306c4116416793c2275c0ec89d480cb0fb41a78c3e80bb0174161854e80bb153c20e802102ce0a2c144805d05ce08c41f480250392076c030806483b7059c145828903b508c64ff817703b6178c04c878b00c620520edc0e513b2152c1c3808880bb059c1458021048e13e402e8099013a076c1188b25049e044c406441d812a168426c854f07d2150c0b380e505120b9c20e80250392019603285fc89b3153c04a85a10b8a3094090811905ce2c0c26c45e38f6e018c45a45c58a9600840728381018910765af8051083916862a7824782ce0a2c144805d125e076c0318247186622222cec3d7138d13e627c88e48acf13b458b85068a87059c145854e8a570e841f944d988562be4638425b85620bca063c25b099a031a130c4cd169a095a0b3c16704c2153c1658c8684c3152c2a781670596098417e42a18c0e2dea130c4d900420b3c150838100ba076c0fd85d904c213f44de44f985c20a8226cc1670596) (ReplayFast.packedGroup 6 0x2c0f1435780163122112c00b04490c7e0058bb6861b002c25a430980162fda057c00b015d0c060058b5a803f002c00f42df860211c2150c2a111de23a2150c4b3095a257a13dc27b099909fe22e84e30979091e5f3854e845f13a424e41e1863e164a0a8c0f31921020e019805102a2020a0eac00b015a17b20dcc11d178d002e218867700160e641e787048017002c1be843115ea19da005c4310cee002c20b842f0bb62b5c17b8511072210c438c8676836b0acc291400b80161bd421883cf0ced035e21480d6835b0acc12340f785c22e42005c00b0b7d030e20b8bc4803b0b842a1401385ca2c6a005c445089e007428f80c3071e1114225800b089e10f413f8013168210c433b830d01ee0f3c363400b80160c34222801305ca2c6c0e7800b003a0b145eb40c385ce307458284cf0a1a18dc55b405381620842005c00b003b10c432c8676803315742a081d503c1002e061800b087a014c0da8c1d05ce10c433b8445089e10ac2928013003a002c00c8b2f035a133c0dc8a4b14a607540eb8a6b002a278a0dcc3cb0d59039e5018a49040e29d2061c00b087a014c0da80c306d2039c31b8a6081cf0a2c11740c3886219dc186830901ce198420c82e307f610bc2ed8adb15ae01740be8baf1836032409786050d01014e15086270b8610c4222843d0016006416f80c317a206e4029854a85bf0a843138445087a002c53481b90b7e014e14784e900a50a8631385c305be0b9c21882a10ced0b7e147843d089e2b4c31242a186ae0a842258445087a113c13f86db1306106403080e705be199a313c2e5051e10f42278bcf0c4b14243758445089e147c073866f0cd6145c31f45c3871e16fe218854a8b07151c58685608a832a2c0ec8a9886af039c312430d89c20c3206bc0d706ad133e28b85c2861b130c2258445099e160c3138b2f086219dc1be84170a82187c2c785d7180610c433b841706120c3434b82e302fa04bc1f78715078e1c422a0c4310cee0c3420b85410a8e144428785bf0d39189e59784310cee0e643858693082e151c30c861f0c12175c60186ff017a1d1c35d45838732189c1be85828c4f112c22284cf165e10c433b84c30cf61c741c4844b088a133c59784c30cf6105c516842f052a0b8c2ee86270cc230a434b471d886219dc1cc869305c628b2375c2c705f919661ed83cf0cb11b6e07386608cf70ff41fc867a85bf0b7c49746d589fe298233bc6eb0e3a111421e844f0a0e147c27e8a7c8c0b1444302432d865a2782329c5151616306a31fc4ff04f22afa31dc2b5178118de27e84ff0da918ce04e8a048b07039c33b441388420ef2208c2e716910fce1628b7c87530a9c10843a785ca230a1ccc43107b20f4c38e439186120c3453f4369887a113c283435785d2061a193c42307e50c1e21983f281cf039c1848307064e0d5c536832f14dd0d5e073832901ce0c9c184833514e50c9e1938445087a13a424c4353902202420d5c1ab080d0c2e1ab8102843710245dc81cc81cf0c2c31d83a70732086c07383a707221c441cb86370d5e1c82185c35306160df41d3435384360da42ee857f0c1205ac1a981cc86d31024583430b88120c2c10d85dd07521c421abc09b16d9086e1d383570712086a1abc4310c760e9c204816b0b0615fc2e585dd085e0f941ab837d061710bc2098368843710c431d83a706160df4319821b070e18fa10dc2c10812086c5e684ab07ca2ee2185c0950822026c1854411874e112c21e84e718090c2e1d3837d086218ec185816508210da6184830d085e0f2c1ed84190e2a194c52c869686170c2c1838369079e1c42218c43108662be231dc3a7071218ec45e871c8c7718ec01086da8e330f3c1e5871890232c540e643a98afe182404883a90b610e9e21e844f060e1c1428383a714a11e9627b810718b90e8e63481cc81cf0e8c1d28c5c80cf039c0334747857e12b41fd853c8e5f0e9c51783a314610e9e1d383a514e115de160857703991c06216854a8df713a424d46e391a6141446045ef807e2c9a2f2c5151245170e28a86e2843712ac10d45b3858e05c22a1c4c5145914be15f84ad0435049e2bf8609024e16c2291c27d0df5120e21282e70309021e0288033010d11c62388556863f170c18f445585ae106c5ef817a8887279c19489e8882b245425989be86db105c1b6422187f608821e2c41f17d50aa616e85b284370fec59941df857e14ea0d6c1950435045e08b81ac83bb06f454a400f871e003a0d5cb150ac103865cd816b05522b52032c0cb18c1003e27083c503ba2bcc0b1811d07f6058409780650592077c007842d07020e1c273841103562a1c2138315090603820eec3c500ca2bcc2748c2305b60e1c3d285ef18f607721f7c4270779019603283c502c604741c080c5070e003c4c18a2683eb0fbc4eb41ab914a10541718add085d02062ee842e80cb13840ef879d08320e041c3808100ca0fec062842f0bba15fc0d589fe80cb0f141c384e9001e2b642138381085a0b2c032837b0a9e0b6c15181f515e10f8e22a83ba878b13840ef800f078a2bcc14583fb0f3a2b6420c8427085e0dec2ed83f117f10f161c384e915e60a2c144850b15e10dd615983e286db179421742f7882e2e1a126c2a5053e0962107c24d06f5077e215800f085a061c173854e835f064c17b40e18182)) (q (ReplayFast.packedGroup 6 0x19c410582c1002e02540b585870c262dec3784017832608a41468017021a04446228630845310fc22886250d99088e28c8a628417111c228820a81670b2c0594219979a181c56b8bd284171aa428f82078a2e298a0d6c51514c504be09784b6833b142c1f140cd8a4e298a046c049011a03320c0c4b306b101160c1818107d201120ccc4290889054e0a985ee832f0804420414585b2088a092c2bf0415048e27182f91169014e1668052816b064c14f81970a9a004410880b50b8606bc1b38218816b113421f81970326084405a81ae817f181400840a1883215a4218407d882e2caa00dc00f0041006621880cb0ac9005e0d6814505861ae2004c07d0142005c21f8009003611440c981251899005e03e80170031028600c807d05ae09cc15982f1017e16e427b857f0c120244083801703322ddc1bf870d03561af203ec0a1033a0064103807d04e60acc21f84510a0e08a420482f10b7215fc3048169020e066435e81ab15921c341c98122845302840ce8273116601f61678bf100f9081e13985390566081c05f82cf05aa2fc434c4207856602fc45e82cf05aa2fc4345419d833a006416b84090a7212020cec0a1143e0a7c5f8807d0032064c20482b305e6067424041ad8592051200bc539002e31720ccc19903262cb20cec4f70b72099c12e41458332064c12c87a504ad028600c82b30332064c16b8145035a16dc2dc8ad70afe18245d780bf012205ac57f84f7020e1b5c12f837f05921c4c05086be828b09f4370851508a9048e5bb8634803319b413e82d1003104462a089fe821708cc26b40bf88ea0bc2023c2b3008d01f616a82d10d1d0066459867c802f005c0888654802f042c2e786d28023114400c84470a3e01f400b82e505ce004400d80bf05120a2c0a281230a2e065454a8a3f037a1a24098864a82471a1c3238517026228fa071c0e30246099451e412384da098c54540e3953a098c51f40bf8326006414f8a1d002d01f600b8019053e06640c9807d0d520a244f5407d85f2149200bc43f08a2064c29c80170a1201f435b86cb0d520674542407d887e11442848019088e147c00b853905ca0b9c0c9807d0d661b0c352819d0a2e2a2203ec43f08a2142403e86870d461a9c20f82bf017d01f60ca81bd0a2e2a5a00bc01905ca038c36286cb0d6e081c29c8447087e065422881930a120be445a8ae7024608ec24c807d002d048e2a486e70452181c54d8adb050a13d432781230c5d038e29c80e284530fec0ef42078a720064173868f01c7111c21f84510a3e142453e40178036006400882e7028a0b9400b80e3059e111c228851f040e179c3174207832a081c0658a21145209b450c42078c5a18ac311851704e1048e03c855c818316141ff40bf83f60aa200cc019032e066417d82aa80330064223843f05fa02fc060834905861ad416381230cc903060ca81930181048e2a486c115fe181c56b8bc30d6d02fe17e8525017d0426223843f093502fe00c827f087e11440c982ad05860b1c05f86630d4e1024284854315fe189c10340bf895a114445a85cd0212111c21f80090326005c2fd8499040e01f405f410988a222d42e68195032e125c2a484dd0452042434183d90ce5042608486d907b21b3a084c0090326005c084810d017e081c2d080990b7d0426004801b0246148c2f6865b050a042451945238c16105c32581fb0552193a1a4c3490931081e50982071509006613f819703320aac16182c705f62b9c314852315ce111c21f819503261bec00c462985f60b0c0ca8451032618a400c85cd0326065429c86168c530bec57386a30c5212b425986b1072a1aaa313c095158e184230bca851526075c4f8427f9606185c0c9819516a2113413f4617858610fc22886170d4e189628486d48c2f0bec22688b504ff09fc52e460b821228aa2aec1950326301a291c009002e039405f85230ab918160cb8199058a0aaa2fdc4ff0db917b627f86d88b4313fc31641118c9a04443204219889a10fc0cb81930b4212ec10c45cf821219f22e1c44d087e02f416684bb035d083e18a820e821b01e4573410b8216043433442ef8c2e182a14ec29d05dd16fe4fe823f140114e627f85388a4b149452a455d8d4e10fc228850909fe281a2a1c4ff0d4d15061038a448a7313f43694525832a064c5278a4c8a471a8c04c86628a1b145c3b144cf8a5a149c55e44cd8a16004a25ec0210ee103060f880190d4500360068003018112d6200855e88e329ac2948a6684b70b4c12d444f85aa243c032444b81b217ea174c4b30731002e174800a8403153410087650e020e344c84201889e262c225888b0dda11c44c88be312962e241e48607131e2b5c60d851106fe2e3c1004471879e262a227c7d907ae262a225c6ed0a9610f6163840d16c610f40ba4445874205041df443d890600e460f4431883201921ccc2b517760bca176c32107dd099e083857f0121080618f88fb130a03942068bdb0ac2249c3038613165e2b5c2de888b0a8e130c0bd8973058e0b9461f8c3d0405002e21285eb00160612023c2ed0401009e01381d7008e14e40e0426384ce098c54a4265947e099451d439180ee01bc00f4039811e00e40054067830e011614f817680470114011806680030244000816a8017002c2e7411f8016047a1b4c00b189d0836005820c83c7) (ReplayFast.packedGroup 6 0x145c2f24221802205ac143822105aa00844e0885f10b2259a16ac16b05ce2c142908a6305aa0c7628b898085ab0b542bf860902060c12143c011063a0a1c1a38359879e26ea1a3c3fb160e176c2ee8ad70c1215845e188f6862f0c5c04e809b10450c5e486809910ad0c3e54889a685e7040c2bf82d58bba0762143c2e7026a048a13dc11d02b9086e25584ad121904d608d80b70b650046008813480cb107c16a8267080a0ad41cc848105e612c425385b715ae2e1c2a3846f09d6019209ac1350fa901962638317068d0046187837f00220194187838b056a086c450827b1301086e16b82b505e616e43048bcd050d0196597806480171034005406586b20192046c21b0119000610d80008693086c21a43478436174a186c21b0aad0196187838b002201941868287850e22cc4e4430d80ca0ad417985b90c122f345bd89ba80cb0b4c168892280230c3c1bf830d0fbe0c3c2a4830d0fde05ac3fe80110d5e1e22008c30d0ffa0c3c3ef80110fde06bc3cf80650f6a0afc56f848b070a1f9a032c7fd0fde12ac20285b500ca2b5c5de87d480cb17dc303848d163e1e9c14487ca80230c343ef830f0a920c3418787df0ffa0dfc3e0816b0fde00443c48409095601943cf8c1f01920a5a185c1bd13e9019604d8064802306bc3cf80cb083e00441c587fc8023131414a80110fde07ec185430d868e0d24187837f061a0e2c187435789560d6a136c4f518fe162c13689c2861b0d5c186834313750c360b586af06190d9e357898086bb2514357893c86af0c3c1c5830f06fe0d5a1acc37f061d0d5e430816b10ae12ac18f880b06ae215c0b5882308720314319435798fe20ac17284ab03fa1b242fb8607179a0aec41a82db05121234409431f983e032418f8297898a0a56255812d09a60a5c14a8ae4824b07ec0924349868e211c1a189a2868f0d241878347070a044c1ee8978868f0c3c1c283dd113103ae45688a1068e21e2032c0cb01d615c42b98adb0b922de40324349965e0c3c1c5830f035e24b40b581af13520d2447f8bdb06ab0dfc4cf4349835e103405e8acb133e02541a3c4050b89078e0f181d8828f0d3c0a3431f965e20aa18ec13513190c3e56c859d0ff50c361a189c8861702f43da430983c610ba0efc21b057e0b8c1fd842f145a176c2ee8ad70c12306c0ef853d09d611bc22b84a90bd10c1658f883485eb0f6c17a43038a2e221a17fcb7b161a2f0a0f1c35d03c507261718adb15ae07242d6410f84c2043c02e42fb83fa09fe3648ba882d71d8409ac521040d03ce079817a821f086c27f804909f62bfc62e861101f2043c562813502d615642bd42638342262212fc2d311b5086e10d827f04be1a7c38d83d709fa0f24200865d0e462fc417d82cf0df21ba413e863a84bf09fc10d841f05fe197417d86f904be098a17fc27f04360f5c38d42fb84fe086c18283030e360f243918c1d0d3e107c25a8619177a1ba2132c2e70852099420842f7864a0fba13fc27f07960f3c38b427f879e09fa114c27504510ab6047815b18d600c400f429d823a045c5e881a1027e01a40ad427f84fe105c1fd821b0a9e0c141818c1d0d36157c30c8bbd0dbd09fe1ed83cf0cad0996004818484bf100438d40d38742050408c8578808b0114067c0d3019e007a10dc25f04360e1413283d30e0d09961e4825f84361c5c1c283cd0e05086e10d829d070a1bbc1e986f28437086c2068a39035e097c17b838504ca1a44202827f07ba0c22132c21b081a0bdc51c81af04be2d9404a83050606107c20284ab07cd097e2a48107061a099438f421b871a0bdc1a8854904be0c2c10d82f706a2097c17f82fb0a920c2c182830309560f741aa86430b8e30742d7841f05590c2e31e868505fe0c0c18542fb85ee0e1433a821b05f50c3620f838b0d410bde1bf8385061a1bf213fc2bb04fd0a7617b829d06fe0c361e9870e861319145f1868c85ef0e1414e837f0df9002e1668b3b014e05d405b800a853b0bdc1e98385053a0bee1c5870885ef0a741c5871e85b3148453142c9822a064a10dc2ff0606086a156c2ff06061a5410d865e855310341668b3b001205d214ec2b5080a09fa111c521044509fe17f830309562ee45e6427184fa22ca136c57f0205099e20284ab0731099617f83050606100427e83aa84c70ad418283030b5e16dc3038bfb0a6231d212fc409080a19e20e6c4ab0399086e255821a84b30b5c0fd82b10539095e16680b1160108ee26a86150a8d08a615a8c2b18e908960268329063a1124187420d806e0d1c300420b89ca2c620f8c3fb17022f0a0f1c2d7056a0fec178852d0a622dd417b41d987f22c1a0a8c4bd12ad03ce2dd85d7082e0fec217403981e600c40278b5d017e0542004c0090071075600483908017002400541af801210f20d0c00903a9047e004811e832b00241b44193801208320b9c00903c5048e004835682230024112410d80120c32084c009061102be00480ae817f002418f401f803e002600481d3017e13a408440bf801206540c98b50816b2a1454981d91565005e0b88173053e0fa40c2401185c20682004c20b0012005c1c5820b001200442a640178a9e004600885c300220b140d78123017d002610581950326002400882c5035e02fc17c81f109c602d2004c0170a9e0024328867106861bc200bc54f0012)))) (q (q (ReplayFast.packedGroup 6 0x98e1ec8326849715843dc4197832e101c47d412f95ae2b6c21383c504c2306c1f8812e84730f6c1ec87e484470f3c3df4215880a0d5a107c00704c500e601c856e84170a2c13d41b9851a06e20e5c45d041507161d68222836f000c00840bb8b6a07f417282c5017506c6213820e830f105c184408d81f20232090c35b0ac212cc1f28b6a818307ec06040d384fa2f0c56682b10bfd011621480d3008a02b405180cf0212060a022c42901a6024c0228109019e019a060c2bd04660302049c2cb024205c2033c187054e024c03341a985ca07f417b83ef06f206c20d3c2a3028e0fba070c60901c105d623f83ba80071c0400182c881c32e7c0704147854617c2086c1c503fa07940e1836f184204b411c810c82030a241e0401b82720bb200cc2e70351000e00183810e01000e5798019003610b400182c517ae2f3c0fe82e506ce109c2a584cb0026142c2f983ba80070b145eb8bcf03fa0b941b38b35074e06c42428b4300060e44176839c80372bcc00c842d0b6a2cbc00d82e5028e07f416282ab185e04020a3c4b90a95006e216801b070e152a00dc01915e616d417282c5085a0c142658013028e071c00d8292828f07942738c208203109c1ae836709e2040428f8323077900660ba80188177092c10840ab88ba21ca00ccaf3028e00640d382c5085a152c00d84e709d2022450b80ab00b2015a044c2e7183a0a4c17e403588762c5a00cc14715e6109c00c8089183a31ec38084e709d213841c080bb06f6072c0fa834f042a02ac5a88035036e04e421d8437062108561458aef11562a1a05dc34115c6085200cc14715e610b420889830032006c27483ab0157105c1fd82f880330254213842d093a0e741a680bb01560d941b1852b003e0c9418f8019075731ec02b40199172006443342f9885e17743048bdd116e028443241a792863074044414795e60b140a382fd054e1c0417c81a709ce2b3a17cc701028e12fc4e94289873e147a0a3c701028e2bcc1478381070e2bb41ed82f3065906a62138185028204420bac3870e01051e579870105f20a2414783fb09ce06a40a381750f39051e21381850282051a0a7c1fd058a2e9c590414d829e27440a689da873310dc51b437986f213320e3c1fd038e021401a8c8886d32d9c10a41d1854607441e0416780c6059a10bc21708ca08421aec42706ba0aaa1b3c4f305550d7627983bb077e0c9459f4355879e1da2093c2c1024e186219cc37d144d0cce23f83c0865b0f3c3f6432b879e20a2193c89707a21e6218fc31f064e0cac196432794e60ce44ef431f94da29bc19989dc862f00dc020815a860b10b41ce42c9870e289a0b9c217042a00fc1804147828e05ca157c3cf12550a1e1e783db0e6502de05380b70211024e1f68092835302dc0d4821484ef07d41f7426d855e23e209cc13f027104b6053812c82eb05d42138bf90bb62c1a0bac2cd07d60e845658175016e04a211dc3cf111d051628b8144827304e400f42218eb207c43af410b84ee042a0a3c11102860424180814684372fc41528bf3027a03740c982c917b107761e7894e83730b340dc41b585ca1baa0bdc1fd049216d2096c0b7003d048e27c81b481d708cc13c875680fb0ff403e8bee80cb102c193403b806e058a008c0650732004200ac521050e298a008c22106fe0884032854901d605ac008812d02f500460328221002205ac1738c1f11ca00544a289c3131e2f6c28b891704be2f540ee88de802b0194173801101d60594472840902d6005418b8439043629ec1438237063900560b5822100ca307c064801101d6097c11d8bd505360b1417388e5084a048c1828015075612fc136803b0c2d09b61d584bf0b62181c56b826d01360a5c1438a14860b321c032426d927a06344c0425f858a140211dc8bb052e23620bdc94504da22b2096c2c1025a31fc1ae412d90f22f2445040eb84420dfc008806501d62cbc1f1880b10ae1014171841f179e0c143038ad715f61512075c22106fe0884032816b025a03ac41588571016032c12f40eb844200440328b65012a2f8c1d5817b071603ac1c2823b13920f4c4dc423b883e0c7c49e89ad098a122c11d431f895603dc5d0848b1269097e14b838b10c104b60d788570a920c7c4304065844205ac1aa806506fe0b5c12f406586aa0044110812d06fe087459782d700ca2f8c0bd83ab09010d561aa837f04410d56096816b133e0d544238b2f1122040c20f83690af90d564cf801104420d541c589a880cb19fc405806510ad0d565f1895105760f9a12fc40911b60ffa0bdc401080a26ea096c12d07160882096c12d07c608840b5817b128a218412f837f138505ee09683e304420dfc0b582d704ce05ec2db8ad7127a06341b3412d87c6088449689a9108e1314160812d06a90ffe24084fd13750f9e56f848b070a265a1f1c22100222f8c25f8a61075713fc27e896086cf263c1b3883c84430eac110816b0042259c0bd85b90c122e244e343ab81e60882187c2cd13790886110830f073300441728b050a420334489439183fa13842738c41042610dc0db436995ae2dbc4b7435b87f610bc5948560844308841c0854a81c315fc07043478a2e23da16ac2e70dd50886187822102d60b54010830388a6244a16ac16b0a42298c181828708622b6c2c785db0c3e07645de8980850f) (q (ReplayFast.packedGroup 6 0x2a02057c11902660d6202fc05f015d04660b48121002a154c0c7816d071e0fe405081190e99063e0b481210266154c20c8015056a113c1c78196824304cc00a81690aa604840c7816d079e21140d588fc831f0f3c4ce416d871e06da090c3fb024202840b64187899206da0b6c29d06a905a6079807d047504ce1c0855281c30ff41fb88088127288c2444015802a063a024cb05054a0a2c161819103b50056111804900fa05b4049828b05860054264832b01c205a200ac28b05862c1400a82a502660cac5cd8169879e18645de892082670a2c161811d0b6604cc05180ad0271024e049807d044605b40b483cf11c505a620c83cf0ea20d6c49d8a6910522fbc128857d0a4e0822024c3fb030e0aba000c049000205a20b6c3cf10ed024e001801480fb01f40498af3183a0052049c22300fb024c492807c8127024c09d807c826f026c04c88e880fb01f407981dc812702cc049807d026e0f6c0b6409380fa04dc1c08092826f03cc03e81dd058e04dc0c1416d8e561f3c3d68c270efd024e1ed87c70e560bcc3bf407d812601f209dcc1d030502ce1e581b681270a6c579407d81e601f40b6892507b61e0c05987dd008a1f7c04987b10ac2181c56b813a82db05b40c141378242049e2078a3904ca05da03ec07d01e6049c09b413b8a361f4209bc3db082e24943ee82c1138a0e3c3f14127870601f603e80c382422b6203ec38115b2000c1fe807d026e049c06183d10f7104de00e891480fb01f419c406781b210ac60b844b053e04dc09d81a1041e019c0c9419180f2003a0c7c3cf123506361fe818683070f2c008416d824205161be8238815f034400f405f822e017c03480ae80bf029408b813918f6017c057405d80ba0632099c15900f208b207ec521033e298a07cc0af01e9036e15c816d0a06160202fc0d500bd03460ff80d080e7063c0c885ac80bb131430e85a30c3616ac0a2400b80ba0e2c005405d801601cc02e8b39001604cc039805d0fe2101406d873500421f340fe82e504fe1e8202ec13300e61fc43e180f9124a1cd401087cd05ce10141708b1f0c0e18343088ad70b4e2b142158baf02061fec3c581850fae02dc02e40f98fe210143e187a101f21cd401087cd0b1213d207cc38f001501ce09987f10f6e01cc07e87cd00421cd43eb81830f42035c07c4183857e0b94092c24f0ac103f60998073165e1e843db82b705ca07e43eb40738266060c3d080730f9a0084492873480e7060c3d087b702661fc400587c309fe14fc303860f0c222b5c2cf8ac5024a101c39a878b00e603f20c1c7b70fe225043eb4093808a024a08cc405023105e613a823304b104ce3f087f100160e3c39a80210f9a101427f82290fad048e457822681fb30d43fd40f9838a1fea07bc0f707c208da04fc5170245024652d833514ad002e005854a80bb08cc15d82c502e2041c3fb8505176a0914139819b07521baa009c4bf14f1002e2a6800b0872004c3f987b3095a2972009c54d0016004c3dc824b0356181c3c68ad7035e1e8c5de87d88027002c21c84ab14b9002e1c6800b0fe6004c3cd8c1f00ba1ef4262837714bd01760098b2f0f35004e39887f318fe1ef42fe878716e216d417281fd02f20b143e98133013e1fba005c38d00161cdc2028013035e1e8c02e87c501962e1428b87d880bb06bc3d18b7105ca07f436485b50c0e2c7c12487ce80271cdc3c681030b0e184c048400b89561014005801300ba2d940d78095046e1e4202ec38d0026002c02e84c501f21abc14a87790192307a07cc725039a181c56b818d0e59017639486af0ef9004e00584ab080a0e340098b65012a107c11b805d0c0e2b5c5b787ba80bb12ac202853709fa1efa009c0130efa31fc39240138d5e0172005c40501f216d4139801301fa002c5b8810703061e4c27f8bb50f29060e2da81fd05ca092207ecb2f0ef1004e25583a3012a004a07cc1fd05ca12ac20286c90c0e235429b80f916e213f43e482e50dd607f4124409f8556092407e835c81232ddc3fc405d883e12ac16081cd074627143038611013e192456d8ac504c20174046809081f307f417282c5020a1b242fe860711aa1dfc61b87810bc2081a000c0f90001046616982e881270b34058809302e22da408c83e9019e060a0d6c1810021060e0c18c0901e9060629081ac821f2bfc3038adb021d048613d80bb82422cbc12b83db01760fe40c387968177095c1ed84170176000c393878f17da1de416381e50f46095c1ed80030f1e12bc393841717da1de404e83f90e8e0afc0c085d915be181c5708299066a2b5c26185450f321444190850f03ea0fac61e41e5870e098a05dc2570712098a009c5b5058a07f405d821716420da414984bb03ca128c00942578e020e3c1ed800308320d6c17183f906da145c3d7405383fa014a086c1fd05620a2417286eb058e095c08684db00250ac605880ba85470fe45a240db85ca07f406d4147857e0bfa039c2e7085206140a0802508da0b1c02280cf034202242d98b2300e600fc1f584e9028e07ca144c2c70162014c23485b2850f0b844804121824209ee1ed832c832f0f3c3ba4121832e09ec04e83f9024109ee13d8286832f065c13d800307b61eaa0cbc27b0512000c1fc8417003a10bc2ed85dd15ae15fc5e1819685130e1c11c422387b6088a13dc3890471) (ReplayFast.packedGroup 6 0x207416b80b6814b029441183c91041029641080cf103e02944018c1d07aa1dea05bcc431041029641080d7103a1004052877b016e206c28b85e314c6206401a8567019e0a2c58c849e81af107c171881b04fa145c26c40cf870a057a05bc82102be0e5c1e9881e814b044c40d4089827e00640bc4025817610040c982090032178c0d44019835e05fc60e80a500160064012803187ae02ea012c22102fe0b9c21481850282009420882c701ae011406781a1006205c40bb803f07d613a404481a703e500660bf8411016e00c400c40b7816e039416a816705ce05fc2148185082202940a98c5f0b65059e0bf8221183a06bc0b38173092e02b20b9c17f058e086c0444167816e0b1c0bf80a501ca104461e83eb183a002c1738429030a06bc0b9819d07ae059c0a24173858e05fc05280e5082202dc61e83eb085207cc59781a6816f05fc1738429030a050401281af058e02dc0b8817309ce152a018c033006216ca110c1af0a95086e0d7802082ff24940d6417d82fa088413e8021041105f6110802103fd02360a4821a80e7077c12081168003186430f8b850afe18242c78b77000100a616081cd06a60e8c303802915b601cc0be808d02fd08b61c7855483eb0e3c2a541d791660512016c335005a17440fa4057806a1702002c9d901ca293402b81d7148a228c43d80051305000e001885c8017000c005415180060542114c0030a19089e00184528447000c134422180060a0a10dc0030461085e00186e4841f000c31c420980061d8a103c0030ea507fe001876a83eb000c1ef41f18006271a0f2c003107d078e001894883bf000c4bd41dd800626ca0edc003114d076600187f6839f000c4db41c98006226a0e2c003101906e60018888836f000c44041a980061d120d2c0030fc1067e0018998832f000c4764195800625720c9c0030eb5064600187cc831f000c3ff418d80061e2a0c3c0030fd1060e001874e8303000c4624179800621a20b6c003119105a600188d082bf000c4124159800621220a7c00310a1052e0018836828f000c39f41458006237209fc003102904ee00187348267000c41641278006218a090c0031395047600189ae8237000c3b841178006255a087c003126d0406001890681fb000c4b4896507a60e144ac40cd806a2c6205fc0cd017d03c62a68b710a95023e04780f1115503ce268854c80db039405e8049051a06e408e8011046a2f4418780a700da04b2077c0e116aa2ae42968ac281c313dc2938b550a622aea05fca770a52298a05ec247026a012400882cd017a07f41728bd706ce053c0538139035102f61238135017a012400880d3017e04fc5d18549097e0e14189849d064a2e3c63d83c304ee013c18f8a6100ae1b8a069c0030605034600189531342224c4b884050bc5031e00180fc81870b5c5f040c1829614ea010c003004102ee00187768167000c4d240a18006258a03cc415095a12ac485400380f202840598002815f0b340968b00800f2fcc10d813d000d006e1d0801a815b08e40d240a5858e049a00ac0151239020605280d080fb17e40874067899e29ea001c067079e000c47581f111e9019e00183cf015a019c03e84bf0da901f61fd86d100f9019e00183cf00ce21fc1fd8b1f0102181a056c3cf0142000c11040a3884e0072050c70107360f3c00180a107b207c44bb40098012058a050c3d912a9020656b8bc3110901f620c852f0142077a038c3b30021019e033813b15e5005e60e854e800f001c08d82ad002d019e03383cf00fa020460e8071082e06345f688fc80e301f45978081183a0ff41e780710ea21da4170841706e90206038818280fb0f3c03e8c1d01e6211203ec3cf1042000c419885b165e20a441d851b050e1862038c0a3165e01c449285a900fa0e0c0408987122224fc0bc89a28103020405688f51242096c4bf40ad8a362b3413640a3965e01f4038883b014616a442d40a38a3618842de826d015901c6597807d015e1ea415c857d0afe2b5c2dc838301460f1c03e80bb17e20b3c09e8bf305e209cc20b8b870a2206640b08071019d02ee13680c711ed02be4928b2f0b520f1c423882b1046034c41e4081965e24ac4b68081163902b649288448147249400183c701462cbc60b85a9059e267c47f892d018225ba051c07d03122542040c8fd050e25b2001c23d0102000a036c13900da057a000c00104c1020603c808105162bca040c42d05b6153a02fc50b00be073a03cc1450185017e24383c080930eb40c0401d82020ef2007c19502e1000e1e58003015e0b0c00e800f0516061c1fd84170a420bf453182a515f62e6c040401d8e02000c057800f00221484531834700922bec0d583950639003e17a8003815e007400a807d0e02000c1a880bb051610641518ad7183614b452a400386a202ec14580030146045c007807100d201e402f40a386a202ec05180ad03560b0443682ff10e102b64018809028e2012001c00301c202b40d582f30e810386001835101760a2c08e8bd1012a07642ee85df0c1215d423380ef00c2058a056c73917b6200a00ec701071e1c0400a801d07020fec05081968147045c08e8bd1014602b40d0813900d2056200ec01500fa007409040098012058200ec89f0702227c53480e1003a0f3c454412180fa1e7208cc1c90c0d02be05781e30232))) (q (q (ReplayFast.packedGroup 6 0x1014124827f12b100160098b65001e2424053801b0ee6006444e82c7000a01b403e87eb0262032c50d80311469001600c800f113a006c3b9801309ea16342ba80cb043a2d9404a88d7143603a45b0804f00c601643f58be30009006e1c68013827e067c08e854b00320724009810f05ca006c086810100fa0afc092401b827e067c009810f05ca00640e4811d02a2101400d82fb0201006e08d80210036029429f4013827e067c08e8013002e02b2009c10103f6040415f84b3080a04fc0cf8019039201f408c80c2801f004c09f819f00320724029823d02a20b1c03e8073002e02c404081870b66003c09880d501ea01ac0438a3480e7047425584d10121014e0098117023a134425584ef0c0e18342d3801b0576027c08d80a100e6066c0298098814304fc0cf8ad7003207245e9810e813f004c26880e50739004e05080af013e004c059856111aa1d545d688e6813310e405f40138c0e027c05780f30032028426880990e8621f45d684ff0872004a04fc0f300321034577800b013e031c44a409f81e61034577800b015e006404f8bad018e1d0a04fc0f3013e1034577800b16ca025400c8b710142134421c80c30c1e167c063889710de13f415f8a790baa094c0da8874818f044c03e40c38ac214dc27e8904817f12fc5c68a78815f03cc5b280950032028405780bf05ca2dc420280c30ac214dc27e8b8d02f62412061cb65012a181c30785cb042a0f9456b8b6f00f902fe05080f30032225405280b3813e14dc27e89aa815f02bc44a8c7f126102be07b8875080a24cc27e8537014b181c04ccad70131028625280a1175a0b34052801916e212ac3b6889518fe24c417281fd0b6a164408280af049202f45e540a5827e12ac4c940a1895612b4481409f880210144d5409b80fa044c44b4099977a01f2016c73b005a20c204bc1370e91023e01688550132242a022c045109e0f244264045812e026c04f873d100e214c047884318fe209c172814f06fe212c20284ab008a07f403e827f022620bc5e78784808b031421c80451409027e1c5814e81370e340a74097811e210c60e878507ae2132047c2d700fa09c4426408b86fe002a03ec07d071a077a03ec1df00fa0e2c4be407d811e01f44b581df011620e400c8883058e2d945b8875d18fe247c17285b503fa09240828591017a0a4c0e1812c811f077c478808f12fa12b41bf809188722972047c38b03bd022e160807d12d61d740ef808b12ea302c2c38613039a15244be408b86fe077a03ec1df06fe077c16b838b12fa099c4ba402585b214545cb4001804a000200bc01703ea000a030c4bf14ed015e00b81f50042000200bc1f5026a02f40248bd10022029c09c820a8007000c00ac001004200540e281e5029602441718123046609e460d8b8502b2186c06585ab026609bc17281f903760adc08280a4802b000400a81b9004206dc07581da802b00540008217004201f40f140158dee000406580210a96025c57f8015013e0e0406885fd00c100061078147002e06a41048057047a10241608229177a044c000407d8ca601f200bc147002e07fc159817d011d007604d8618802f005c0c9814708122c7c3038ad70116007200bc0170501022e61a808a802f0a2c00b409d89fe03f204dc609182602ea048c51703c9023e0ff82290186023620d808a8007000c063408b800605aa030c1970ac2065202dc4bf017d011e23981be808b00b43a5403f80060e2c1c2800706fe002c59785eb01920f741eb893313560a5c4da4031881a0aa461f401b89fe045a001c0030032153a001c0310036001c01f81d90006022a01fc8bd031a042c0f240318036052c003819106860282016c09b013a029200ecb2f040d006e00d805b0036057c003801d00160e040c7401d80362494046801b124a039405982d7008a057c00e8381024e011c090401d8036249407280b305ae01140af801d024e088c2bb401d871e006e0108007002f00c409d4007827a005c003802d00ea006c01f8bf30312037c0e8842906e60f0400e847d03e500b65f9813d085203e200dc017000e2fc41528bf3027a056c5ec80d8802f0e1400b4007811e005c0038bf306fe006c2d4813d183a10a41c5855b02220184156802c80c3047c0198152805b12745f980c917e20a9c14f813d02920eb40ad8c6f00c22b4413982110122036c50889f7141a0e9401640db81da1d2a047c189027a005c5f980df03a203745f882a5000e0dfc00d85a9183a036c0ad8bd9011e04440ea8075028204240b3814302e20f4c46781bd125505c6504832906e6282a0b3c8cd132a1d9c4948c0f037a0e945044109821223343b38929181e0c2a084c10902870f4c3b4899d01362112084c9f906520dcc4fd40db827a005c5f98007003616a460e8429023e04241c2816104e6050406d894d07a6253a0a0c96b07a625b206dc233070a0dfc1b983c1003a11f418f899513261d9c421809b01b504265f9813d085200cc07cc55b0221036603a811080af051c104819301d602ea00dc13d062e2fcc06e81110036015c0cc40b383fe16a40d283d70165016e04080d9182e112c15381410286042402d80f882bf2494268855080530b0410c841f0051054e1488160827f0bac12340d788860cdc1988a9e819f2464198833b155102de1c681f4805312ac01440a5814a) (ReplayFast.packedGroup 6 0xb2002c001000601fc002849908fe03340f68a630a5a2992001c003006e014402a806f007200b2001c003007a00cc0ae8077003a0ee4012847f0002003200ec077045e000c03b801c807b02dc00880848077095425f4037807602dc01b800314c900ee10680b7006e14cc5394037806e015419f808480730f0423e80a2806b006400680cd02e900560478503002900c600680cd066500be1dc80ee80170c1c005402b8116002a011c039001500865b2800a8033108400540178866002a009c37f001500461c2800a800f0d2c003400d893a001424c400b8a9600061c7838b00020084069400588be11740028019006a019a002c03d06fe0e3401d801908c6117422f84930a9a001412e801301e200c40058011018a003447082c500450046230845f01561cbc03c400b80ea0a140054005892600f41bf803b092a0064231845d08be0044019802f0062118c230845f14c208fc00289d48023124c2a6803d06fe0e34211803b0032118c22e845f086e10ec0178031005603fc07d830706d6104c008851d002e0bba015c01908c610dc095812916ca05bc05e841d17ae2d0401581ee807b124c2a5403b80322952015c1e90926006424a8b71010600d4071802a806315341f982a0800b0014523402f849a2b4c2a64029955e00a4552401988c6125400c402b840212ac25688f2804f2c14049824c802f08fc00b402594c614b423840238602084a00fc28d00050076016804100750066522818b003208bc0e981ed03ce007c0118031000a2ac400e8a8f153e117c23b803d09be283c55684e9091211041b08aab01ce116401584a1004e164c289830c8047011c4f289e913e6089429389e713e2118401e84df09d212244e689ef0882008c1b089ec804711e4026818b08b200ac25085930b2e0b7c28981c0803f00fc52281cb003e27944f489ed009a11e401489e7007a27340f0802a803f11f40188005153e13a4260401d955e149c5584019845e11fc52281d303da079c00c89e5003e279c017845b06e6273c274849908ba117c4f689f1003a0dc44f7401d831611cc00e84a10b32166c1a481a2803f0cf401e837309be13944e689cf13de27b40158ae9003900660f380050032007c546401983a6001423f8045148a062c00f837309d2289424c845d004628341b88018804711fc2748489154a149c553849908ba2a8421d837303ce011c022803f0046002c05687f506be0ed40324023944a074c1468b11154608ac239801d043e12842cd83491235007e274833c8033008c2b6856b0b2a165c015801d1569005e00b80188007013c024828b02ae000c5b881550906009400f804b00a6011c43f894700ba2ef4160891b0c320b943048bcd15ee256c4758393058a071a029c0471065012e27f804900a61274012801f00960a2c030401f804a055400180490516055c5b8848304e6180c00f805f083e2dcc4078059117d017e400886500b32bfc27f860d0ac614d428b8047118d00960aa80030092014c145815716e2120c07e802510d6232c2fc8816804b0094024828b00a6127425f809d1565015e0fb8a60805b00b4539802914dd0126029854c805b00b40248a6c80a70e2c001404f870a000a00bc3b1075e290a001c04f000201ec0018047007e07c2001c04f0002014c1458017036601a403d800302aa017c02b84bf044e02d202bc38f0939014e027822d0001013e027828b01a5013e01082908007000c139816902da0b440eb4003809e000c145818102da055c0b28a3901120fd42f1404f80f6011c0a24005866e0012025c48f0009012619a8004808f0f4c002404587ba001201fc3cd000900c61988004805b0cbc002402986520012012c4910009007e2458004803b012c023401b800a035c23580ce80332b0452083c100e1005604b802c8027058c0a6800a801f07ac24e4007863e0012000c00f0176001c1048b6f0c32182400083d7063604ec02b8182801f001c10481ff003a2dba003c41f000d00060008246800f02340d44005800a0114007813f0582001c4cb89950806005403e4007801e04fc009888d132a00140228343000e1f6a00ac4fd0181004e007813f132a01f400280450a2e306c5f28618801f004c00a8005008a003c60c837f1356040c05b876e801f004c007808a802b006400a8005008a0d0c04d4019804a0b9c01f40158b0e184c007800517160112009c005008a003c0c3834303b9003e0028045001e15240098019002a06ac1ca811c80330014022800f0a921024160807d183a073c06084fd03b9003e0078c1d003601f400280450582102416e80c1079200644828b8d05160b9c472825f093a038200dc0b7002100660028045175e0f2430c860915ee26d2007c00f0a9601f4002804506fe22545de861917ca26aa009c0170201003e002804500fa152c007889d0d5e0e343a1400f800a01145de8b9505c61abc0144005800a0dfc00780190392004c0638186802701f40078005081e28e408a80b9164602a400f8107169600640a881dd0a06046c01080bd02020adc02481cf039209e41198243064a04bc2d2400f827e067c1bf8005827e0014007899b0716004a002c0130716006c00c8013058e103400789b1113a1dcc0028205187e30f42f3893905ca080c2618582800b0064007889d1362004c5b88909000a24e417281fd0b6a)) (q (ReplayFast.packedGroup 3 0x33400c8013036200140118008800b000c0008011006a1274147800500620edc0068a230052000c0008011093a0a3c009800b150e008405b8b53002a27fa001c011000e005c00183190059005e00983451505001e003828b03ee244a003c01702c2058c00984bf002217d40178006802f004c0b080110086005c003401988f60032005c39900190016300820d0082058a001c005000601fc03a8013062500160028003003a002c00c83b902ba007c27680568033002c00c801f00b500660ae8017802e0c52005c00b073e0ed412381570646006401d850717ae09aa00cc15701dd002e00c836b00150076002800300fe) (ReplayFast.packedGroup 1 0x440008045005500061238001016e06b2000c0010006004401a8031093a0edc1478005004e003c009801a800b000c0008011093a0a3c01a83eb0062)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15733 : (runProg 6 (evenMask 217) (s15733,get4 s15733 0) p15733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h44 h60 h62 h63 h64 h80 h88 h91 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s15733 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5057,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1077 93),(R (R Z6935 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u62 (R u45 Z2335 45) 62),Z3861⟩,⟨⟨Z188,Z5242,Z188,Z188⟩,⟨(R u60 Z1423 60),(R (R Z7501 u24 24) u88 88),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u113 Z2605 113),Z4168⟩,⟨⟨(R u65 Z446 65),Z5459,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u49 (R u1 Z1675 1) 49),(R u60 Z2961 60),(R Z4562 u106 106)⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z5674 u91 91),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R u104 (R u103 Z2059 103) 104),Z3454,(R Z4909 u91 91)⟩⟩,⟨⟨⟨Z35,(R Z5095 u106 106),Z35,Z35⟩,⟨(R Z1169 u24 24),(R (R Z7095 u24 24) u88 88),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u109 Z2409 109),Z3886⟩,⟨⟨Z267,Z5279,Z267,Z267⟩,⟨(R u93 Z1485 93),(R (R Z7647 u24 24) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2682 49),Z4239⟩,⟨⟨Z502,(R (R Z5525 u91 91) u106 106),Z502,Z502⟩,(R u103 Z1796 103),(R (R (R Z3048 u91 91) u124 124) u127 127),(R Z4660 u106 106)⟩,⟨⟨Z906,Z5720,Z906,Z906⟩,(R u109 Z2122 109),Z3536,Z4932⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5134 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1329,Z7367,Z1329,Z1329⟩,(R u113 Z2511 113),Z4050⟩,⟨⟨Z295,Z5342,Z295,Z295⟩,⟨(R u62 (R u29 Z1510 29) 62),Z7794,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R Z2786 u126 126),Z4350⟩,⟨⟨Z551,(R Z5567 u106 106),Z551,Z551⟩,(R u104 Z1851 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4769⟩,⟨⟨Z960,Z5802,Z960,Z960⟩,(R Z2239 u108 108),Z3633,Z4973⟩⟩,⟨⟨⟨Z141,Z5179,Z141,Z141⟩,⟨Z1359,(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),Z1359,Z1359⟩,(R u113 Z2551 113),Z4124⟩,⟨⟨(R u103 Z346 103),Z5408,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u63 (R u29 Z1568 29) 63),(R u128 (R u104 Z2874 104) 128),(R Z4490 u91 91)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5632 u106 106),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u104 Z1962 104),Z3325,(R Z4843 u91 91)⟩,⟨⟨Z1004,(R (R Z6787 u16 16) u80 80),Z1004,Z1004⟩,(R u45 Z2297 45),Z3762,Z5007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5066 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1116 u24 24),Z6961,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u62 (R u45 Z2339 45) 62),Z3874⟩,⟨⟨Z192,(R Z5253 u91 91),Z192,Z192⟩,⟨Z1450,Z7564,Z1450,Z1450⟩,(R u113 Z2617 113),Z4198⟩,⟨⟨Z471,Z5469,Z471,Z471⟩,(R u113 (R u65 Z1701 65) 113),(R (R Z2994 u124 124) u126 126),Z4575⟩,⟨⟨(R Z776 u77 77),(R (R Z5688 u91 91) u106 106),(R Z776 u77 77),(R Z776 u77 77)⟩,(R u104 (R u103 Z2063 103) 104),Z3460,Z4915⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5108 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1196 u88 88),(R (R Z7116 u24 24) u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u109 Z2421 109),Z3986⟩,⟨⟨Z282,(R Z5294 u106 106),Z282,Z282⟩,⟨(R u93 Z1493 93),(R (R Z7654 u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u62 Z2743 62),(R Z4266 u91 91)⟩,⟨⟨(R Z509 u106 106),Z5532,(R Z509 u106 106),(R Z509 u106 106)⟩,(R u44 Z1820 44),(R u60 (R u44 Z3060 44) 60),Z4737⟩,⟨⟨Z921,Z5739,Z921,Z921⟩,Z2156,Z3574,Z4947⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5143,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1336,(R (R Z7402 u16 16) u80 80),Z1336,Z1336⟩,(R u113 Z2515 113),Z4065⟩,⟨⟨Z300,(R Z5358 u91 91),Z300,Z300⟩,(R u93 Z1531 93),Z2820,Z4404⟩,⟨⟨Z565,(R Z5593 u91 91),Z565,Z565⟩,(R u104 Z1863 104),(R u128 Z3310 128),Z4800⟩,⟨⟨(R Z983 u91 91),(R Z5839 u106 106),(R Z983 u91 91),(R Z983 u91 91)⟩,(R u60 (R u44 Z2245 44) 60),Z3672,(R Z4984 u106 106)⟩⟩,⟨⟨⟨Z172,Z5203,Z172,Z172⟩,⟨Z1374,(R (R Z7441 u16 16) u80 80),Z1374,Z1374⟩,(R u113 Z2557 113),Z4138⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z5434,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R u93 Z1593 93),(R u128 (R u104 Z2883 104) 128),(R Z4495 u91 91)⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5643,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,Z1975,Z3339,(R Z4852 u106 106)⟩,⟨⟨Z1025,(R (R Z6820 u24 24) u88 88),Z1025,Z1025⟩,(R u109 Z2313 109),Z3767,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5078,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1142 u88 88),(R (R Z6976 u24 24) u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R (R Z2381 u106 106) u126 126),Z3878⟩,⟨⟨(R u65 Z232 65),Z5262,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R Z7572 u24 24) u88 88),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,(R u60 Z2648 60),Z4215⟩,⟨⟨Z478,(R Z5488 u106 106),Z478,Z478⟩,(R Z1759 u106 106),Z2999,(R Z4596 u106 106)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5698 u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u104 Z2067 104),Z3467,Z4923⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5118,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1254,(R (R Z7199 u16 16) u80 80),Z1254,Z1254⟩,(R u128 (R u104 Z2469 104) 128),Z4006⟩,⟨⟨Z287,Z5317,Z287,Z287⟩,⟨(R u29 Z1502 29),(R (R Z7658 u24 24) u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u62 Z2751 62),Z4298⟩,⟨⟨Z518,Z5542,Z518,Z518⟩,(R u44 Z1827 44),(R u60 (R u44 Z3068 44) 60),Z4742⟩,⟨⟨Z927,Z5757,Z927,Z927⟩,(R u44 Z2198 44),Z3595,Z4955⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5152,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1348,(R (R Z7417 u16 16) u80 80),Z1348,Z1348⟩,(R u113 Z2519 113),Z4078⟩,⟨⟨(R u103 Z330 103),Z5368,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u29 Z1554 29),Z2840,(R Z4441 u106 106)⟩,⟨⟨Z593,Z5602,Z593,Z593⟩,Z1924,(R u128 (R (R Z3314 u126 126) u127 127) 128),(R Z4819 u106 106)⟩,⟨⟨(R Z988 u91 91),(R (R Z6749 u16 16) u80 80),(R Z988 u91 91),(R Z988 u91 91)⟩,(R u44 Z2255 44),Z3726,(R Z4991 u91 91)⟩⟩,⟨⟨⟨Z178,(R Z5215 u106 106),Z178,Z178⟩,⟨Z1383,(R (R Z7450 u16 16) u80 80),Z1383,Z1383⟩,(R u49 Z2587 49),Z4146⟩,⟨⟨Z380,(R Z5444 u91 91),Z380,Z380⟩,(R (R Z1629 u16 16) u64 64),(R u113 Z2934 113),(R Z4526 u106 106)⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z5658 u91 91),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,(R u104 (R u103 Z2009 103) 104),Z3392,Z4863⟩,⟨⟨(R Z1037 u88 88),(R (R Z6826 u24 24) u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u109 Z2322 109),Z3820,Z5024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5089,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1146,(R (R Z7056 u24 24) u88 88),Z1146,Z1146⟩,(R u45 Z2386 45),Z3882⟩,⟨⟨Z261,Z5271,Z261,Z261⟩,⟨(R u29 Z1474 29),(R (R Z7637 u24 24) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R Z2675 u124 124),(R Z4226 u106 106)⟩,⟨⟨Z491,Z5499,Z491,Z491⟩,Z1765,(R u60 Z3009 60),(R Z4652 u106 106)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5712,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u104 Z2074 104),Z3500,Z4927⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5128 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1299 93),Z7318,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u113 Z2507 113),Z4029⟩,⟨⟨Z291,Z5330,Z291,Z291⟩,⟨(R u29 Z1506 29),Z7720,(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2776,Z4326⟩,⟨⟨Z542,Z5547,Z542,Z542⟩,Z1834,(R (R u62 (R Z3180 u61 61) 62) u64 64),Z4751⟩,⟨⟨Z934,Z5775,Z934,Z934⟩,Z2235,Z3615,Z4962⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5160,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1355,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),Z1355,Z1355⟩,(R u49 Z2529 49),(R Z4096 u106 106)⟩,⟨⟨(R u103 Z335 103),Z5384,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u29 Z1564 29),Z2867,Z4450⟩,⟨⟨(R Z612 u80 80),Z5613,(R Z612 u80 80),(R Z612 u80 80)⟩,(R Z1947 u40 40),Z3319,(R Z4831 u106 106)⟩,⟨⟨Z993,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z993,Z993⟩,(R u60 (R u44 Z2259 44) 60),Z3756,(R Z4998 u91 91)⟩⟩,⟨⟨⟨Z184,Z5229,Z184,Z184⟩,⟨(R u60 Z1417 60),(R (R Z7480 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u49 Z2591 49),Z4155⟩,⟨⟨(R u1 Z408 1),(R Z5449 u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u128 Z1639 128),(R u62 (R u60 Z2947 60) 62),Z4535⟩,⟨⟨Z724,(R Z5666 u91 91),Z724,Z724⟩,(R u103 Z2022 103),Z3417,Z4904⟩,⟨⟨Z1042,Z6907,Z1042,Z1042⟩,(R u45 Z2331 45),Z3827,(R Z5038 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5058,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),(R (R Z6937 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u45 Z2336 45),Z3866⟩,⟨⟨Z189,(R Z5248 u91 91),Z189,Z189⟩,⟨(R u60 Z1426 60),(R (R Z7506 u24 24) u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2612 113),Z4170⟩,⟨⟨(R u65 Z447 65),Z5464,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u49 (R u1 Z1678 1) 49),(R u60 Z2962 60),(R Z4563 u106 106)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z5675 u91 91),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R u104 (R u103 Z2060 103) 104),Z3455,Z4910⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5096,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1170 u24 24),(R (R Z7107 u24 24) u88 88),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u109 (R u103 Z2410 103) 109),Z3974⟩,⟨⟨Z275,Z5280,Z275,Z275⟩,⟨(R u93 Z1486 93),(R (R Z7648 u24 24) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2708 113),Z4254⟩,⟨⟨Z506,(R Z5526 u91 91),Z506,Z506⟩,(R u103 Z1808 103),(R (R (R Z3050 u91 91) u124 124) u127 127),Z4675⟩,⟨⟨Z907,(R Z5732 u106 106),Z907,Z907⟩,(R u44 Z2150 44),Z3540,Z4933⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5138,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1330,Z7395,Z1330,Z1330⟩,(R u113 Z2512 113),Z4051⟩,⟨⟨Z296,(R Z5345 u106 106),Z296,Z296⟩,⟨(R u93 Z1527 93),Z7840,(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2787,Z4370⟩,⟨⟨Z556,Z5572,Z556,Z556⟩,(R u104 Z1856 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4774⟩,⟨⟨Z968,Z5803,Z968,Z968⟩,(R Z2240 u108 108),Z3642,Z4974⟩⟩,⟨⟨⟨Z158,Z5183,Z158,Z158⟩,⟨Z1368,(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),Z1368,Z1368⟩,(R u113 Z2552 113),Z4126⟩,⟨⟨Z347,(R Z5424 u106 106),Z347,Z347⟩,(R u63 (R u29 Z1569 29) 63),(R u128 Z2877 128),(R Z4492 u91 91)⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z5633 u106 106),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u104 Z1963 104),Z3333,(R Z4844 u91 91)⟩,⟨⟨Z1009,(R (R Z6791 u16 16) u80 80),Z1009,Z1009⟩,(R u45 Z2299 45),Z3763,Z5008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5067,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1119 u24 24),Z6962,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u109 Z2357 109),Z3875⟩,⟨⟨Z193,(R Z5254 u91 91),Z193,Z193⟩,⟨Z1451,(R (R Z7567 u24 24) u88 88),Z1451,Z1451⟩,(R u60 Z2645 60),Z4202⟩,⟨⟨Z472,(R Z5474 u106 106),Z472,Z472⟩,(R u113 (R u65 Z1704 65) 113),(R (R (R Z2995 u106 106) u124 124) u126 126),Z4576⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5689 u91 91) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u104 (R u103 Z2064 103) 104),Z3462,Z4916⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5109,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1197 u88 88),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u109 (R u103 Z2423 103) 109),Z3990⟩,⟨⟨Z283,Z5298,Z283,Z283⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7655 u24 24) u88 88),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u62 Z2748 62),Z4278⟩,⟨⟨(R Z510 u106 106),(R Z5535 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,Z1821,(R u60 Z3061 60),Z4738⟩,⟨⟨Z923,(R Z5754 u106 106),Z923,Z923⟩,Z2161,Z3575,Z4952⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5148,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1344,(R (R Z7409 u16 16) u80 80),Z1344,Z1344⟩,(R u113 Z2516 113),Z4066⟩,⟨⟨Z308,(R Z5359 u91 91),Z308,Z308⟩,(R u93 Z1532 93),(R u103 Z2823 103),(R Z4422 u91 91)⟩,⟨⟨(R u44 Z580 44),(R Z5594 u91 91),(R u44 Z580 44),(R u44 Z580 44)⟩,(R Z1868 u108 108),(R u128 (R (R (R Z3311 u124 124) u126 126) u127 127) 128),Z4803⟩,⟨⟨(R Z984 u91 91),(R Z5843 u106 106),(R Z984 u91 91),(R Z984 u91 91)⟩,(R u60 (R u44 Z2248 44) 60),Z3675,Z4985⟩⟩,⟨⟨⟨Z173,Z5204,Z173,Z173⟩,⟨Z1376,(R (R Z7442 u16 16) u80 80),Z1376,Z1376⟩,(R u113 Z2558 113),Z4140⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z5436 u106 106),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,Z1606,(R u49 Z2895 49),(R Z4496 u91 91)⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z5653 u91 91),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,(R u104 (R u103 Z2004 103) 104),Z3351,Z4854⟩,⟨⟨Z1031,(R (R Z6823 u24 24) u88 88),Z1031,Z1031⟩,(R u109 Z2314 109),Z3769,Z5017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5082,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1143 u88 88),(R (R Z6979 u24 24) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2382,Z3879⟩,⟨⟨(R Z244 u77 77),Z5263,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R (R Z1463 u91 91) u124 124),(R (R Z7575 u24 24) u88 88),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,Z2667,Z4216⟩,⟨⟨Z483,(R Z5489 u106 106),Z483,Z483⟩,(R Z1760 u106 106),(R u60 Z3003 60),Z4598⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5708,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u104 Z2071 104),Z3488,Z4924⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5120 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1255 29),Z7245,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u128 (R u104 Z2475 104) 128),Z4016⟩,⟨⟨Z288,(R Z5320 u106 106),Z288,Z288⟩,⟨(R u29 Z1503 29),(R (R Z7675 u24 24) u88 88),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u62 Z2754 62),Z4314⟩,⟨⟨Z531,(R Z5544 u106 106),Z531,Z531⟩,Z1828,(R u60 (R u44 Z3072 44) 60),(R Z4744 u106 106)⟩,⟨⟨Z930,(R Z5769 u106 106),Z930,Z930⟩,(R u44 Z2199 44),Z3596,Z4957⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5153,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1349,(R (R Z7421 u16 16) u80 80),Z1349,Z1349⟩,(R u113 Z2521 113),Z4088⟩,⟨⟨Z331,(R Z5375 u106 106),Z331,Z331⟩,(R u29 Z1555 29),(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z4442 u106 106)⟩,⟨⟨Z594,Z5603,Z594,Z594⟩,Z1943,(R u128 (R (R Z3315 u124 124) u127 127) 128),Z4821⟩,⟨⟨Z989,(R (R Z6764 u16 16) u80 80),Z989,Z989⟩,(R u60 (R u44 Z2256 44) 60),Z3733,(R Z4993 u91 91)⟩⟩,⟨⟨⟨Z179,Z5217,Z179,Z179⟩,⟨Z1413,(R (R Z7455 u16 16) u80 80),Z1413,Z1413⟩,(R u49 Z2588 49),Z4150⟩,⟨⟨(R u104 Z392 104),(R Z5445 u91 91),(R u104 Z392 104),(R u104 Z392 104)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u113 Z2939 113),(R Z4527 u106 106)⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z5659 u91 91),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,(R u104 (R u103 Z2010 103) 104),Z3393,Z4864⟩,⟨⟨(R Z1038 u88 88),(R (R Z6827 u24 24) u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3821,Z5025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5090 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1147 u88 88),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u63 (R u45 Z2394 45) 63),Z3883⟩,⟨⟨Z262,Z5272,Z262,Z262⟩,⟨(R u29 Z1477 29),(R (R Z7640 u24 24) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R Z2676 u124 124),(R Z4227 u106 106)⟩,⟨⟨Z496,(R Z5514 u106 106),Z496,Z496⟩,(R Z1788 u39 39),(R u63 Z3018 63),(R Z4655 u106 106)⟩,⟨⟨Z883,Z5713,Z883,Z883⟩,(R u104 Z2075 104),Z3506,Z4928⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5131 u91 91) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1304 u91 91),(R (R Z7320 u24 24) u88 88),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u113 Z2508 113),Z4032⟩,⟨⟨Z292,Z5334,Z292,Z292⟩,⟨(R u62 (R u29 Z1507 29) 62),Z7721,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R Z2781 u126 126),Z4332⟩,⟨⟨Z543,(R Z5552 u106 106),Z543,Z543⟩,(R u44 Z1838 44),(R (R u62 (R Z3181 u61 61) 62) u64 64),Z4755⟩,⟨⟨Z936,(R Z5796 u106 106),Z936,Z936⟩,(R Z2236 u108 108),Z3618,(R Z4967 u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5172 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1356,(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),Z1356,Z1356⟩,(R u49 Z2532 49),Z4102⟩,⟨⟨(R u103 Z336 103),Z5385,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u29 Z1565 29),(R u128 Z2868 128),Z4452⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5618 u106 106),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R Z1948 u40 40),Z3320,Z4833⟩,⟨⟨Z997,(R (R Z6782 u16 16) u80 80),Z997,Z997⟩,(R u60 (R u44 Z2261 44) 60),Z3758,Z5002⟩⟩,⟨⟨⟨Z185,Z5230,Z185,Z185⟩,⟨Z1419,(R (R Z7481 u16 16) u80 80),Z1419,Z1419⟩,(R u113 Z2602 113),Z4156⟩,⟨⟨(R u65 Z434 65),(R Z5450 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u128 Z1645 128),(R u60 Z2950 60),Z4536⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5667 u91 91),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,(R u103 Z2029 103),Z3424,Z4906⟩,⟨⟨(R u29 Z1044 29),Z6908,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u62 (R u45 Z2332 45) 62),Z3830,Z5042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5061 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,(R (R Z6941 u16 16) u80 80),Z1095,Z1095⟩,(R u62 (R u45 Z2337 45) 62),Z3868⟩,⟨⟨Z190,(R (R Z5251 u91 91) u106 106),Z190,Z190⟩,⟨(R u60 Z1429 60),(R (R Z7509 u24 24) u88 88),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 Z2614 113),Z4175⟩,⟨⟨(R Z455 u77 77),(R Z5466 u106 106),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u49 (R u1 Z1679 1) 49),(R u62 Z2965 62),(R Z4564 u106 106)⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z5676 u91 91),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R u104 (R u103 Z2061 103) 104),Z3456,Z4911⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5097,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1172 u24 24),(R (R Z7108 u24 24) u88 88),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u109 Z2412 109),Z3980⟩,⟨⟨Z276,(R Z5292 u106 106),Z276,Z276⟩,⟨(R u93 Z1489 93),(R (R Z7649 u24 24) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2734,Z4258⟩,⟨⟨(R Z507 u106 106),(R Z5527 u91 91),(R Z507 u106 106),(R Z507 u106 106)⟩,(R u103 Z1809 103),(R (R Z3051 u91 91) u127 127),Z4733⟩,⟨⟨Z908,(R Z5733 u106 106),Z908,Z908⟩,(R u44 Z2151 44),Z3563,Z4942⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5141 u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1332,(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),Z1332,Z1332⟩,(R u113 Z2513 113),Z4055⟩,⟨⟨Z297,Z5347,Z297,Z297⟩,(R u93 Z1528 93),(R u63 Z2796 63),(R Z4374 u91 91)⟩,⟨⟨(R Z559 u91 91),Z5573,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u104 Z1857 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4779⟩,⟨⟨Z969,Z5807,Z969,Z969⟩,Z2241,Z3644,Z4975⟩⟩,⟨⟨⟨Z159,Z5195,Z159,Z159⟩,⟨Z1369,(R (R Z7435 u16 16) u80 80),Z1369,Z1369⟩,(R u113 Z2555 113),Z4130⟩,⟨⟨Z353,Z5426,Z353,Z353⟩,(R u93 Z1581 93),(R u104 Z2878 104),(R Z4493 u91 91)⟩,⟨⟨Z671,(R Z5634 u106 106),Z671,Z671⟩,(R u104 Z1965 104),Z3335,(R Z4845 u91 91)⟩,⟨⟨Z1017,(R (R Z6806 u24 24) u88 88),Z1017,Z1017⟩,(R u45 Z2303 45),Z3764,(R Z5014 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5068,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1127,(R (R Z6972 u24 24) u88 88),Z1127,Z1127⟩,(R u109 Z2359 109),Z3876⟩,⟨⟨(R u1 Z195 1),Z5258,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1453,(R (R Z7568 u24 24) u88 88),Z1453,Z1453⟩,(R u60 Z2646 60),Z4203⟩,⟨⟨Z475,Z5475,Z475,Z475⟩,(R u113 (R u65 Z1705 65) 113),(R (R Z2996 u106 106) u124 124),(R Z4594 u106 106)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5693 u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u104 (R u103 Z2065 103) 104),Z3464,Z4917⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5110,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1198 u88 88),(R (R Z7191 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2435,Z3998⟩,⟨⟨Z284,Z5299,Z284,Z284⟩,⟨Z1500,(R (R Z7656 u24 24) u88 88),Z1500,Z1500⟩,(R u62 Z2749 62),Z4292⟩,⟨⟨(R Z511 u106 106),Z5536,(R Z511 u106 106),(R Z511 u106 106)⟩,Z1822,(R u60 (R u44 Z3062 44) 60),(R Z4739 u91 91)⟩,⟨⟨Z924,Z5755,Z924,Z924⟩,Z2189,Z3589,Z4953⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5150 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1345,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z1345,Z1345⟩,(R u113 Z2517 113),Z4070⟩,⟨⟨(R Z323 u39 39),Z5363,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u93 Z1534 93),(R u103 Z2832 103),Z4426⟩,⟨⟨(R u44 Z581 44),Z5598,(R u44 Z581 44),(R u44 Z581 44)⟩,(R u109 (R u103 Z1899 103) 109),(R u128 (R (R (R Z3312 u124 124) u126 126) u127 127) 128),(R Z4806 u106 106)⟩,⟨⟨Z985,(R (R Z6719 u24 24) u88 88),Z985,Z985⟩,(R u60 (R u44 Z2250 44) 60),Z3677,Z4986⟩⟩,⟨⟨⟨Z175,(R Z5210 u91 91),Z175,Z175⟩,⟨Z1380,(R (R Z7444 u16 16) u80 80),Z1380,Z1380⟩,Z2575,(R Z4142 u91 91)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z5438,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,(R (R Z1627 u16 16) u24 24),(R u113 Z2921 113),(R Z4498 u91 91)⟩,⟨⟨(R Z696 u13 13),(R (R Z5656 u91 91) u106 106),(R Z696 u13 13),(R Z696 u13 13)⟩,(R u104 (R u103 Z2007 103) 104),Z3352,Z4859⟩,⟨⟨Z1035,(R (R Z6824 u24 24) u88 88),Z1035,Z1035⟩,(R u109 Z2315 109),Z3773,(R Z5022 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5083,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1144 u88 88),Z7034,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u45 Z2383 45),Z3880⟩,⟨⟨Z247,Z5268,Z247,Z247⟩,⟨(R u29 Z1468 29),(R (R Z7576 u24 24) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2670,Z4219⟩,⟨⟨Z486,(R Z5490 u106 106),Z486,Z486⟩,Z1761,(R u63 (R u60 Z3005 60) 63),Z4600⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5710 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u104 Z2072 104),Z3489,(R Z4925 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5121,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1286 93),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u49 Z2505 49),(R Z4022 u106 106)⟩,⟨⟨Z289,Z5322,Z289,Z289⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7678 u24 24) u88 88),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,Z2764,Z4318⟩,⟨⟨Z536,Z5545,Z536,Z536⟩,(R u44 Z1832 44),(R (R u60 Z3074 60) u64 64),Z4746⟩,⟨⟨Z932,(R Z5770 u106 106),Z932,Z932⟩,Z2229,Z3613,Z4960⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5158 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1352,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),Z1352,Z1352⟩,(R u49 Z2525 49),(R Z4094 u106 106)⟩,⟨⟨(R u103 Z333 103),Z5377,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u29 Z1556 29),(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z4444 u106 106)⟩,⟨⟨Z599,(R Z5610 u106 106),Z599,Z599⟩,(R Z1945 u40 40),(R u128 (R (R Z3316 u124 124) u126 126) 128),Z4828⟩,⟨⟨Z991,(R (R Z6779 u16 16) u80 80),Z991,Z991⟩,(R u44 Z2257 44),Z3735,(R Z4996 u91 91)⟩⟩,⟨⟨⟨Z181,Z5225,Z181,Z181⟩,⟨Z1414,(R (R Z7456 u16 16) u80 80),Z1414,Z1414⟩,(R u49 Z2589 49),Z4151⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5447 u91 91) u106 106),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z2942 u125 125),(R Z4528 u106 106)⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z5663 u91 91),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,(R u104 (R u103 Z2012 103) 104),Z3395,(R Z4869 u106 106)⟩,⟨⟨(R Z1040 u88 88),Z6904,(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2329,Z3823,(R Z5036 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5091,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,(R (R Z7073 u16 16) u80 80),Z1148,Z1148⟩,(R u45 Z2395 45),Z3884⟩,⟨⟨Z263,Z5273,Z263,Z263⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7641 u24 24) u88 88),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R Z2679 u124 124),Z4232⟩,⟨⟨Z497,Z5516,Z497,Z497⟩,Z1789,(R (R Z3046 u124 124) u127 127),(R Z4656 u106 106)⟩,⟨⟨Z894,(R Z5718 u106 106),Z894,Z894⟩,(R u104 Z2082 104),Z3528,(R Z4930 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5132 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1307,(R (R Z7332 u24 24) u88 88),Z1307,Z1307⟩,(R u113 Z2509 113),Z4035⟩,⟨⟨Z293,Z5335,Z293,Z293⟩,⟨(R u29 Z1508 29),Z7724,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R Z2782 u126 126),(R Z4342 u106 106)⟩,⟨⟨Z545,Z5553,Z545,Z545⟩,Z1847,(R (R u62 (R Z3182 u61 61) 62) u64 64),Z4758⟩,⟨⟨Z941,(R Z5797 u106 106),Z941,Z941⟩,(R Z2237 u108 108),Z3619,Z4970⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5173 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1357,(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),Z1357,Z1357⟩,(R u113 Z2549 113),Z4103⟩,⟨⟨(R u103 Z341 103),(R Z5398 u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,(R u63 (R u29 Z1566 29) 63),(R u128 Z2871 128),Z4454⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5620,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R Z1950 u40 40),Z3321,(R Z4839 u91 91)⟩,⟨⟨Z998,(R (R Z6783 u16 16) u80 80),Z998,Z998⟩,(R u60 (R u44 Z2262 44) 60),Z3759,Z5003⟩⟩,⟨⟨⟨Z186,Z5237,Z186,Z186⟩,⟨(R u60 Z1420 60),(R (R Z7486 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2603 113),(R Z4162 u106 106)⟩,⟨⟨(R u65 Z440 65),(R Z5457 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1653 u80 80) u88 88),(R u62 (R u60 Z2958 60) 62),Z4555⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5668 u91 91),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R u104 (R u103 Z2057 103) 104),Z3451,Z4907⟩,⟨⟨(R u93 Z1070 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u45 Z2333 45),Z3854,Z5043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5063,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R (R Z6943 u16 16) u80 80),Z1114,Z1114⟩,(R u45 Z2338 45),Z3873⟩,⟨⟨Z191,(R Z5252 u91 91),Z191,Z191⟩,⟨(R u60 Z1432 60),Z7537,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u113 Z2616 113),Z4190⟩,⟨⟨Z459,Z5468,Z459,Z459⟩,(R u113 (R u65 Z1695 65) 113),(R (R (R Z2993 u106 106) u124 124) u126 126),Z4567⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z5687 u91 91) u106 106),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R u104 (R u103 Z2062 103) 104),Z3458,Z4912⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5105,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1195 u88 88),(R (R Z7112 u24 24) u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 (R u103 Z2419 103) 109),Z3984⟩,⟨⟨Z281,(R Z5293 u106 106),Z281,Z281⟩,⟨(R u93 Z1490 93),(R (R Z7650 u24 24) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u62 Z2742 62),Z4262⟩,⟨⟨(R Z508 u106 106),(R Z5528 u91 91),(R Z508 u106 106),(R Z508 u106 106)⟩,Z1818,(R u60 (R u44 Z3055 44) 60),Z4734⟩,⟨⟨Z920,Z5738,Z920,Z920⟩,(R u44 Z2152 44),Z3566,Z4946⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5142,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1335,(R (R Z7401 u16 16) u80 80),Z1335,Z1335⟩,(R u113 Z2514 113),Z4058⟩,⟨⟨Z299,(R (R Z5356 u91 91) u106 106),Z299,Z299⟩,(R u93 Z1529 93),(R Z2810 u39 39),(R Z4396 u106 106)⟩,⟨⟨(R Z562 u91 91),(R (R Z5591 u91 91) u106 106),(R Z562 u91 91),(R Z562 u91 91)⟩,Z1860,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4792 u106 106)⟩,⟨⟨Z981,(R Z5838 u106 106),Z981,Z981⟩,(R u44 Z2243 44),Z3671,Z4982⟩⟩,⟨⟨⟨Z162,Z5198,Z162,Z162⟩,⟨Z1370,(R (R Z7438 u16 16) u80 80),Z1370,Z1370⟩,(R u113 Z2556 113),Z4136⟩,⟨⟨Z354,Z5433,Z354,Z354⟩,(R u93 Z1582 93),(R u128 (R u104 Z2880 104) 128),(R Z4494 u91 91)⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5638,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,(R u104 Z1966 104),Z3337,Z4849⟩,⟨⟨Z1024,(R (R Z6819 u24 24) u88 88),Z1024,Z1024⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3765,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5076 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1128,(R (R Z6973 u24 24) u88 88),Z1128,Z1128⟩,(R u109 Z2364 109),Z3877⟩,⟨⟨(R u65 Z221 65),(R Z5261 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1456,(R (R Z7569 u24 24) u88 88),Z1456,Z1456⟩,Z2647,(R Z4206 u91 91)⟩,⟨⟨Z476,Z5476,Z476,Z476⟩,Z1736,(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z4595 u106 106)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5694 u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u104 (R u103 Z2066 103) 104),Z3465,Z4922⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5117,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1199 u88 88),(R (R Z7192 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z4002 u91 91)⟩,⟨⟨Z285,Z5303,Z285,Z285⟩,⟨(R u29 Z1501 29),(R (R Z7657 u24 24) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2750,Z4296⟩,⟨⟨Z512,Z5537,Z512,Z512⟩,(R u44 Z1826 44),(R u60 (R u44 Z3066 44) 60),Z4741⟩,⟨⟨Z926,Z5756,Z926,Z926⟩,(R u44 Z2197 44),Z3591,(R Z4954 u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5151,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1347,(R (R Z7412 u16 16) u80 80),Z1347,Z1347⟩,(R u113 Z2518 113),(R Z4074 u91 91)⟩,⟨⟨Z328,(R Z5366 u106 106),Z328,Z328⟩,Z1553,(R Z2835 u127 127),Z4430⟩,⟨⟨(R u44 Z585 44),(R Z5601 u106 106),(R u44 Z585 44),(R u44 Z585 44)⟩,(R u109 (R u103 Z1912 103) 109),(R u128 (R (R (R Z3313 u124 124) u126 126) u127 127) 128),Z4808⟩,⟨⟨(R Z986 u91 91),(R (R Z6736 u24 24) u88 88),(R Z986 u91 91),(R Z986 u91 91)⟩,(R u60 (R u44 Z2254 44) 60),Z3707,Z4987⟩⟩,⟨⟨⟨Z176,Z5212,Z176,Z176⟩,⟨Z1382,(R (R Z7447 u16 16) u80 80),Z1382,Z1382⟩,(R u49 Z2586 49),(R Z4144 u91 91)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z5439,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,(R (R Z1628 u24 24) u64 64),(R u113 Z2927 113),Z4515⟩,⟨⟨Z714,(R Z5657 u91 91),Z714,Z714⟩,(R u104 (R u103 Z2008 103) 104),Z3385,(R Z4861 u106 106)⟩,⟨⟨(R Z1036 u88 88),(R (R Z6825 u24 24) u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u109 Z2318 109),Z3774,Z5023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5084,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1145 u88 88),(R (R Z7053 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u63 (R u45 Z2385 45) 63),Z3881⟩,⟨⟨Z249,(R Z5270 u106 106),Z249,Z249⟩,⟨(R u29 Z1470 29),Z7630,(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2673,Z4220⟩,⟨⟨Z488,Z5495,Z488,Z488⟩,(R Z1762 u106 106),(R u63 (R u60 Z3006 60) 63),(R Z4651 u106 106)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5711,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u104 Z2073 104),Z3498,Z4926⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5122,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1287 93),Z7311,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2506 113),(R Z4024 u106 106)⟩,⟨⟨Z290,Z5327,Z290,Z290⟩,⟨(R u29 Z1505 29),(R (R Z7685 u24 24) u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2773,(R Z4322 u91 91)⟩,⟨⟨Z539,Z5546,Z539,Z539⟩,(R u44 Z1833 44),(R (R u62 (R Z3179 u61 61) 62) u64 64),Z4747⟩,⟨⟨Z933,Z5774,Z933,Z933⟩,Z2230,Z3614,Z4961⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5159,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1354,(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),Z1354,Z1354⟩,(R u49 Z2527 49),(R Z4095 u106 106)⟩,⟨⟨Z334,Z5378,Z334,Z334⟩,(R u63 (R u29 Z1557 29) 63),(R (R (R Z2866 u24 24) u40 40) u64 64),Z4446⟩,⟨⟨Z605,Z5612,Z605,Z605⟩,(R Z1946 u40 40),Z3318,Z4829⟩,⟨⟨Z992,(R (R Z6780 u16 16) u80 80),Z992,Z992⟩,(R u60 (R u44 Z2258 44) 60),Z3738,(R Z4997 u91 91)⟩⟩,⟨⟨⟨Z182,(R Z5228 u106 106),Z182,Z182⟩,⟨Z1416,(R (R Z7476 u16 16) u80 80),Z1416,Z1416⟩,(R u49 Z2590 49),Z4152⟩,⟨⟨Z406,(R Z5448 u91 91),Z406,Z406⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2946,Z4534⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z5665 u91 91) u106 106),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,(R u104 (R u103 Z2013 103) 104),Z3397,(R Z4884 u106 106)⟩,⟨⟨(R Z1041 u88 88),(R (R Z6905 u24 24) u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u45 Z2330 45),Z3826,(R Z5037 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5092,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,(R (R Z7076 u16 16) u80 80),Z1167,Z1167⟩,(R u63 (R u45 Z2398 45) 63),Z3885⟩,⟨⟨Z265,(R Z5278 u106 106),Z265,Z265⟩,⟨(R u93 Z1484 93),(R (R Z7643 u24 24) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2680 u124 124),Z4235⟩,⟨⟨Z499,(R Z5522 u91 91),Z499,Z499⟩,(R Z1791 u39 39),(R (R (R Z3047 u91 91) u124 124) u127 127),(R Z4659 u106 106)⟩,⟨⟨Z904,Z5719,Z904,Z904⟩,(R u109 Z2121 109),Z3531,Z4931⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5133 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1322,(R (R Z7341 u24 24) u88 88),Z1322,Z1322⟩,(R u113 Z2510 113),Z4036⟩,⟨⟨Z294,(R Z5340 u91 91),Z294,Z294⟩,⟨(R u62 (R u29 Z1509 29) 62),Z7730,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R Z2784 u126 126),Z4346⟩,⟨⟨Z547,(R Z5566 u106 106),Z547,Z547⟩,Z1848,(R u62 (R Z3183 u61 61) 62),Z4763⟩,⟨⟨Z959,(R Z5798 u106 106),Z959,Z959⟩,(R Z2238 u108 108),Z3620,(R Z4972 u106 106)⟩⟩,⟨⟨⟨Z139,Z5178,Z139,Z139⟩,⟨Z1358,(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),Z1358,Z1358⟩,(R u113 Z2550 113),Z4123⟩,⟨⟨(R u103 Z344 103),Z5404,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u29 Z1567 29),(R u104 Z2872 104),(R (R Z4487 u91 91) u106 106)⟩,⟨⟨(R Z615 u108 108),Z5621,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u104 Z1954 104),Z3323,(R (R Z4842 u91 91) u106 106)⟩,⟨⟨Z999,(R (R Z6784 u16 16) u80 80),Z999,Z999⟩,(R u44 Z2264 44),Z3761,Z5006⟩⟩,⟨⟨⟨Z187,(R Z5240 u106 106),Z187,Z187⟩,⟨(R u60 Z1422 60),(R (R Z7489 u24 24) u88 88),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u113 Z2604 113),Z4165⟩,⟨⟨(R u65 Z441 65),Z5458,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u49 (R u1 Z1669 1) 49),(R u62 (R u60 Z2959 60) 62),Z4556⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5673 u91 91) u106 106),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R u104 (R u103 Z2058 103) 104),Z3452,Z4908⟩,⟨⟨(R u93 Z1076 93),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u45 Z2334 45),Z3860,Z5047⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15733 ok15733)
