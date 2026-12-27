import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s37671 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224719085) (lf 140754334302278) (lf 57349)) (node (lf 532511) (lf 116559171977246) (lf 9002983975657512042532) (lf 532511)) (node (lf 9076653869361651925142) (lf 7084369463003828371480) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 954862084565925940) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 79790579942186610048679940) (lf 3309861) (lf 972852292208689160) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 95665028186147) (lf 8781532985775163473976) (lf 26940786663461)) (node (lf 4094074925) (lf 954862082686615582) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 112157702864972) (lf 16980353229) (lf 16980353229))) (node (node (lf 783705509597364358) (lf 3539285) (lf 9002983962463372509196) (lf 783705509597364358)) (node (lf 846771849111306380) (lf 123152819290147) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 127008023044231) (lf 8264952085320225423400) (lf 127008023044231) (lf 127008023044231)) (node (lf 6912794663) (lf 698139315632504846) (lf 6912794663) (lf 6912794663))) (node (node (lf 47832447049751) (lf 878297594512916496) (lf 7305793440084505690132) (lf 47832447049751)) (node (lf 16308953267) (lf 7527091316375616405520) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 7896125292435443646508) (lf 14430134419) (lf 14430134419)) (node (lf 13651122103080490516530) (lf 882796796832153638) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 1597587) (lf 141304157438144) (lf 1130537662861443182) (lf 1597587)) (node (lf 303139) (lf 878296496611885096) (lf 7305793449980110340134) (lf 303139)) (node (lf 3825639465) (lf 1008889885857792024) (lf 3825639465) (lf 3825639465)) (node (lf 6510288969) (lf 918834387058524214) (lf 6510288969) (lf 6510288969))) (node (node (lf 756688309476966532) (lf 3211569) (lf 9076689871766028861448) (lf 756688309476966532)) (node (lf 31339370061833) (lf 1135006073083625524) (lf 1153052358839484472) (lf 31339370061833)) (node (lf 4228309039) (lf 105558351282206) (lf 4228309039) (lf 4228309039)) (node (lf 15101305049) (lf 1130481580922486792) (lf 15101305049) (lf 15101305049))) (node (node (lf 79724190736521) (lf 3514795) (lf 7231952417295469838350) (lf 79724190736521)) (node (lf 61026049777679) (lf 783705503086919696) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 92364211814440) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1107970730014720014) (lf 16040960235) (lf 16040960235))) (node (node (lf 963870385950048390) (lf 89620398456856) (lf 9076545764274534137878) (lf 963870385950048390)) (node (lf 101716973740197) (lf 1134986279256653840) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530437) (lf 819750794525327406) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329169461) (lf 138001863180336) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13221568645) (lf 3178761) (lf 6789068426640514777096) (lf 13221568645)) (node (lf 125906229469349) (lf 1134999476013858856) (lf 1071957873766367280) (lf 125906229469349)) (node (lf 864792845495992488) (lf 954855485616750622) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 680011) (lf 918839882334961728) (lf 680011) (lf 680011))) (node (node (lf 3020038157) (lf 3391803) (lf 7969660049559096819724) (lf 3020038157)) (node (lf 3020251147) (lf 107215269249088) (lf 1153055658179723332) (lf 3020251147)) (node (lf 1153027620231151800) (lf 1135019264605519902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 1062934733338279944) (lf 1892547) (lf 1892547))) (node (node (lf 1220629) (lf 3408241) (lf 8781623034677966864398) (lf 1220629)) (node (lf 35737416622125) (lf 756683907067609104) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249124504285601103884) (lf 6641611587432091074604) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104127590605) (lf 1130538756333289492) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 48929945329673) (lf 89620398850072) (lf 8781623039076013375510) (lf 48929945329673)) (node (lf 9002839869819446395028) (lf 774702701744472088) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 1135002771931070510) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 974903) (lf 1130512370469748792) (lf 974903) (lf 974903)))) (node (node (node (lf 2617434119) (lf 3391773) (lf 7969732104954111623176) (lf 2617434119)) (node (lf 88859811120682653817520134) (lf 963864889196724268) (lf 1071975465952673840) (lf 88859811120682653817520134)) (node (lf 1564851) (lf 1135001672419213342) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 9298122889031309770816) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 918828891447050372) (lf 3293511) (lf 7305739392490930634764) (lf 918828891447050372)) (node (lf 26941055082509) (lf 112155421147203) (lf 1153051261475323992) (lf 26941055082509)) (node (lf 46734412128261) (lf 6641602578033813061672) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564517) (lf 85221546786828) (lf 7852564517) (lf 7852564517))) (node (node (lf 117110136316053) (lf 3359103) (lf 7231862348601457147924) (lf 117110136316053)) (node (lf 62126769446929) (lf 6715398548333900709904) (lf 62126769446929) (lf 62126769446929)) (node (lf 12322848423038629232654) (lf 819749697698054188) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7449927759) (lf 1130494776941264932) (lf 7449927759) (lf 7449927759))) (node (node (lf 972861642219094152) (lf 107214061027358) (lf 1062939679261065252) (lf 972861642219094152)) (node (lf 93696104730989123407757334) (lf 756688307798474776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 864790089333997620) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974905) (lf 1130537660042870852) (lf 974905) (lf 974905))))) (node (node (node (node (lf 1138821) (lf 9445872513900345000124) (lf 1130534362850115672) (lf 1138821)) (node (lf 6509813785) (lf 117653516083230) (lf 1153055656032239652) (lf 6509813785)) (node (lf 1515577) (lf 864774696171208728) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1135006070466281524) (lf 1777753) (lf 1777753))) (node (node (lf 79791760605869320014209030) (lf 3227943) (lf 7231952413996934955016) (lf 79791760605869320014209030)) (node (lf 31339370061863) (lf 1135002774548742190) (lf 8707755016679445807160) (lf 31339370061863)) (node (lf 8389107757) (lf 1135006070465789982) (lf 8389107757) (lf 8389107757)) (node (lf 778327) (lf 1008918474234003532) (lf 778327) (lf 778327))) (node (node (lf 1187857) (lf 3490135) (lf 9076897039547911536652) (lf 1187857)) (node (lf 8707709974640019669132) (lf 1135030262339436640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1035945575395639430) (lf 819747496393097256) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 85221681004558) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615582834835) (lf 864770297789153296) (lf 7969885233938512265236) (lf 100615582834835)) (node (lf 31339638579221) (lf 819734304535265296) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158341) (lf 94565516820524) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 1130522264866586662) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1409359877) (lf 3195139) (lf 140754334629998) (lf 1409359877)) (node (lf 1400995) (lf 819747494782369827) (lf 7969885243834116915238) (lf 1400995)) (node (lf 3825541145) (lf 963853890657894424) (lf 3825541145) (lf 3825541145)) (node (lf 119311441764505) (lf 954863184077553718) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 1006739467) (lf 3375413) (lf 9076770936559321677832) (lf 1006739467)) (node (lf 101716168335525) (lf 954863187500105782) (lf 8707755023276515573828) (lf 101716168335525)) (node (lf 516143) (lf 105560632983582) (lf 516143) (lf 516143)) (node (lf 1153045214564942040) (lf 738675560167014408) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 79724123619464) (lf 3178857) (lf 9002839848374808018958) (lf 79724123619464)) (node (lf 91277957943850287122137102) (lf 79169669283856) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 99740291179273090748661770) (lf 1134999473396187176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 738675560972320788) (lf 15772246187) (lf 15772246187))) (node (node (lf 31337759301653) (lf 774708756306296856) (lf 972859988790083606) (lf 31337759301653)) (node (lf 134702322573461) (lf 79172354031632) (lf 134702322573461) (lf 134702322573461)) (node (lf 117112149942421) (lf 819750797209681966) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461493) (lf 138003205521456) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11074183301) (lf 3293449) (lf 1153002877594271752) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 878297596391964716) (lf 891820483057057840) (lf 8412490009117514285188)) (node (lf 516157) (lf 1134999473395925022) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 918839884616663104) (lf 1810635) (lf 1810635))) (node (node (lf 81000834017446539126980612) (lf 3375425) (lf 7231862344203410636812) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 1008913531800387648) (lf 9076770970644182138950) (lf 90068884478223274941366282)) (node (lf 140750441906360) (lf 7516831774) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925283) (lf 1098963530357309448) (lf 1925283) (lf 1925283))) (node (node (lf 3556974613) (lf 3252619) (lf 9076861011850404134926) (lf 3556974613)) (node (lf 26941189333009) (lf 9297915697060171284496) (lf 26941189333009) (lf 26941189333009)) (node (lf 14832738501) (lf 8264925065921484406828) (lf 14832738501) (lf 14832738501)) (node (lf 1135037413930598604) (lf 85222217875478) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 48932092846089) (lf 1008895936929988632) (lf 747687701318516772) (lf 48932092846089)) (node (lf 31339772796967) (lf 83568118448152) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834291348) (lf 1008901980485697582) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805995245751) (lf 1071957876786708536) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 10134560903) (lf 3522845) (lf 9076536749378697986056) (lf 10134560903)) (node (lf 127005338443943) (lf 1135001675037114412) (lf 1099008059235991600) (lf 127005338443943)) (node (lf 1466539) (lf 95662343831582) (lf 1466539) (lf 1466539)) (node (lf 794717) (lf 112157702848584) (lf 794717) (lf 794717))) (node (node (lf 43432789811215) (lf 3391821) (lf 9076626823570268815372) (lf 43432789811215)) (node (lf 59926403915789) (lf 117658683621454) (lf 9076897081329353392216) (lf 59926403915789)) (node (lf 125908377247941) (lf 774711500119310376) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 891797947766325260) (lf 15906676901) (lf 15906676901))) (node (node (lf 954862087250813074) (lf 3473791) (lf 1153011674492731412) (lf 954862087250813074)) (node (lf 91882494649641645491191824) (lf 7822203192758487072784) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101173905) (lf 7896071249239915102252) (lf 15101173905) (lf 15101173905)) (node (lf 16040935654) (lf 882795697320525860) (lf 16040935654) (lf 16040935654))) (node (node (lf 972878684850651272) (lf 100060054863902) (lf 140748494602276) (lf 972878684850651272)) (node (lf 105015777091735) (lf 7527046284777389129752) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881991) (lf 9298023803242437673012) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852466233) (lf 140754334285892) (lf 7852466233) (lf 7852466233))))) (node (node (node (node (lf 1138823) (lf 210014640652350) (lf 1071986464089030764) (lf 1138823)) (node (lf 204817) (lf 7516479518) (lf 1098969576328527910) (lf 204817)) (node (lf 3825655861) (lf 9298023787849274884120) (lf 3825655861) (lf 3825655861)) (node (lf 6510288983) (lf 7822284278442500816950) (lf 6510288983) (lf 6510288983))) (node (node (lf 92919001325703) (lf 3326251) (lf 8781478916191355863048) (lf 92919001325703)) (node (lf 3825541159) (lf 918833290969448500) (lf 9002983986652628320312) (lf 3825541159)) (node (lf 16980123837) (lf 100060793061406) (lf 16980123837) (lf 16980123837)) (node (lf 778271) (lf 123152819290190) (lf 778271) (lf 778271))) (node (node (lf 1140973577) (lf 3391835) (lf 7305649321597894688782) (lf 1140973577)) (node (lf 34637904994343) (lf 6346364587667236257808) (lf 34637904994343) (lf 34637904994343)) (node (lf 40136939708425) (lf 864783492264230952) (lf 40136939708425) (lf 40136939708425)) (node (lf 925797) (lf 891797947900542990) (lf 925797) (lf 925797))) (node (node (lf 118209782161559) (lf 79170072240144) (lf 9076770943156391444500) (lf 118209782161559)) (node (lf 31339638464533) (lf 7896071233846752313360) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 963864885774172204) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 1098969578946330662) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483134469) (lf 3326211) (lf 140754334679156) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 92369916067880) (lf 1153051258119880742) (lf 88253503491431971867082756)) (node (lf 101717107974297) (lf 774711497837576222) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311374647448) (lf 1135007169977909302) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 13624254603) (lf 3522869) (lf 1153051256106614792) (lf 13624254603)) (node (lf 828755251310133384) (lf 100063074869302) (lf 8781623064364780814404) (lf 828755251310133384)) (node (lf 12819292335) (lf 116553870278686) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 137997836484616) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5570224147) (lf 3391851) (lf 8707745986390446866446) (lf 5570224147)) (node (lf 131403384938639) (lf 963849490866094096) (lf 131403384938639) (lf 131403384938639)) (node (lf 1053954476615417994) (lf 92366493564968) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930605) (lf 1130511268542185492) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5972893719) (lf 810737553325326360) (lf 7969822184643240591382) (lf 5972893719)) (node (lf 134702591025317) (lf 954842293356625936) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510599237781) (lf 7822284274044454305838) (lf 121510599237781) (lf 121510599237781)) (node (lf 1135041812513980596) (lf 138005084799024) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1105927) (lf 3293453) (lf 7969669054559328321544) (lf 1105927)) (node (lf 30239724216359) (lf 878307491996762156) (lf 140750642249776) (lf 30239724216359)) (node (lf 516139) (lf 864785690750451742) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 105560633098304) (lf 1827019) (lf 1827019))) (node (node (lf 95117487743109) (lf 3195205) (lf 9002749775282748817420) (lf 95117487743109)) (node (lf 11745452171) (lf 1135012670153392192) (lf 9076861042636729712710) (lf 11745452171)) (node (lf 680003) (lf 1135023662652096542) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 140747891343368) (lf 1876069) (lf 1876069))) (node (node (lf 5704425477) (lf 3219847) (lf 6789077440436839301140) (lf 5704425477)) (node (lf 62125695688721) (lf 7084324422609508073488) (lf 62125695688721) (lf 62125695688721)) (node (lf 130305886822541) (lf 810742496161595436) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 891797948437413910) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101715094462601) (lf 1134996726496591896) (lf 8707610890496253411364) (lf 101715094462601)) (node (lf 65424767508503) (lf 83570400149528) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 963865985285799982) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805928128694) (lf 891820488761327684) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 11208351879) (lf 3473695) (lf 7231871349203642138632) (lf 11208351879)) (node (lf 100617059360903) (lf 107214061240366) (lf 1108016358136594480) (lf 100617059360903)) (node (lf 2056363) (lf 1008901980485435422) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 138546787237960) (lf 8389369933) (lf 8389369933))) (node (node (lf 25840603750407) (lf 3539277) (lf 8781532961585907662860) (lf 25840603750407)) (node (lf 90673421238059478307651596) (lf 7516831811) (lf 1153052362329145452) (lf 90673421238059478307651596)) (node (lf 954875284410613892) (lf 9297933724652820332584) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892455) (lf 1062934733606715404) (lf 1892455) (lf 1892455))) (node (node (lf 1237015) (lf 684626312694005776) (lf 1062930883168043028) (lf 1237015)) (node (lf 3691421747) (lf 9297942718657935556624) (lf 3691421747) (lf 3691421747)) (node (lf 1835152) (lf 918828887084433452) (lf 1835152) (lf 1835152)) (node (lf 16040902830) (lf 1130522264732368932) (lf 16040902830) (lf 16040902830))) (node (node (lf 761877) (lf 107215269134366) (lf 7305793448880598712356) (lf 761877)) (node (lf 135802102669463) (lf 8264925054926368129048) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 1135006070465953844) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056435) (lf 1130533262130511942) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1204363) (lf 141304224555201) (lf 1130538762238869612) (lf 1204363)) (node (lf 794641) (lf 138549404860446) (lf 7305739406784581795878) (lf 794641)) (node (lf 3825655833) (lf 83570400493592) (lf 3825655833) (lf 3825655833)) (node (lf 6510288981) (lf 100060793208886) (lf 6510288981) (lf 6510288981))) (node (node (lf 92919001391241) (lf 3359023) (lf 8781532959386884407304) (lf 92919001391241)) (node (lf 3288670245) (lf 963869287243235380) (lf 9076861034940148318264) (lf 3288670245)) (node (lf 1564735) (lf 100063074762782) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 1135024762163953750) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 26939175837705) (lf 3318163) (lf 1062927584633159694) (lf 26939175837705)) (node (lf 25841409253391) (lf 8264825971336519286800) (lf 25841409253391) (lf 25841409253391)) (node (lf 5973286981) (lf 7896071247040891846696) (lf 5973286981) (lf 5973286981)) (node (lf 598057) (lf 1062934733740933134) (lf 598057) (lf 598057))) (node (node (lf 963853893275631750) (lf 79172353941520) (lf 738672805482364950) (lf 963853893275631750)) (node (lf 93091568025198314593337380) (lf 954842291477479440) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762089264516544363790356) (lf 7527082325669036064814) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566549) (lf 140748629696550) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 8781280757807751200776) (lf 4630814725)) (node (lf 99517413531813) (lf 954855490918711336) (lf 882806686598234160) (lf 99517413531813)) (node (lf 106115288703145) (lf 864783491727163422) (lf 106115288703145) (lf 106115288703145)) (node (lf 761939) (lf 963875879145504832) (lf 761939) (lf 761939))) (node (node (lf 7453250302387237781643) (lf 3506487) (lf 1153055654153191432) (lf 7453250302387237781643)) (node (lf 101166412513416) (lf 107215269199936) (lf 9076861041537218084932) (lf 101166412513416)) (node (lf 11806208975238779568176) (lf 138546787188766) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 891797947497889800) (lf 1876163) (lf 1876163))) (node (node (lf 12013723795) (lf 3342701) (lf 8707754993589701623822) (lf 12013723795)) (node (lf 1071961176664260750) (lf 6346436645261274316816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12249124504285601153092) (lf 963862686750916648) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 110016382146554406048989228) (lf 1130522263658627092) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1677893641) (lf 878307490654584856) (lf 8707745990788493377558) (lf 1677893641)) (node (lf 134702322458773) (lf 1008885488885170192) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 954858784151896110) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041811574325428) (lf 17181925424) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 4764803079) (lf 3277077) (lf 6125057697579801018376) (lf 4764803079)) (node (lf 56628540203047) (lf 918841537910636588) (lf 1098987168514752560) (lf 56628540203047)) (node (lf 1548467) (lf 954857684640038942) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 954868681635692608) (lf 2056403) (lf 2056403))) (node (node (lf 774698310208405636) (lf 3162439) (lf 1062926485121531916) (lf 774698310208405636)) (node (lf 1417261) (lf 123158389325896) (lf 1153055658313941062) (lf 1417261)) (node (lf 1728707) (lf 123152819290142) (lf 1728707) (lf 1728707)) (node (lf 827429) (lf 698140415009931276) (lf 827429) (lf 827429))) (node (node (lf 117108257235091) (lf 3441021) (lf 1153003977911222292) (lf 117108257235091)) (node (lf 62126769446957) (lf 7822194185559232315408) (lf 62126769446957) (lf 62126769446957)) (node (lf 61029271330887) (lf 7084369473998944649260) (lf 61029271330887) (lf 61029271330887)) (node (lf 7584210991) (lf 1071941933532561430) (lf 7584210991) (lf 7584210991))) (node (node (lf 119307280490633) (lf 94568939094046) (lf 1153012775078117412) (lf 119307280490633)) (node (lf 93694038668630720082395158) (lf 7084306412609045069848) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 52232641372183) (lf 7084369478396991160372) (lf 52232641372183) (lf 52232641372183)) (node (lf 974965) (lf 1062957274601717828) (lf 974965) (lf 974965)))) (node (node (node (lf 13356032135) (lf 3178789) (lf 1153012773199069192) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 107214061289518) (lf 140753998102576) (lf 8486285992611741450374)) (node (lf 4362575925) (lf 864790088797028382) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 1135024762163740744) (lf 15101305037) (lf 15101305037))) (node (node (lf 96216999387275) (lf 3539279) (lf 8707754992490189996044) (lf 96216999387275)) (node (lf 103915460010125) (lf 116555749425219) (lf 9076897093423981297774) (lf 103915460010125)) (node (lf 1630279) (lf 783718699374067752) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 1130537656284774412) (lf 7449927751) (lf 7449927751))) (node (node (lf 30238650327059) (lf 756694357259911184) (lf 7231952420594004721684) (lf 30238650327059)) (node (lf 12282405043) (lf 7896017190651223769104) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 94565516771372) (lf 14430150867) (lf 14430150867)) (node (lf 7584210993) (lf 140754334023716) (lf 7584210993) (lf 7584210993))) (node (node (lf 2080563215) (lf 112155286855710) (lf 7969885242734605287460) (lf 2080563215)) (node (lf 135802505322663) (lf 810731500642664472) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 98963563331636) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711436585663037500) (lf 1130537660177088582) (lf 1711436585663037500) (lf 1711436585663037500)))))) (node (node (node (node (node (lf 155659) (lf 141304224719037) (lf 1062968269717995608) (lf 155659)) (node (lf 794655) (lf 116553870237726) (lf 9076770951952484466724) (lf 794655)) (node (lf 9076626847213796245654) (lf 819738699897421848) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 963869283820683316) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 79791760533807327459983364) (lf 3326245) (lf 1098953083654111240) (lf 79791760533807327459983364)) (node (lf 31338833174565) (lf 95668451278894) (lf 9076680890955053170744) (lf 31338833174565)) (node (lf 499765) (lf 963869282075574302) (lf 499765) (lf 499765)) (node (lf 6510338127) (lf 1135019264605536332) (lf 6510338127) (lf 6510338127))) (node (node (lf 95667176464522) (lf 3359063) (lf 9076770938758344933388) (lf 95667176464522)) (node (lf 1062952877763674276) (lf 123156241973344) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 126458200121538) (lf 810740299420041256) (lf 126458200121538) (lf 126458200121538)) (node (lf 16577847527) (lf 698140415144149006) (lf 16577847527) (lf 16577847527))) (node (node (lf 84022336846697872777953286) (lf 810737552788455440) (lf 7969876226739257507860) (lf 84022336846697872777953286)) (node (lf 8929043885775664726162) (lf 819734302253563920) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309182611) (lf 8265060173910305767468) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 1130511269750145062) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 7158066364012550996100) (lf 17248813248) (lf 1108016360619688046) (lf 7158066364012550996100)) (node (lf 319523) (lf 783718705078321192) (lf 7969876236634862157862) (lf 319523)) (node (lf 3825639449) (lf 83570400542744) (lf 3825639449) (lf 3825639449)) (node (lf 5973286937) (lf 1008906378532208694) (lf 5973286937) (lf 5973286937))) (node (node (lf 756688309946753158) (lf 3244337) (lf 1153030365385375752) (lf 756688309946753158)) (node (lf 3825606697) (lf 864791194952532022) (lf 9076897063737167347768) (lf 3825606697)) (node (lf 4228309023) (lf 954868679756480542) (lf 4228309023) (lf 4228309023)) (node (lf 141302345474265) (lf 698139315229851656) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9731956877) (lf 3195235) (lf 7305739393590442262542) (lf 9731956877)) (node (lf 91277957943850287122169894) (lf 810727101253795856) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5302231115) (lf 963862685005971496) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 140754333843470) (lf 15906726091) (lf 15906726091))) (node (node (lf 1253401) (lf 83567380250648) (lf 828744798566744086) (lf 1253401)) (node (lf 101716973740181) (lf 918813494055895056) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771155) (lf 819750794927980590) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576213) (lf 108862053597232) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 10000375941) (lf 3211529) (lf 7969660047360073564168) (lf 10000375941)) (node (lf 99517413499013) (lf 783720896249823267) (lf 1098979471933243440) (lf 99517413499013)) (node (lf 833265998702641304) (lf 963862685005709342) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1558297154291384394) (lf 7822338327135587500096) (lf 1558297154291384394) (lf 1558297154291384394))) (node (node (lf 5167521805) (lf 3506491) (lf 8707529812508821061644) (lf 5167521805)) (node (lf 7181017131) (lf 954870336271843392) (lf 8707836089169320017990) (lf 7181017131)) (node (lf 1153027620231151800) (lf 116553870327838) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 1130533257969762312) (lf 1892515) (lf 1892515))) (node (node (lf 1677893651) (lf 3457393) (lf 9002983963562884136974) (lf 1677893651)) (node (lf 26941189365777) (lf 7895963147455695224848) (lf 26941189365777) (lf 26941189365777)) (node (lf 13758980293) (lf 7084333445201925619756) (lf 13758980293) (lf 13758980293)) (node (lf 139104127590573) (lf 140754333892628) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3825410057) (lf 954852741401444376) (lf 9076770944255903072278) (lf 3825410057)) (node (lf 9002857884217955877012) (lf 783709901133430808) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 918829989012013102) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986667575) (lf 1130522266074546232) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4764917767) (lf 3440925) (lf 8707601867903835865096) (lf 4764917767)) (node (lf 88859811120685952352403462) (lf 1008900885470511148) (lf 1108004263508508720) (lf 88859811120685952352403462)) (node (lf 1564843) (lf 810743593928343582) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 1008911877164236864) (lf 1810525) (lf 1810525))) (node (node (lf 918828891648401540) (lf 3342663) (lf 7969822179145682452492) (lf 918828891648401540)) (node (lf 59926672416805) (lf 954875276826345539) (lf 9003083083436616695896) (lf 59926672416805)) (node (lf 97926681079912863791333380) (lf 7084324435803647606824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 828747552983023628) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136283269) (lf 3383707) (lf 7969732111551181389844) (lf 117110136283269)) (node (lf 91880723694654925561987088) (lf 7084333429808762830864) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12322920488879339945998) (lf 9297978762848117375020) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449927727) (lf 90170355744804) (lf 7449927727) (lf 7449927727))) (node (node (lf 972878684850667668) (lf 98966985670686) (lf 1071946878650023972) (lf 972878684850667668)) (node (lf 101717107957927) (lf 6420241640352802766872) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215052822) (lf 7822284277342989189172) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986683961) (lf 1107993270875504708) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 1204357) (lf 9445872513899808129212) (lf 1130537661385048152) (lf 1204357)) (node (lf 4362330129) (lf 123156241842206) (lf 828753594659766310) (lf 4362330129)) (node (lf 35737953558581) (lf 864774696573861912) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 864791188845625398) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 79791760605869320014209028) (lf 3260711) (lf 7305739390291907379208) (lf 79791760605869320014209028)) (node (lf 26940786663433) (lf 819754099167117364) (lf 1153030368606601272) (lf 26940786663433)) (node (lf 1024061) (lf 864791188308672542) (lf 1024061) (lf 1024061)) (node (lf 6376054815) (lf 1135019264605814860) (lf 6376054815) (lf 6376054815))) (node (node (lf 9346855575561) (lf 3539287) (lf 1153055654421626892) (lf 9346855575561)) (node (lf 1062952877763625100) (lf 138549404860528) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1035945575395639430) (lf 7896026211044618059816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 828747553117241358) (lf 16577781927) (lf 16577781927))) (node (node (lf 118207768879251) (lf 878307490117713936) (lf 8707836061681529323540) (lf 118207768879251)) (node (lf 64325255864371) (lf 864770298124697616) (lf 64325255864371) (lf 64325255864371)) (node (lf 46734814781461) (lf 1135001672419491884) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 1062940781927301158) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 1108019659154571380) (lf 2483101701)) (node (lf 1466531) (lf 819747502097350696) (lf 8707755006783841157158) (lf 1466531)) (node (lf 94298575369917379513745432) (lf 1008889886931681304) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 123709622509721) (lf 963870383332311094) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 9814001136676590682123) (lf 3391797) (lf 1153040260990173192) (lf 9814001136676590682123)) (node (lf 92919941079177) (lf 963870386754863158) (lf 8781541999571487998020) (lf 92919941079177)) (node (lf 516127) (lf 1135012667535654942) (lf 516127) (lf 516127)) (node (lf 843877) (lf 747682759421771784) (lf 843877) (lf 843877))) (node (node (lf 1204243) (lf 3211625) (lf 9076626824669780443150) (lf 1204243)) (node (lf 91277957943849737030778894) (lf 918813493921300496) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15772262603) (lf 918826690477129768) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 747682760227078164) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 48929945346069) (lf 878296495538143256) (lf 1071939182068629526) (lf 48929945346069)) (node (lf 103916265447589) (lf 1134986279256702992) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319253) (lf 864786790799114286) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664330421) (lf 129752774836272) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13221666949) (lf 3326217) (lf 6789077433839769534472) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 810742501865848876) (lf 972885277557686320) (lf 8412526037914533249156)) (node (lf 499763) (lf 783720896249823262) (lf 499763) (lf 499763)) (node (lf 2056413) (lf 9298077853035035983936) (lf 2056413) (lf 2056413))) (node (node (lf 95117487743115) (lf 3408193) (lf 7305649320498383061004) (lf 95117487743115)) (node (lf 11745468587) (lf 105564055928896) (lf 1153040265150922822) (lf 11745468587)) (node (lf 565315) (lf 138546787237918) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1130537656016338952) (lf 1990851) (lf 1990851))) (node (node (lf 5704458261) (lf 3424633) (lf 9003083042754686468110) (lf 5704458261)) (node (lf 62125695688745) (lf 6420241635954756255760) (lf 62125695688745) (lf 62125695688745)) (node (lf 15906480325) (lf 783720900679024684) (lf 15906480325) (lf 15906480325)) (node (lf 1135037413930598572) (lf 828747553654112278) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 84122774184073) (lf 1008913529116033048) (lf 6789149506826970382372) (lf 84122774184073)) (node (lf 31339772796951) (lf 954846689523646488) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761367) (lf 95665028448302) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 1130537659237564472) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11208302727) (lf 3359007) (lf 1153011673687425032) (lf 11208302727)) (node (lf 100616656707719) (lf 810743601377476654) (lf 1108015258624950320) (lf 100616656707719)) (node (lf 1466523) (lf 95662746484766) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 1135019264605519944) (lf 6241820749) (lf 6241820749))) (node (node (lf 43433863553039) (lf 3440973) (lf 7305793435686459179020) (lf 43433863553039)) (node (lf 90671650296583557193433100) (lf 117653516173379) (lf 1153055659521900632) (lf 90671650296583557193433100)) (node (lf 117111747289221) (lf 7822194198753371848744) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 1130512367516958732) (lf 16443547845) (lf 16443547845))) (node (node (lf 7822230218758660702340) (lf 3506559) (lf 747678905225494548) (lf 7822230218758660702340)) (node (lf 91882494649641645491159056) (lf 7895990169053459496976) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1835212) (lf 8265006130714777223212) (lf 1835212) (lf 1835212)) (node (lf 131407344877742) (lf 891802896575283236) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1269907) (lf 107214597963806) (lf 7305739405685070168100) (lf 1269907)) (node (lf 135802505339063) (lf 8264916047727113371672) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881943) (lf 918833285130944564) (lf 122610110881943) (lf 122610110881943)) (node (lf 729145) (lf 972886381565771846) (lf 729145) (lf 729145))))) (node (node (node (node (lf 1204359) (lf 210014640521278) (lf 1130534364192292972) (lf 1204359)) (node (lf 532505) (lf 10939662366) (lf 1107976775717486630) (lf 532505)) (node (lf 35737953558569) (lf 918817891968155672) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973401673) (lf 7896071254737473241142) (lf 5973401673) (lf 5973401673))) (node (node (lf 84122371432581) (lf 3375405) (lf 7305793433487435923464) (lf 84122371432581)) (node (lf 2751782921) (lf 98966985883700) (lf 9076770962947600744504) (lf 2751782921)) (node (lf 12685058221) (lf 954863182198259742) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 138546787516494) (lf 15101321431) (lf 15101321431))) (node (node (lf 26939175854089) (lf 3440987) (lf 9076536752677232869390) (lf 26939175854089)) (node (lf 26941189316623) (lf 6420151563962208682000) (lf 26941189316623) (lf 26941189316623)) (node (lf 5973286983) (lf 7527136365566029725736) (lf 5973286983) (lf 5973286983)) (node (lf 925769) (lf 1130512367651176462) (lf 925769) (lf 925769))) (node (node (lf 118209782145171) (lf 1008895936393117712) (lf 9003074038853966594068) (lf 118209782145171)) (node (lf 64325255864357) (lf 8265006115321614434320) (lf 64325255864357) (lf 64325255864357)) (node (lf 51132995510293) (lf 1008900882047959084) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566579) (lf 1130537658029604902) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 140753998405750) (lf 4630618117)) (node (lf 88255274414894044227608610) (lf 107213658587176) (lf 1153052357631524902) (lf 88255274414894044227608610)) (node (lf 106115288719529) (lf 783718697226534942) (lf 106115288719529) (lf 106115288719529)) (node (lf 123159866687640) (lf 918839882200711232) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 11476787339) (lf 3359031) (lf 9003083039456151584776) (lf 11476787339)) (node (lf 101166412513444) (lf 1135007172595253302) (lf 9076770969544670511172) (lf 101166412513444)) (node (lf 105565935550638) (lf 117653516124190) (lf 105565935550638) (lf 105565935550638)) (node (lf 1892581) (lf 828747552714588168) (lf 1892581) (lf 1892581))) (node (node (lf 10134659219) (lf 3195245) (lf 8781532962685419290638) (lf 10134659219)) (node (lf 855780147877691534) (lf 1008885487810887696) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1679437) (lf 1134999473396236328) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 891797948303196180) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 31337759301641) (lf 819744752580083736) (lf 8781478923887937257494) (lf 31337759301641)) (node (lf 134702591025301) (lf 8265105194513416765456) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771141) (lf 8265006131814288850990) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513849524) (lf 135250333057072) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1006706695) (lf 3162383) (lf 8707538817509052563464) (lf 1006706695)) (node (lf 30239321546759) (lf 94568939323436) (lf 972886377069330480) (lf 30239321546759)) (node (lf 417835) (lf 94562832187422) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 1135012667535769664) (lf 2056415) (lf 2056415))) (node (node (lf 112709673787525) (lf 3227973) (lf 828739301008605196) (lf 112709673787525)) (node (lf 15772016811) (lf 112163272884296) (lf 1153051260267364422) (lf 15772016811)) (node (lf 1614019) (lf 1008923970718318622) (lf 1614019) (lf 1614019)) (node (lf 893029) (lf 140754333794312) (lf 893029) (lf 893029))) (node (node (lf 5704687637) (lf 3375485) (lf 7305586274501646270484) (lf 5704687637)) (node (lf 35737416605737) (lf 774698305577123856) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707854107422429315212) (lf 7822230229749414133804) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413527748780) (lf 1130512368188047382) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 119307280507017) (lf 1134990677303123992) (lf 8781397866791225835556) (lf 119307280507017)) (node (lf 30239992635415) (lf 6346436649659320827928) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254295) (lf 1008901981559586862) (lf 65426915254295) (lf 65426915254295)) (node (lf 1112522164304265398) (lf 1130512371275055172) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13355835527) (lf 3490079) (lf 7969741112153366380552) (lf 13355835527)) (node (lf 127005875364007) (lf 918829986595848227) (lf 140753461166128) (lf 127005875364007)) (node (lf 2056347) (lf 95665028186142) (lf 2056347) (lf 2056347)) (node (lf 761933) (lf 116555749425224) (lf 761933) (lf 761933))) (node (node (lf 43433863667727) (lf 3359055) (lf 9002893890470824935436) (lf 43433863667727)) (node (lf 90673421238059478307602444) (lf 13087146062) (lf 9076897092324469669996) (lf 90673421238059478307602444)) (node (lf 1026932878448541828) (lf 6715398561528040243240) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 909415) (lf 1071941932861472780) (lf 909415) (lf 909415))) (node (node (lf 30238650343447) (lf 89619861585936) (lf 1098959680723877908) (lf 30238650343447)) (node (lf 3557187603) (lf 810727102596153360) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 94563235069996) (lf 1728595) (lf 1728595)) (node (lf 131407344877742) (lf 1062939682415673380) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 499725) (lf 4832124958) (lf 7969876235535350530084) (lf 499725)) (node (lf 100617327796375) (lf 783709905562746904) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 918833287546896436) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056427) (lf 1071965573368102982) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1335435) (lf 17249042656) (lf 140753327317100) (lf 1335435)) (node (lf 794689) (lf 138546787147806) (lf 7969822193439333613606) (lf 794689)) (node (lf 35737953542185) (lf 1134990677303164952) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973385289) (lf 1008906378532159542) (lf 5973385289) (lf 5973385289))) (node (node (lf 6198790635083801870468) (lf 3457327) (lf 1153029265873731592) (lf 6198790635083801870468)) (node (lf 31338833158153) (lf 1008905283517022260) (lf 1153051259327840312) (lf 31338833158153)) (node (lf 4362592311) (lf 1135007169977434142) (lf 4362592311) (lf 4362592311)) (node (lf 15101321433) (lf 1135030259722092640) (lf 15101321433) (lf 15101321433))) (node (node (lf 3288473613) (lf 3375457) (lf 1071934784022118414) (lf 3288473613)) (node (lf 61026049810471) (lf 684626315713904656) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933166948361) (lf 8265006128515753967656) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160192310947151912) (lf 1071941932995690510) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 963870386017198226) (lf 107212048302096) (lf 7305649325995941199894) (lf 963870386017198226)) (node (lf 93091568025198314593337364) (lf 963849490866438160) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 8264952088618760306734) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566517) (lf 140754334040102) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 8781289765007005958152) (lf 9463472261)) (node (lf 95119098552453) (lf 963862690173468712) (lf 891813885987192880) (lf 95119098552453)) (node (lf 106115288703129) (lf 92363808899102) (lf 106115288703129) (lf 106115288703129)) (node (lf 761931) (lf 1008911876090298432) (lf 761931) (lf 761931))) (node (node (lf 1155085) (lf 3522871) (lf 7231763265011608305676) (lf 1155085)) (node (lf 101166412497032) (lf 918839888039215168) (lf 1153051260133146692) (lf 101166412497032)) (node (lf 141300197744825) (lf 954875276826345502) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876131) (lf 1130512367248523272) (lf 1876131) (lf 1876131))) (node (node (lf 14161207443) (lf 3244399) (lf 9002902898769591320590) (lf 14161207443)) (node (lf 1071961176664227982) (lf 6420223621556246741008) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12249052438445024641036) (lf 1008898683024703528) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104127639757) (lf 1062934734143586324) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3825410069) (lf 83567716098072) (lf 7969885235038023893014) (lf 3825410069)) (node (lf 6936804533563976614036) (lf 9298167898639304491024) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 963865983540854830) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 882806692436803640) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1543626759) (lf 3162391) (lf 738665108900970504) (lf 1543626759)) (node (lf 88858040197222780681601030) (lf 94568939372588) (lf 1107994367903711280) (lf 88858040197222780681601030)) (node (lf 1548459) (lf 963864884028997662) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 9298113881832055013440) (lf 1728667) (lf 1728667))) (node (node (lf 918813498284261508) (lf 3211591) (lf 1098955282677366796) (lf 918813498284261508)) (node (lf 26941055131685) (lf 13087146056) (lf 8781713147352444665944) (lf 26941055131685)) (node (lf 1613893) (lf 1135030259721961502) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 738675560435449868) (lf 7315693637) (lf 7315693637))) (node (node (lf 117110136283283) (lf 3473789) (lf 6125057704176870785044) (lf 117110136283283)) (node (lf 62125695672337) (lf 8264916043329066860560) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232104501263) (lf 819749695013699628) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129856700463) (lf 1130537656955863062) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 119309428007061) (lf 107213926793246) (lf 828752495148138532) (lf 119309428007061)) (node (lf 93696104730989123407855654) (lf 756688305114120216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 819754093060210740) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913369) (lf 1130533261996294212) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 7305658333200028598407) (lf 3195173) (lf 828737101985349640) (lf 7305658333200028598407)) (node (lf 8486322021408760414342) (lf 954858789453594670) (lf 7305793459875714990136) (lf 8486322021408760414342)) (node (lf 4362575917) (lf 98960878764062) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 123152819290184) (lf 16980386013) (lf 16980386013))) (node (node (lf 96216999387271) (lf 3375445) (lf 1153030365653811212) (lf 96216999387271)) (node (lf 130304812884133) (lf 1135023665269669972) (lf 1153056760509939822) (lf 130304812884133)) (node (lf 47834058006599) (lf 783718701655769128) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 1107970729880502284) (lf 7449927719) (lf 7449927719))) (node (node (lf 47830836371475) (lf 774708755769425936) (lf 7305739396888977145876) (lf 47830836371475)) (node (lf 12148170899) (lf 8264952072126085890064) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 1135001672419442732) (lf 16309199059) (lf 16309199059)) (node (lf 7584194609) (lf 91269867372582) (lf 7584194609) (lf 7584194609))) (node (node (lf 10551960982613777367054) (lf 10939383838) (lf 8707755005684329529380) (lf 10551960982613777367054)) (node (lf 135801968320663) (lf 8264952076524132401176) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 1135006070466002996) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436585662906428) (lf 1107994370387132486) (lf 1711436585662906428) (lf 1711436585662906428)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 141304224653533) (lf 1130533263338471512) (lf 77978150488493595035746308)) (node (lf 2080579601) (lf 116561319460894) (lf 9076861023945032040484) (lf 2080579601)) (node (lf 9076653869361651826838) (lf 8264961083723387158552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 1008905280094470196) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 79791760605864921497911300) (lf 3162407) (lf 1107960283043069960) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 95665028358190) (lf 1153029269094957112) (lf 22542605918217)) (node (lf 8389107765) (lf 1008905279020367902) (lf 8389107765) (lf 8389107765)) (node (lf 794719) (lf 954875278705459276) (lf 794719) (lf 794719))) (node (node (lf 95667176464518) (lf 3408215) (lf 9003074034455920082956) (lf 95667176464518)) (node (lf 1062944631225090188) (lf 123152819290179) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 117661100425350) (lf 9297969753449839362088) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040911047) (lf 738675560569667598) (lf 16040911047) (lf 16040911047))) (node (node (lf 84023517438318590189256710) (lf 819744752043212816) (lf 8707745989688981749780) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 7896026197850478526480) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 918828889500385324) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 891803996086911014) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1089541) (lf 141304157438144) (lf 1130538762373087342) (lf 1089541)) (node (lf 1351843) (lf 878297596123529256) (lf 8707745999584586399782) (lf 1351843)) (node (lf 4362543145) (lf 8265096191712208519192) (lf 4362543145) (lf 4362543145)) (node (lf 103971162662587912732344344) (lf 100063074959414) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 756688309946753156) (lf 3309873) (lf 8707836055084459556872) (lf 756688309946753156)) (node (lf 3288670217) (lf 100066497462326) (lf 1153056756886061112) (lf 3288670217)) (node (lf 516151) (lf 963875879145439262) (lf 516151) (lf 516151)) (node (lf 17248821469) (lf 698140414741495816) (lf 17248821469) (lf 17248821469))) (node (node (lf 9731956873) (lf 3309923) (lf 7969822180245194080270) (lf 9731956873)) (node (lf 91277957880799342247591950) (lf 819734300642754576) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7181279307) (lf 1008898681950765096) (lf 7181279307) (lf 7181279307)) (node (lf 15906726059) (lf 698140415546802196) (lf 15906726059) (lf 15906726059))) (node (node (lf 1677910037) (lf 107212584501272) (lf 882787994900496406) (lf 1677910037)) (node (lf 134702591025331) (lf 7822338300747308433424) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307530389) (lf 7896026214343152943150) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664576181) (lf 138001997414448) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11074117765) (lf 3227913) (lf 8707529810309797806088) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 783720904101576748) (lf 1107986671322202160) (lf 6641602578041397330052)) (node (lf 864792845495894168) (lf 1008898681950502942) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827037) (lf 7896125303430559924288) (lf 1827037) (lf 1827037))) (node (node (lf 3020005381) (lf 3522875) (lf 9002677717688710758412) (lf 3020005381)) (node (lf 3154468875) (lf 963877535526600768) (lf 8781623065464292442182) (lf 3154468875)) (node (lf 140750441922748) (lf 117653516173342) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990891) (lf 1071941932593037320) (lf 1990891) (lf 1990891))) (node (node (lf 3556941843) (lf 3482023) (lf 9076770939857856561166) (lf 3556941843)) (node (lf 62125695688749) (lf 8264898028930557345808) (lf 62125695688749) (lf 62125695688749)) (node (lf 13758980237) (lf 783720897994670124) (lf 13758980237) (lf 13758980237)) (node (lf 130307497500845) (lf 738675561106538518) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5972893705) (lf 954846689523949592) (lf 9076861016248450646038) (lf 5972893705)) (node (lf 9002857885867424645268) (lf 864774695634059288) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9002984002601856041108) (lf 954858784151945262) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986896983) (lf 1062950677531951160) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 4765048839) (lf 3473693) (lf 8781388844198808289288) (lf 4765048839)) (node (lf 100617059377319) (lf 94568939651116) (lf 140751984590896) (lf 100617059377319)) (node (lf 1564827) (lf 819750793317302302) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 9298167925027583557696) (lf 6510321741) (lf 6510321741))) (node (node (lf 1171471) (lf 3244363) (lf 8707691942095406694412) (lf 1171471)) (node (lf 33538393350157) (lf 112157702848579) (lf 9076870059731589120088) (lf 33538393350157)) (node (lf 97926681115941660810297348) (lf 774711499716657192) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 882790748511567884) (lf 16443613413) (lf 16443613413))) (node (node (lf 810731505810817156) (lf 3408255) (lf 8707601874500905631764) (lf 810731505810817156)) (node (lf 91882494649641645491191848) (lf 783705504831881232) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 12322920488879339913230) (lf 864785691287486508) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449731119) (lf 137999715532836) (lf 7449731119) (lf 7449731119))) (node (node (lf 7969822186296669536392) (lf 98960543219742) (lf 1098968476816900132) (lf 7969822186296669536392)) (node (lf 135802102669491) (lf 6641602569237720039448) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748167) (lf 8265006135112823734324) (lf 119311441748167) (lf 119311441748167)) (node (lf 958553) (lf 1130538759554515012) (lf 958553) (lf 958553))))) (node (node (node (node (lf 1335429) (lf 9335178535360133824700) (lf 1130538760896692312) (lf 1335429)) (node (lf 6509813777) (lf 123151745310750) (lf 882796790993518630) (lf 6509813777)) (node (lf 31339772813353) (lf 8265006119719660945432) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973401685) (lf 7527136373262611120182) (lf 5973401685) (lf 5973401685))) (node (node (lf 84122371432583) (lf 3309863) (lf 7969822176946659196936) (lf 84122371432583)) (node (lf 3288670247) (lf 864790095440904244) (lf 8707836081472738623544) (lf 3288670247)) (node (lf 12953559221) (lf 100060390408222) (lf 12953559221) (lf 12953559221)) (node (lf 778319) (lf 116555749425230) (lf 778319) (lf 778319))) (node (node (lf 1140973581) (lf 3211609) (lf 675618012652552206) (lf 1140973581)) (node (lf 1433647) (lf 684626310210977808) (lf 1433647) (lf 1433647)) (node (lf 48933166964805) (lf 8264961092519480180776) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 882790748645785614) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615582834823) (lf 107212047974416) (lf 8781623037976501747732) (lf 100615582834823)) (node (lf 29140480991253) (lf 7527136352371890192400) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158293) (lf 954857686519414828) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 1130533259983028262) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4630585349) (lf 3227907) (lf 1130538762775740532) (lf 4630585349)) (node (lf 1351717) (lf 864783498371137576) (lf 8707836071577133973542) (lf 1351717)) (node (lf 106115288719541) (lf 9298167903037351002136) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622493337) (lf 1008906379606097974) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 9597722763) (lf 3424565) (lf 9003074032256896827400) (lf 9597722763)) (node (lf 101716168335497) (lf 1008906383028650038) (lf 1153030369411907652) (lf 101716168335497)) (node (lf 12953575607) (lf 112155286896670) (lf 12953575607) (lf 12953575607)) (node (lf 827427) (lf 1130494775062216712) (lf 827427) (lf 827427))) (node (node (lf 1543675923) (lf 3309929) (lf 7305793436785970806798) (lf 1543675923)) (node (lf 131403384971431) (lf 79170071937040) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980235) (lf 9298077839840896450600) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 85222083657748) (lf 1941613) (lf 1941613))) (node (node (lf 1677910025) (lf 783709901133471768) (lf 1107967979624464406) (lf 1677910025)) (node (lf 103916265447573) (lf 7896161305839299887120) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510599237829) (lf 7527136368864564609070) (lf 121510599237829) (lf 121510599237829)) (node (lf 134705544077493) (lf 130852286480432) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13221798021) (lf 3391755) (lf 7231799291609604079624) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 819749701120606252) (lf 1062957271447273520) (lf 8412526040113556504708)) (node (lf 499755) (lf 810742494416699422) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 954868679756595264) (lf 1810587) (lf 1810587))) (node (node (lf 112709673787531) (lf 3522881) (lf 7969732107153134878732) (lf 112709673787531)) (node (lf 11611234443) (lf 105560633008192) (lf 8781713137456840015942) (lf 11611234443)) (node (lf 581699) (lf 1008922871206674462) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1107970729612066824) (lf 1990819) (lf 1990819))) (node (node (lf 46732801155093) (lf 3449251) (lf 9076870019049658892302) (lf 46732801155093)) (node (lf 35737416622097) (lf 6641602564839673528336) (lf 35737416622097) (lf 35737416622097)) (node (lf 13758931085) (lf 810742495758942252) (lf 13758931085) (lf 13758931085)) (node (lf 1067481769849749676) (lf 882790749182656534) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101715094462613) (lf 89620399128600) (lf 7305658340891777351716) (lf 101715094462613)) (node (lf 31339772698647) (lf 963853888912605208) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587207) (lf 1135002771931119662) (lf 48934106587207) (lf 48934106587207)) (node (lf 135805928259798) (lf 1130538758749208632) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 13355786375) (lf 3408159) (lf 747672308155727880) (lf 13355786375)) (node (lf 127005875314855) (lf 819750800632234030) (lf 140753326932016) (lf 127005875314855)) (node (lf 2056371) (lf 954858784151683102) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 123151745400904) (lf 8389369941) (lf 8389369941))) (node (node (lf 25840603750411) (lf 3457357) (lf 7969876222341210996748) (lf 25840603750411)) (node (lf 90673421238059478307651620) (lf 123151745400899) (lf 1153056759033544792) (lf 90673421238059478307651620)) (node (lf 125908377182341) (lf 8264916056523206393896) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547813) (lf 972862741059141644) (lf 16443547813) (lf 16443547813))) (node (node (lf 954862087049461892) (lf 3539327) (lf 7231871355800711905300) (lf 954862087049461892)) (node (lf 91882494649641645356941328) (lf 8264925050528321617936) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1671312) (lf 864785693971841068) (lf 1671312) (lf 1671312)) (node (lf 131407344877742) (lf 1130512369127571492) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1269899) (lf 105564055535646) (lf 8707691955289546227748) (lf 1269899)) (node (lf 101717107859607) (lf 774702706307989528) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 1008905279020531764) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338862694456) (lf 1130522267014070342) (lf 1693418338862694456) (lf 1693418338862694456))))) (node (node (node (node (lf 1335431) (lf 210014103650366) (lf 1130537662727225452) (lf 1335431)) (node (lf 794649) (lf 7516741662) (lf 140748628820006) (lf 794649)) (node (lf 4362543159) (lf 83568118792216) (lf 4362543159) (lf 4362543159)) (node (lf 48934106505241) (lf 8265006136212335362102) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 92918464454789) (lf 3391789) (lf 7969876220142187741192) (lf 92918464454789)) (node (lf 31339370061861) (lf 954862087988478004) (lf 1153040264211398712) (lf 31339370061861)) (node (lf 16980091061) (lf 963870381587218462) (lf 16980091061) (lf 16980091061)) (node (lf 15034212566) (lf 9298167936022699835476) (lf 15034212566) (lf 15034212566))) (node (node (lf 3288473615) (lf 3473755) (lf 747675606690611214) (lf 3288473615)) (node (lf 61026184060967) (lf 684626313029550096) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933166964745) (lf 864783492666884136) (lf 48933166964745) (lf 48933166964745)) (node (lf 925737) (lf 972862741193359374) (lf 925737) (lf 925737))) (node (node (lf 118209782145159) (lf 79172353679376) (lf 9076861015148939018260) (lf 118209782145159)) (node (lf 64324987297813) (lf 864770300809052176) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 1135001672419770412) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679253) (lf 1107976778201088038) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 140754334695542) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 918826693899681832) (lf 9076897053841562697766) (lf 88255274378863047984037892)) (node (lf 106115288719513) (lf 810740295393411102) (lf 106115288719513) (lf 106115288719513)) (node (lf 123159866671256) (lf 105558351347776) (lf 123159866671256) (lf 123159866671256))) (node (node (lf 13624270987) (lf 3408183) (lf 9076870015751124008968) (lf 13624270987)) (node (lf 92919873962120) (lf 105564055601216) (lf 1153040265016705092) (lf 92919873962120)) (node (lf 1581121) (lf 123151745351710) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 882790748243132424) (lf 1925349) (lf 1925349))) (node (node (lf 12013707411) (lf 3244397) (lf 9002893891570336563214) (lf 12013707411)) (node (lf 1071961176664260774) (lf 79172353638416) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928551710733) (lf 954855487496159272) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792429645) (lf 1130512368053829652) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 48929945346057) (lf 864780748853870616) (lf 7305793441184017317910) (lf 48929945346057)) (node (lf 103915996881045) (lf 963849492611383312) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307415701) (lf 864786793483468846) (lf 119311307415701) (lf 119311307415701)) (node (lf 1103514964915290292) (lf 138005219033136) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1543577607) (lf 3244303) (lf 8781325793804024987656) (lf 1543577607)) (node (lf 56628540153895) (lf 107213927022636) (lf 1062958370958917680) (lf 56628540153895)) (node (lf 1414164371881738282) (lf 918828887084204062) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1826971) (lf 7896161332227578953792) (lf 1826971) (lf 1826971))) (node (node (lf 112711552868493) (lf 3293509) (lf 891789696731316236) (lf 112711552868493)) (node (lf 15771984011) (lf 13086867528) (lf 9076870049835984470086) (lf 15771984011)) (node (lf 1630403) (lf 117655261069342) (lf 1630403) (lf 1630403)) (node (lf 958565) (lf 698136016963354636) (lf 958565) (lf 958565))) (node (node (lf 83418980840614172431630340) (lf 3391869) (lf 7969669061156398088212) (lf 83418980840614172431630340)) (node (lf 62125695672361) (lf 7527046280379342618640) (lf 62125695672361) (lf 62125695672361)) (node (lf 61028197556295) (lf 810742498443296812) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 1130522263792844822) (lf 1957999) (lf 1957999))) (node (node (lf 119309428007063) (lf 92369915805726) (lf 9002758795676143108132) (lf 119309428007063)) (node (lf 65424633258023) (lf 6420223625954293252120) (lf 65424633258023) (lf 65424633258023)) (node (lf 47834326425623) (lf 9298167915131978907694) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805122822326) (lf 972885282054144068) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 11208417415) (lf 3522847) (lf 8707610875103090622472) (lf 11208417415)) (node (lf 6715398561535624495238) (lf 918829986596020270) (lf 1108019656671526960) (lf 6715398561535624495238)) (node (lf 9224227824150015983770) (lf 1135002771930857502) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1024093) (lf 1135023662652096584) (lf 1024093) (lf 1024093))) (node (node (lf 81604190059559036492267526) (lf 3408207) (lf 9076680866765797359628) (lf 81604190059559036492267526)) (node (lf 130303739125925) (lf 138546787237955) (lf 1153055660864077932) (lf 130303739125925)) (node (lf 1026937276495052932) (lf 7084333443002902364200) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 843847) (lf 1130534357749841932) (lf 843847) (lf 843847))) (node (node (lf 47830836387863) (lf 79169333739536) (lf 1107966880112836628) (lf 47830836387863)) (node (lf 7717953587) (lf 7527082309176361648144) (lf 7717953587) (lf 7717953587)) (node (lf 5839167571) (lf 954857684640268332) (lf 5839167571) (lf 5839167571)) (node (lf 7584211053) (lf 1071946881670430756) (lf 7584211053) (lf 7584211053))) (node (node (lf 761869) (lf 4832387102) (lf 8707745998485074772004) (lf 761869)) (node (lf 135801968418983) (lf 6715425574329711493144) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 9298077846437966217268) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 1130534361642156102) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597579) (lf 17249042624) (lf 140754334613612) (lf 1597579)) (node (lf 6510092305) (lf 138551552344094) (lf 8707691956389057855526) (lf 6510092305)) (node (lf 4362543157) (lf 8265060162915189489688) (lf 4362543157) (lf 4362543157)) (node (lf 48933972287513) (lf 100063074910262) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 684626317392527492) (lf 3522863) (lf 7969885227341442498568) (lf 684626317392527492)) (node (lf 3825541157) (lf 98966986162228) (lf 9003083065844430651448) (lf 3825541157)) (node (lf 4362592303) (lf 105557948629022) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490649) (lf 698134917183275016) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 3288473609) (lf 3408225) (lf 1107963581577953294) (lf 3288473609)) (node (lf 61026049810447) (lf 756683904920043536) (lf 61026049810447) (lf 61026049810447)) (node (lf 4899512329) (lf 864783494948585512) (lf 4899512329) (lf 4899512329)) (node (lf 7449976939) (lf 1130534357884059662) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026202252887867526) (lf 1134996725959720976) (lf 9076536757075279380502) (lf 7896026202252887867526)) (node (lf 93091568025196665124454420) (lf 1008885487811231760) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974708232082422267924) (lf 810743597954924590) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852564533) (lf 101165472088112) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 1152999579059339272) (lf 10000343173)) (node (lf 125905692598437) (lf 1008898686447255592) (lf 972878680487821360) (lf 125905692598437)) (node (lf 101716973658265) (lf 918826688060915742) (lf 101716973658265) (lf 101716973658265)) (node (lf 778323) (lf 105560633049152) (lf 778323) (lf 778323))) (node (node (lf 1140957195) (lf 3277113) (lf 7969633027961332547596) (lf 1140957195)) (node (lf 1400875) (lf 918839882200670272) (lf 9076870048736472842308) (lf 1400875)) (node (lf 141300197728441) (lf 1008918473160097822) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925351) (lf 972862740790706184) (lf 1925351) (lf 1925351))) (node (node (lf 14161436819) (lf 3285391) (lf 1153030365788028942) (lf 14161436819)) (node (lf 8781505959233624260750) (lf 6641584550441164013584) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124496039062568972) (lf 9298167911833444024360) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104127639725) (lf 1071941933398343700) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5972893717) (lf 107212584845336) (lf 8707754997987748134934) (lf 5972893717)) (node (lf 9002857885867424759972) (lf 1134986279256981520) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 1008901980485648430) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986896951) (lf 1130511270958104632) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 2617368583) (lf 3277079) (lf 6789140484234552836104) (lf 2617368583)) (node (lf 88859811120685952419553314) (lf 107213927071788) (lf 140750776483888) (lf 88859811120685952419553314)) (node (lf 1548443) (lf 1008900880973791262) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 8265105220901695832128) (lf 2056395) (lf 2056395))) (node (node (lf 7527046280383705464964) (lf 3227975) (lf 1107962482066325516) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 138546787188803) (lf 9003074076237361938520) (lf 26941055131661)) (node (lf 46734412161093) (lf 138546787516446) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 747682759690207244) (lf 7315693605) (lf 7315693605))) (node (node (lf 99516071190661) (lf 3506557) (lf 738671705970737172) (lf 99516071190661)) (node (lf 62126769446953) (lf 774698308261478416) (lf 62126769446953) (lf 62126769446953)) (node (lf 61028197523471) (lf 7527091331768779194412) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449960527) (lf 140754333909014) (lf 7449960527) (lf 7449960527))) (node (node (lf 119309428007049) (lf 95668450738206) (lf 891802890870849572) (lf 119309428007049)) (node (lf 93696104730989123407855638) (lf 7822176175558769311768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 8264961099116549947444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913337) (lf 1071964473856475204) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1122313) (lf 3227941) (lf 882780298319101960) (lf 1122313)) (node (lf 8486322024707295297670) (lf 1008901984982138926) (lf 7969876246530466807864) (lf 8486322024707295297670)) (node (lf 532541) (lf 918833285130780702) (lf 532541) (lf 532541)) (node (lf 14832804045) (lf 1135030259721961544) (lf 14832804045) (lf 14832804045))) (node (node (lf 783705509597364358) (lf 3391829) (lf 8707836057283482812428) (lf 783705509597364358)) (node (lf 130303739076749) (lf 1008923977362178134) (lf 1153056760912593012) (lf 130303739076749)) (node (lf 98531217785703672605851654) (lf 810740296735686696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798663) (lf 1130538755796418572) (lf 7986798663) (lf 7986798663))) (node (node (lf 47832446984211) (lf 878296495001272336) (lf 7969822183543728963604) (lf 47832446984211)) (node (lf 16308936883) (lf 810727105280507920) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 918828887218683948) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662171696) (lf 137999849750566) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 253977) (lf 5235040286) (lf 1153030367264423972) (lf 253977)) (node (lf 7010591510958326464662) (lf 810731503327019032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 7896161325630509187124) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436585126035516) (lf 1130538759688732742) (lf 1711436585126035516) (lf 1711436585126035516)))))) (node (node (node (node (node (lf 1106053) (lf 9445872513900345131228) (lf 1071975468972752984) (lf 1106053)) (node (lf 4362330137) (lf 117658683621406) (lf 1153051257985663012) (lf 4362330137)) (node (lf 9076653868811560468630) (lf 819738702581776408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 9298167918430513791028) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 79791760605869319544422404) (lf 3211559) (lf 140746615554056) (lf 79791760605869319544422404)) (node (lf 2751782949) (lf 107214061568046) (lf 7969885253729721565240) (lf 2751782949)) (node (lf 499757) (lf 98963563118622) (lf 499757) (lf 499757)) (node (lf 6376054863) (lf 963882477960216652) (lf 6376054863) (lf 6376054863))) (node (node (lf 95667109314694) (lf 3424599) (lf 9076861010750892507148) (lf 95667109314694)) (node (lf 1062952877763674252) (lf 123158389456992) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 126457193447558) (lf 819747495990444072) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040911015) (lf 747682759824424974) (lf 16040911015) (lf 16040911015))) (node (node (lf 84023517546404981246148614) (lf 864780748316999696) (lf 9076680871163843870740) (lf 84023517546404981246148614)) (node (lf 31339638579237) (lf 8264961079325340647440) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 9298077842039919706156) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 1130512369261789222) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 872488965) (lf 3162371) (lf 140753461534830) (lf 872488965)) (node (lf 1368227) (lf 810740302842593320) (lf 8781532975879558823974) (lf 1368227)) (node (lf 4362543129) (lf 954846691403137048) (lf 4362543129) (lf 4362543129)) (node (lf 123709622509781) (lf 1135007169977630774) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 1138699) (lf 3326257) (lf 8781623031379431981064) (lf 1138699)) (node (lf 3825541129) (lf 100066497511478) (lf 7969885260326791331908) (lf 3825541129)) (node (lf 4228243487) (lf 1008911876090232862) (lf 4228243487) (lf 4228243487)) (node (lf 17248821465) (lf 1130485978969063432) (lf 17248821465) (lf 17248821465))) (node (node (lf 9731940489) (lf 3342691) (lf 8781478919489890746382) (lf 9731940489)) (node (lf 91277957943850287122169870) (lf 864770297587548176) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5302214667) (lf 92366493515816) (lf 5302214667) (lf 5302214667)) (node (lf 16040943819) (lf 1130485979774369812) (lf 16040943819) (lf 16040943819))) (node (node (lf 13745439023113) (lf 756694357796782104) (lf 891795194289455126) (lf 13745439023113)) (node (lf 134702322573477) (lf 9298077826646756917264) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470319301) (lf 8264961095818015064110) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 118757658394672) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221601413) (lf 3260681) (lf 8781316786604770230280) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 783720897659125804) (lf 140749836845104) (lf 8412526040113757855906)) (node (lf 864792845361676440) (lf 92366493253662) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810643) (lf 8265060184905422045248) (lf 1810643) (lf 1810643))) (node (node (lf 5167751181) (lf 3350935) (lf 6789140486433576091660) (lf 5167751181)) (node (lf 7181033515) (lf 1008911880586788928) (lf 9002983994349209714758) (lf 7181033515)) (node (lf 140750441922744) (lf 123151745400862) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925315) (lf 1130534357481406472) (lf 1925315) (lf 1925315))) (node (node (lf 5704425491) (lf 3506547) (lf 8781713106670514438158) (lf 5704425491)) (node (lf 35737416622121) (lf 756683909751963664) (lf 35737416622121) (lf 35737416622121)) (node (lf 130305886871693) (lf 7527055302971760164908) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 747682760361295894) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5973155865) (lf 963859940656201752) (lf 9076870023447705403414) (lf 5973155865)) (node (lf 1499191) (lf 83567715794968) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 963865983540903982) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 1130533261190987832) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 9597689991) (lf 3490077) (lf 9002749773083725561864) (lf 9597689991)) (node (lf 96218610196615) (lf 107213927350316) (lf 1071986461069115440) (lf 96218610196615)) (node (lf 2056383) (lf 864786790262095902) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 1135012667536048192) (lf 8389402717) (lf 8389402717))) (node (node (lf 25840603766799) (lf 3375437) (lf 9002839847275296391180) (lf 25840603766799)) (node (lf 59926672416781) (lf 1135019264605519939) (lf 1153052360986968152) (lf 59926672416781)) (node (lf 97926681115943859833552900) (lf 7527046293573482151976) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 1130511268005314572) (lf 15906676933) (lf 15906676933))) (node (node (lf 954846693886673028) (lf 3441023) (lf 9002749779680795328532) (lf 954846693886673028)) (node (lf 91882494582086001678942224) (lf 783705505234534416) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 100949364644899552838074382) (lf 7527136367765052981292) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110620845065368920025317422) (lf 828752501791981604) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 972878684850667656) (lf 100066497314846) (lf 1107975676205858852) (lf 972878684850667656)) (node (lf 105015777091751) (lf 774702703623634968) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 864790092018352180) (lf 119311441748119) (lf 119311441748119)) (node (lf 958521) (lf 140750642962500) (lf 958521) (lf 958521))))) (node (node (node (node (lf 1597573) (lf 210014640652382) (lf 140754334449752) (lf 1597573)) (node (lf 6510092319) (lf 123158389325854) (lf 972868784883105830) (lf 6510092319)) (node (lf 31339772813337) (lf 864774698855563288) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106603545) (lf 864791189248278582) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 92918464454791) (lf 3326247) (lf 8707691939896383438856) (lf 92918464454791)) (node (lf 31338833174537) (lf 98966985834548) (lf 8781623057767711047736) (lf 31338833174537)) (node (lf 12953559213) (lf 918834384642424862) (lf 12953559213) (lf 12953559213)) (node (lf 6375989279) (lf 117655261069390) (lf 6375989279) (lf 6375989279))) (node (node (lf 26939175854093) (lf 3359067) (lf 738668407435853838) (lf 26939175854093)) (node (lf 26941189349415) (lf 6198790635077291409424) (lf 26941189349415) (lf 26941189349415)) (node (lf 4899528773) (lf 819747498674798632) (lf 4899528773) (lf 4899528773)) (node (lf 1108016365720617126) (lf 1130511268139532302) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 118207768879239) (lf 89619861979152) (lf 9002983966861419020308) (lf 118207768879239)) (node (lf 64324987412517) (lf 7822284257551779889168) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610181) (lf 9298113870836938735660) (lf 64327403610181) (lf 64327403610181)) (node (lf 9224480056519836713138) (lf 1071947981182058534) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1409392645) (lf 3293443) (lf 140753864188020) (lf 1409392645)) (node (lf 29140078370853) (lf 878307491728326696) (lf 9076861025044543668262) (lf 29140078370853)) (node (lf 101717107974313) (lf 1134990677303492632) (lf 101717107974313) (lf 101717107974313)) (node (lf 1008925627905638552) (lf 9298167919530025418806) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 11476770955) (lf 3506485) (lf 9076861008551869251592) (lf 11476770955)) (node (lf 101716168319113) (lf 100066497790006) (lf 8707836088069808390212) (lf 101716168319113)) (node (lf 12953575599) (lf 5235081246) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 85221278351368) (lf 843843) (lf 843843))) (node (node (lf 3422740499) (lf 3342697) (lf 7969876223440722624526) (lf 3422740499)) (node (lf 131404458746023) (lf 954842291477135376) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772246155) (lf 963862685006020648) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930637) (lf 882790749048438804) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3825410071) (lf 783715955561054232) (lf 7305739397988488773654) (lf 3825410071)) (node (lf 101716973625493) (lf 8265096187314162008080) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007239381) (lf 864786791201767470) (lf 134705007239381) (lf 134705007239381)) (node (lf 1135041812513980628) (lf 134150821412912) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 7231862348606289805445) (lf 3244301) (lf 7305586267904576503816) (lf 7231862348606289805445)) (node (lf 1368103) (lf 864785697394393132) (lf 1071964470836232240) (lf 1368103)) (node (lf 516147) (lf 819749693805658142) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 1008911876090347584) (lf 1827027) (lf 1827027))) (node (node (lf 112711552835723) (lf 3547567) (lf 8707601870102859120652) (lf 112711552835723)) (node (lf 15772000427) (lf 107215269527616) (lf 9003074066341757288518) (lf 15772000427)) (node (lf 614467) (lf 116555749425182) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1130538755527983112) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3556941829) (lf 3187075) (lf 1153052356020912142) (lf 3556941829)) (node (lf 62126769446959) (lf 6715389541134645952528) (lf 62126769446959) (lf 62126769446959)) (node (lf 15906480269) (lf 7527082324569524437036) (lf 15906480269) (lf 15906480269)) (node (lf 1135037413930401964) (lf 1130511268676403222) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 119307280507029) (lf 83570400452632) (lf 7969741127546529169444) (lf 119307280507029)) (node (lf 65424767508519) (lf 1008889885857398808) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 954858786031042606) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805928259766) (lf 140754334187576) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 10134610055) (lf 3440927) (lf 6789149491433807593480) (lf 10134610055)) (node (lf 127004935774343) (lf 864786796906020910) (lf 1099009158747635760) (lf 127004935774343)) (node (lf 1400987) (lf 963865983540641822) (lf 1400987) (lf 1400987)) (node (lf 761941) (lf 7516831816) (lf 761941) (lf 761941))) (node (node (lf 43433863536651) (lf 3490125) (lf 8707745985290935238668) (lf 43433863536651)) (node (lf 90673421184014633310388236) (lf 10939662414) (lf 9076870070726705397868) (lf 90673421184014633310388236)) (node (lf 1026937276964839618) (lf 774711502401011752) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369543845) (lf 1130522263121756172) (lf 15369543845) (lf 15369543845))) (node (node (lf 954862087250813060) (lf 734170311808974864) (lf 7969741118750436147220) (lf 954862087250813060)) (node (lf 1466419) (lf 783705507516235792) (lf 1466419) (lf 1466419)) (node (lf 15034056848) (lf 9298023798844391161900) (lf 15034056848) (lf 15034056848)) (node (lf 16040935598) (lf 972867689868099620) (lf 16040935598) (lf 16040935598))) (node (node (lf 172045) (lf 105557613084702) (lf 9076626836764408348708) (lf 172045)) (node (lf 135802102669479) (lf 783709902878392344) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 98963563282484) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072827) (lf 1062958374113345606) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1597575) (lf 1720439936224313406) (lf 1108015261108060268) (lf 1597575)) (node (lf 532497) (lf 13087146014) (lf 7231952430489609371686) (lf 532497)) (node (lf 3825655849) (lf 1008889885857742872) (lf 3825655849) (lf 3825655849)) (node (lf 5973401625) (lf 864791191529979958) (lf 5973401625) (lf 5973401625))) (node (node (lf 92919001325701) (lf 3457325) (lf 8707745983091911983112) (lf 92919001325701)) (node (lf 26940786647049) (lf 954870335466537012) (lf 9003074058645175894072) (lf 26940786647049)) (node (lf 16980091053) (lf 1008906378532012062) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 1135023662652325972) (lf 1843297) (lf 1843297))) (node (node (lf 1140957193) (lf 3490139) (lf 1153012773601722382) (lf 1140957193)) (node (lf 61026184060943) (lf 7895891089861657165840) (lf 61026184060943) (lf 61026184060943)) (node (lf 4899528713) (lf 7822284270745919422504) (lf 4899528713) (lf 4899528713)) (node (lf 7583899689) (lf 1130522263255973902) (lf 7583899689) (lf 7583899689))) (node (node (lf 819738705199775878) (lf 89619862257680) (lf 1153055654958497812) (lf 819738705199775878)) (node (lf 93089501971846011145191444) (lf 79170072281104) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632900) (lf 810743595270570030) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679221) (lf 1130538757541249062) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 8707493781512778776584) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 92369916117032) (lf 1153055656166457382) (lf 88255274414891845003001860)) (node (lf 101717107875993) (lf 819747494782369822) (lf 101717107875993) (lf 101717107875993)) (node (lf 778333) (lf 954868679756546112) (lf 778333) (lf 778333))) (node (node (lf 13624500363) (lf 3424567) (lf 1153052355618258952) (lf 13624500363)) (node (lf 828755251310133384) (lf 105557948653632) (lf 8781713136357328388164) (lf 828755251310133384)) (node (lf 4362543153) (lf 7516782622) (lf 4362543153) (lf 4362543153)) (node (lf 1990885) (lf 1130511267736879112) (lf 1990885) (lf 1990885))) (node (node (lf 14161191059) (lf 3309933) (lf 7969885230639977381902) (lf 14161191059)) (node (lf 1071952929991475342) (lf 1134986279256309776) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928551661581) (lf 9298113868637915480104) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 972862741596012564) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 48932092846103) (lf 864774695835664408) (lf 7969876227838769135638) (lf 48932092846103)) (node (lf 134702859460757) (lf 9298122862643030704144) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771093) (lf 95662746697774) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298262528114529304756) (lf 17181138992) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 2617319431) (lf 3375377) (lf 1153003977105915912) (lf 2617319431)) (node (lf 30239724199943) (lf 918828892922937388) (lf 1071965570347876400) (lf 30239724199943)) (node (lf 1564861) (lf 94563234840606) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 8265096213702441074752) (lf 1728715) (lf 1728715))) (node (node (lf 112711552835717) (lf 3342661) (lf 972854491231944716) (lf 112711552835717)) (node (lf 8633859947400709554314) (lf 117660831105096) (lf 1153052359779008582) (lf 8633859947400709554314)) (node (lf 1663171) (lf 1135024762163740702) (lf 1663171) (lf 1663171)) (node (lf 827461) (lf 698139315498287116) (lf 827461) (lf 827461))) (node (node (lf 99516071190675) (lf 3416479) (lf 8707538824106122330132) (lf 99516071190675)) (node (lf 35737416605713) (lf 774698305979777040) (lf 35737416605713) (lf 35737416605713)) (node (lf 43435743043599) (lf 9297969755648862617644) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 1062934734277804054) (lf 7584211023) (lf 7584211023))) (node (node (lf 101715094446217) (lf 107213658325022) (lf 9076545771971115532324) (lf 101715094446217)) (node (lf 65424633159703) (lf 6641584554839210524696) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 1135002771931398190) (lf 65426781003799) (lf 65426781003799)) (node (lf 1112522164304265398) (lf 1130522266879852612) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13355901063) (lf 3178785) (lf 9002758780282980319240) (lf 13355901063)) (node (lf 8486322024707362447522) (lf 918841538044854318) (lf 140753863868464) (lf 8486322024707362447522)) (node (lf 1548349) (lf 819754091852234782) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 117655261069384) (lf 15101305045) (lf 15101305045))) (node (node (lf 81605370723237347941498886) (lf 3457359) (lf 7969885229540465754124) (lf 81605370723237347941498886)) (node (lf 130303739125901) (lf 1008922877850550356) (lf 1153056760375722092) (lf 130303739125901)) (node (lf 8412670172895966150788) (lf 783718698971414568) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843815) (lf 1098963530625744908) (lf 843815) (lf 843815))) (node (node (lf 47832447000599) (lf 107212047630352) (lf 140747420860436) (lf 47832447000599)) (node (lf 7717969971) (lf 7822230214356251344912) (lf 7717969971) (lf 7717969971)) (node (lf 7718215763) (lf 1008900880974020652) (lf 7718215763) (lf 7718215763)) (node (lf 62129856946225) (lf 1130538757407031332) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1279072875734794252) (lf 112161125400606) (lf 8781532974780047196196) (lf 1279072875734794252)) (node (lf 135801968418967) (lf 7084360455804573614104) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164759) (lf 1008905279020580916) (lf 135804116164759) (lf 135804116164759)) (node (lf 1711436585663037532) (lf 1098987171132375110) (lf 1711436585663037532) (lf 1711436585663037532))))) (node (node (node (node (lf 1335443) (lf 141304157438144) (lf 1099009161364930670) (lf 1335443)) (node (lf 10625756967207314849808) (lf 774711505823563816) (lf 9076626837863919976486) (lf 10625756967207314849808)) (node (lf 31339638497305) (lf 918817894384107544) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973385241) (lf 1135007169977581622) (lf 5973385241) (lf 5973385241))) (node (node (lf 756683911430455428) (lf 3178801) (lf 8707754990291166740488) (lf 756683911430455428)) (node (lf 2751766537) (lf 98963563241524) (lf 9076870042139403075640) (lf 2751766537)) (node (lf 532543) (lf 918839882200645662) (lf 532543) (lf 532543)) (node (lf 17248821471) (lf 698136016694919176) (lf 17248821471) (lf 17248821471))) (node (node (lf 10035244958226898321416) (lf 3490145) (lf 140747018207246) (lf 10035244958226898321416)) (node (lf 34637770711055) (lf 774698303697960976) (lf 34637770711055) (lf 34637770711055)) (node (lf 5973286921) (lf 918826688061177896) (lf 5973286921) (lf 5973286921)) (node (lf 13355938164705535279146) (lf 1098963530759962638) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 963870386017198214) (lf 1134986279256612880) (lf 747680004737122326) (lf 963870386017198214)) (node (lf 93091568025198314593222676) (lf 79172353982480) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400518164) (lf 7084369475098456277038) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852433461) (lf 107762541953072) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 5534689829625983565832) (lf 11074084997)) (node (lf 99517145063557) (lf 92369916395560) (lf 1062950674377408560) (lf 99517145063557)) (node (lf 106115288604825) (lf 92364211552286) (lf 106115288604825) (lf 106115288604825)) (node (lf 778315) (lf 1135012667535720512) (lf 778315) (lf 778315))) (node (node (lf 5167489035) (lf 3359035) (lf 8781289767206029213708) (lf 5167489035)) (node (lf 3154485291) (lf 105558351306816) (lf 1153052359644790852) (lf 3154485291)) (node (lf 106115624304824) (lf 112157702848542) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 1130522262853320712) (lf 1990887) (lf 1990887))) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 8707836058382994440206) (lf 7748434236364146507923)) (node (lf 26941189365801) (lf 6715371526736136437776) (lf 26941189365801) (lf 26941189365801)) (node (lf 12249124504285601153036) (lf 1134999473396514856) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 130307900154029) (lf 1130537656821645332) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 31337759285257) (lf 918817891968114712) (lf 1153030366324899862) (lf 31337759285257)) (node (lf 9002857885867424759956) (lf 756688302966554648) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 95665028399150) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974935) (lf 891813891691561016) (lf 974935) (lf 974935)))) (node (node (node (lf 4764852231) (lf 3375389) (lf 7305649318299359805448) (lf 4764852231)) (node (lf 88859811084653856798556166) (lf 954857689941966892) (lf 1062968266563715120) (lf 88859811084653856798556166)) (node (lf 2056381) (lf 94565516541982) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 963875880890449984) (lf 1663131) (lf 1663131))) (node (node (lf 918828891648401546) (lf 3260743) (lf 7231952416195958210572) (lf 918828891648401546)) (node (lf 59926403964965) (lf 138551552344136) (lf 9076861052532334362712) (lf 59926403964965)) (node (lf 55531042086981) (lf 6420241649148895789096) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564549) (lf 1130494775330652172) (lf 7852564549) (lf 7852564549))) (node (node (lf 117108257235077) (lf 3539325) (lf 6789140490831622602772) (lf 117108257235077)) (node (lf 62125695639569) (lf 9297933711458680799248) (lf 62125695639569) (lf 62125695639569)) (node (lf 12322920488879339946054) (lf 7896026213243641315372) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449960495) (lf 747687708499165220) (lf 7449960495) (lf 7449960495))) (node (node (lf 828746454143238280) (lf 95662008287262) (lf 972867685371478052) (lf 828746454143238280)) (node (lf 93696104703966975552176150) (lf 8264898033328603856920) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103366625961301253300994070) (lf 819754095744565300) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 974937) (lf 1130534361507938372) (lf 974937) (lf 974937)))) (node (node (node (lf 40134926082057) (lf 3260709) (lf 891787497708060680) (lf 40134926082057)) (node (lf 1384489) (lf 1008913530592428078) (lf 8707746009480191049784) (lf 1384489)) (node (lf 8389140541) (lf 98961281417246) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 138546787516488) (lf 16980353237) (lf 16980353237))) (node (node (lf 79174434898054) (lf 3424597) (lf 8781623033578455236620) (lf 79174434898054)) (node (lf 130304812884109) (lf 117655261069379) (lf 130304812884109) (lf 130304812884109)) (node (lf 98531217821732469624815622) (lf 7822230227550390878248) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 140754333827084) (lf 7986798631) (lf 7986798631))) (node (node (lf 30238650327047) (lf 783715955024183312) (lf 8707691946493453205524) (lf 30238650327047)) (node (lf 12282388627) (lf 819734301850910736) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 7822338316140471222316) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 828753601303609382) (lf 7986913395) (lf 7986913395))) (node (node (lf 253969) (lf 13086867486) (lf 8707836070477622345764) (lf 253969)) (node (lf 9076653869361651925158) (lf 9297969744653746339864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 8265096207105371308084) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020088509751603462204) (lf 140750777180230) (lf 14020088509751603462204) (lf 14020088509751603462204)))))))
set_option maxRecDepth 524288 in
private def p37671 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x133427e52e989a613cc0048530a5474a8c3f387e525254a8e95187eb25d150ce3828768a863133403284fea85f0de423a542d88ba11bc180542b8096059aa14c2270e0e1b3aa13c261284b1dbc42054238276179c2c25421855a1c1c0358278a83f0c34082541d810a21ee43d941b92a2210a451c9491145506638d825f282f1dbc4945415929e227aa09c4cd09fa5046042940f91b2253c420496192c2258c47d540d84062c72a05c013003203faa04c7d91f69501e1658332a80b165ca01c95911ff253447f540189a6010427a53ff972a4ff61008b34a7f71b3c3f887890cc14fe61008b1ca7ef2ee40ff8cd8893b127425c53f58e3234725f0cbe10e3230624a5c9590fda20de41b894aa7e7132c27153f1929e23629f7c22104694fb6034809ca2a306e40d681c322a14fae0fc8b1ca7d30ccc3b64f259e4a3a940d28ea29e4b06e40d68f24a7cb1fc49f253e7909e21f29f2c7850cc14f8e1c886d9006a08da9f0c7ab1011038e099816681bf037c00480e28c771e9c3d186ce8a83122439b87fc8a7b14f431d8540a62f19c4397931690174e4c43744c98d02202a0b7c7ef1012202c3c186e50d9d05a60b4800b02dd131e112803f0dda0ec4157824a814b132422b84c68147029400380a29057012c2784829800a20ac41453df8e4e14c29eec0b10a8a0372285c0770a154f6e986891a8a1713542fd87090a154f669ec923d0fc2498a9ecc7eb0fbe49129ebc6d904694f0626a93c0a7ab1004300837927a715e40b645b98b4e16e433053c387f64f0a1c0c38108e94f461bc83fea79f012c2de816aa28b04cc0ce512ba79e45143f5912aa79f1f7c3f09124917b24f445e450589aa14129e6c4d3044a013401153cb8af219829e4c2cb06013c7678e8f1b0cc14f1e377804d09e5235648c88d4a78b254443d53c38f061f4a282c5ef0a094f062f78508a77f04d423a4883826601241dc816a906720cc44140b983da02e29dec0b501fd4eee26a8504a773135428353b78e0a4ed63868334a75f13549d753b38032068247bc755067115862b08871907221c2439c87311ed4ec63908768a75f1c3428353ad8e1609ea9d5c22704f94ea609c8196a74f04cc0cb53a582b2057c01153a38d8a1ec29d0c2cb06714e7e26a850aa73b1354386850a926b089c386827c91a7234c427c949109d23ce4b188f290b324f442c48b1929224d241ec83d11614e6e3f7880aa733254446853978e1a09ea481c963120520e641c88f6a72b255c44a4909924224229c9c837120d4e46484892111714e3e46a891911014e363408552a717123c9a9490d91a225444865389915a2534431538783da03fa9c2c79b090a1fea9c1c7210e954db69b6877ca70322b44a68958a6ff1c0c3b4537d92c2258c454537b85960cd24aac6b30f9d20fe30f8e72823f255440c811f0ad220fa9bcc6bf0d8a1da29bbc6b30d6a1da29bac68d263d4dce433895ca6df1c0c3e7536d92c2258c49f53618eae4dc241fc83f173e07fc65b483fa6c22e5c346875726de4dc49b9936d1652123c0fe84bf162a10fc21d883f26922dca9b9d371042207fc5e38c53091e12fc9ab843f18f620fc9a45371a6721cc44ad877d128720e44a1536f974207fc65c5339890e4ce29b6cb5303fe314a41fc953107e258440a84ab26d71c5461d4b97972e07fc657536990264d9e9868952a6c34d8410881fd16514d869b08b9717422ca458a868d0eae12ac9ab881516e64d964b29363a62a4d229b0c1ff06be0d6c5e38c3b26b6314a9afc68d0eae203a9aec48f097d4d262419348a6b7123c9acc43f097d4d5e21d930292ab15a441d895517154d56114822b08e94d4e1658306a6a314b4330534f8fde125c3a3880ca69b07841d181e6a697019c04f800901fd4d2633a879b0ff54d1e24d933090c3255c43053458a9e0c0a9a1c23909260c02455c95711554d0626b84d90cc14cfe1b8839aa67b183499dc5750b354ce633a87310ff94cde1bc93078596124c23a495583fe327241ac4890e621df449f8941107e20d447989550ffa18dc9835335972e03cc594483b842e20ea999c493060d4cc61b883dca65f10dc0f3532d8cea1fea995c16103d1215e37584f48ee321e43b7c94f110904163b786bd0ee1040e08180110209047e2b486a70d3e047c42b81ff0d4e15a434f811f10ae085c64e532992da12e4466c83d1199227641e889c97331d643e0881090e725144b44857971620ee1008b28823f126423384650cf2206425d84ad095e047c5cf8ba1172e2ca45bf8b650d1e1d5c079881512d225ac41c883b11ee21cc2b1856503f6148427c817102e606043308b151736079c302857f0af21f3c5cc86b30e061e643d7914b00ce041208fc11f03fe215a993c815264b0c9c984c9691137251444d4857891632e208fc49908c6115c0ff8cb718d232bc65c80eb06a21d6c346881512c225a4984883f10721cb439888571136314c19483070e2a093c05d8c3b023e01f415c53238eb24c863488814a63f1d5c40a531d864e24fc44cc96311314c6e0998022a63315e42e153178efa1ff44a0931592ae2552989c06701fd21ae4b1886aa62325ac987c92110e54c364b18960a61711641ff530992c225a441f883912a623dc3fe93078c76158a982c4392607123425f530189260c0a433c83b10cd4bfe395846f0cc1) (ReplayFast.packedGroup 6 0x164168004904f209c002482f905e0012418c831000954763828502a9b3017ca6c54a580ca529237ec5150df90f1626a83c4a8f30894a3c5421844e508211ac6dd0469508e26c9422a7bf135c9ef44c98fde13229f1c29d27c520ae269882aaa3712bc9ae450580ee14129e0c077278104fe0f5813e8f1f1fc43c742d784520b5a13cc22704f109de11382768a63135c298424d844a0932125c2250495091e1128246849308941244275844e09d2278c4d309e113de26984f68e571fcc39548098fde2022403c7ef100d0e0e11583828b0b13642c24245844a0912406c7ef10194cb6245932c89e7134c27944ef89a613ba9d6c075275924d603c8934a78f134c9e3534f8d024d3aa8cc54d09e5545e234846307fd54562bc85fc86170ab49cb4305860a116c18548c38c8611544618916a91f1464a4753eb822a4faaa89c037291d13f614684fcaa2301b4a76c7052771532e03693ae880b13542f68404a97b1c843a454198dce52f299bc4b1266d230e49088c284f70ab4035822728421c1c196832f04f5505e1c2816a92a301ac156884c920f07e45df488f918e223a46cc2a329d9234614894ca84f709ec1f1c3e308e9164e38187cc89fb088c18a877928311396a0b871a89c700dc266892b125225444a788d111b2138c27284ff09fa164c2c586870a46190c48385e0aa1f002408053ad844e0fec9d6550d8ef63472a85c22707de1c2c13b484d844e21320cfc709033d23f64ab88fca91f132c36b948ea9fb1334a7e5509a7ca198409d8584aa0f01e49ce5475826e19822ddc5bb28e9541626584e484c3088c13054cb84461bdca6555038e0651caa80c10b010909f603a822707f609f2a56c6e529594e5e1139396a9ff00a40e08086a9fb174427f549984465262489c643120f241c4a68912a72f0fb49cb54fb8dee528aa7cc073273d53de36b86f30ef21c6aa58c119010950ee3c186eb2875213638594b08157158c05588f512ae2132a7ac70b0f9953ce3918660a9e31c844008748925f212c497871aa9df24bc42554ed8ef61c6a0c1c1d7030552eea1280808bf317e4a5d54eb911e1ac44638926a9d306b404054e78b4a19820d4c0610351539633e85c28a0f13540368506a9c7135403c8506926725444994853929e214a49dc9491275531e17386db0a6e531aa70c88506cd537e00c8106a82b088ca0a54dd83b2060e01e80a08007000c0c154db896e0daaa53c5b5294d22fe4b188bf08a9528e111828b2945536637c855d2869535e3c187ce8b93089c9cb45c58b8a191c2e454d5891e0c0227ac4d309e9237607b885511b9505612f836b110b505444254d383221f32a68c4af097e533e22d8332a99b12b41fe8459097d216e4a7885a8d5b1ab435594cb879a0982a5ec4d3297953261d985b70f690e8e1d683a308e9022e111808aa98f1c7439c54c5825a061aa61c6c10d86008aa60c30d020152fe26683d7291a5294a4dd49b11c152f6023855109e552ee2f98660a97306440f346fd80b21bf21fac3f507f211d2a5bc1c50001248e4a889230d6152d6113827aa967506c041543b8b7a0ecc3da46ff80320382045c6ff28750226390874c80030224000808aa9630fbc13d54af899600b42725145839a4512a53c4d3294d525ea4b8748a95b1e0c40087aea9570b4c23a541ba8362342a54c02d0c09529e02584f4a94b088c3808260a84f088c0d983cd284e0222a51c31304bd1bf626686fd0b9e13faa50c007002e1bac2d984f4a93f16d40b348dba732236aa4ec5b7076605aaa4dc919111917ae381936f0d8a1dca2f3c5eb0bce1982a4cc31504bd525e36287ae8c0b132c36f858f09c9180e301864f0c09525603c93aea92718a4a48c5790c01523e2c884e4a8031bac2d9940090af134c42b48df87ae24f20c2c4cd09fe061442e88dea91b1bf42ed84fe90932464424548b83a6142603480a0880b1c2403685088807100c2308404a913016c0fc8184a7c708849f1493d844624f2a43c2230626097c07a9485911221564a48854a907002c0038196a903001c0cc547f84460a3c12f9425010d24f637b806104c1140e26a85028353088c09681a9079a09840c3888b10bb24f442e43c580e6141a1e0c3c508b20f029cbc079272d067e2f685028337067c009819a8f73089402282448f6704cc0b247538f721adc3d9474f8ea61ad43a7547d92b6225e4a28896a8f71e6c3cf8e5aa8f31bbc126547787f60fc415954758b52198241ac35b106951ce390876aa8e302b406c546f8f061ec2a36c78328d71bac3d8546989620ff28a1c6cd004544968a19124a8c704cc0cc50e7a8ce439c87151298d661ad43b55125a24a1f9489451438fd61f9c8a1492f918e24ba44ad4631129519e3f587e72201439e3f290e6846b088401882e90469519605680fc8fab1fbc40f47d18fa21afc3ea546392ae2592a30c22704fb1c2c13e545f842207fc5e8545d895e4e82a2dc4630605516626986770cf213daa29c21928a5515e4b688c588aa233c462545587ba259c45bc94d116d514e10881ff179d5146359876aa89f1f3c3e683fb0bfd51361f885fea89712bc3b55449842e08440ff8bc4a88f02b406d544583da036aa21c0ad01fd51061998104a87f08a41668022a8270164a09543da60a10fc0b2543b879e0982a1cc4af097d50de186876ca86b)) (q (ReplayFast.packedGroup 6 0x4ae4ab5926b054615c40939107006615ac29993f311ae20ccab881ef240a465415594dcaae755cc97b805b0d4e1f9c9799401257255ac93582a30212049c0929107229200cca4684b7110e21649cc871327e614cc2b55573a5ee016c3538570aae300c417093eea9830194034805b03a649ac04e8009004a00fc01d9205220e0b849f794c110f155be03083cd04c155ae02d86d70daa4ae4a0092f2aaaf1bb4125554b8c8a1802aa3c6b3277154b62499352a7af058498c430b831604fa16ec06903a20282118c4af2609016e02d920525be1f9497987eb098e4a6202dc231024a016a02fd3c512561c6a02dc231021249ac8a4805b238a01a414c8127220e00c4170805f25a20b7448a887910fa1dbc451948d06da48bc25b830a80bf45241188127220e49ac1708031045a0c1414c92df00be245437a851310f233949f8809909fe185c5f3430b86164a6202dd149045a08c496f926b024e441c18282e1036207e40f79195178202640eb9299052a30c2001c05b10a6216c00180f490ff0194380949890bb1644a824231a5be49ac1188025008200fc01e803b257248148ca91070b220b8414c85192ad908c611892df00d202740e8954690b3017418986f728290b763bc955684634b7c118910705ba2164968885d0dee48bc37992ef10fe551c8a491c524d60ab49f5487f80da00ec9359019202e09fc15182990136172494c920504f610c417c824490bb2164968885d0b9653ea42ec85925a201b48e282dd2292016c118910700764b7c935887f245e0c4c146825f110e222c9cc885d013a068ca9692b927ae075ca8492a2aa5b233caa5487f90b2532c9684859a38a0b748a48231220e00ec96f887f245e01ac42c809e90ff174402d926b062621fa9ebd52d232921fe3808513051a4f5c27f4859855a551a16ec231220e00ec033809f25be4714118910710b24814033803b24d602740d187eb25320ab421f81d7245e465403086f70db204b416e92d10c06144c2e88b9b1c72082c0c242dd85ba13f4aab42dd8a324ae449886b3078908c68e292df05ba4524ab5823110b30abcaa34231aad255ac13f8067017649ac902830500620b845a985192572010404e82312532075cab342318346010411895090fd24bca118c409240a46540968391169a08c41e0887f0dd6216427a858702a955b637193ef271e5412ab5c067017649ac04f8041007e4ae4902830505c2146408d8b52aad3046c935556783de4652ab2d4b504f2092c99b8248aac71bbc12542dda4d6043c05d91c525be0b74ab1860300da027401f803d240a0c148ca82e103562c42ab1d1c52ac6188c3098b16aac72e6c58a817516510b76935810f0176471496f81ef232a00f40eb9299096e07e45948b2705ba557e24784bf05cb118c18342dda4d6043c8e281f9096e2c9caaf9205163e0b9416e956326ae51e428c92b8aac7126425784ad16422c9418b83cb2ac3515c408555f821e02ec11682e1060a2c7aaaec6ef0491556e03481d10135556601f8244aaaf53b4977554baa964652aaac85910fd554e020809eaaa3102420183cd1a15553e35392f6aa9b1f9c979554b8fd6075c94c55498fd64b7aaa3c7eb2531505e01c9505046e161ca0b55458dee0a4c12f554380ae0a4ca7f55418e020194a60c76f2982097aa73c3310e0e4eaa97fc33125fd16c62d894e6aa7f161c1c28168a9fb018ca7e53c38e164f0a17bc435097d02be17b8725015d54f625684c091bb017ca6c831711b906de2e881b6aa770de41dd55398e1609e2a9bc2d30d9d54d609f8022aa67200c3a955318b7a13da16bc6bd0e9102be05782d691a71b6c054803305ce032446993f2aa5f193c2e0552d825a52220dbc1b7162d230e0f981f5118554ae33d880691a3018446855298cee1702a93c17b105154960ad813eaa471b5c27e55218626097aa8fc457080d4f8618993e09bdb080c6f6551984063492a89cb8903022ed29a3d34723960a348ed48db91b613faa84c5bd10ad53ee03693baa98f14b405c54bf9ed63db433054a3882e108463b549d905e223201bd4870dae00dc49593992a09523602e83130dee097aa43c6d70e355216a4d94a4a8ff1b9c279544fa6f2164aa13c965262a4ce29f0c0f7290a097a9ebc8e3111e097a9a3c2910546472297fc70704f1258e6068201179d255e9a09508929f1c2ca27418580c606124a6c05d290d252602b947e928f0a3ca1344fd8dee13f246cc6d311b125163f992fe9263134ca8c492783b65272492c05329f524863bb94c6923f015ca5146ad80c21ab248cc065297d245e266948c922b08849eb49118fde4f82119c221046508c61108230846f088411b44e78996139a487c40b268d098e111826284b7088c12d44ff899a13fa12fc22304bd0976111825c919f1464a8948bb919e22ea43ac8cf10e921a646788689123248444848ef9242247a463c92111dd0b2646382c89063231c41848a7918e229a425c8c7109520be48c882e91c32464470485192322142476c94511d922b64a688ac8e3f255c38f482d92ae20b222ac95708a923a64ab88e89183258c46048b392c622ca294c9490a51209e4a788268f03251c3c0471f92621c7a358c9270d61239649286b08c87245432148c1921e190a448c9170c8520b648886428a532394294445591821152164c8910591) (q (ReplayFast.packedGroup 6 0x4b7cad095a325715696ac59106ab47016c97b86a70ad615c42a68128ab4318bc96f86f500b642bc28b926b054a45240898053005a1b5c0429413108621042ab855b27324fc49f984ff2b3b14ccacf80bb25ee565635381290add18be37a805b215e145c93591490226014c317884310824e649f884ff2b2a4ae401686d70c1a5412acac05b215e145c37a914900a649ac089862f10824fc4a7e91c500ea13fc2e58843278a133415287eb25320aa41f69205044200ac48a959305b2441c023854d2b2a04ac0d055959052029c070462f84fe016c8578085000200ac0e4862f2409564e36c9570ab231bbc02684f6ab1b12b49ab557b81624f7aaa4d39f0bde5522001c1f9000555a64518366aa031bd428b802b0db216b2977c51725d3538c968492f805a021a2aac1550fd64b7c3b685b70a931b1435a87b482ab4bbca608155220e15242aa920524d6017e36c86f30ef2017cab84559804e014ca804555a5de564c2ac92df0aaa2124496892e8ab31554420876f25de530402d90af0ab248bc02b949924d515662ac8555109224b42a492ef0de65304a43871b25721b4436a87eb009a4bcc94c83b10552092a2f2c2a9272d15562aa91c50a92055488394c100b642bc2f28057022e0164917800125d24b42a74c5ef27394ba6386805b215e4f04abd45e58a92016c8578155220e009ca608117010915562a4805b215e05548838027298201542f28849125a21043b78555240a016c85780550a924bbc37994c125d24b7c2ac871b290e1b4436a87eb25724bcc94c804d0762092c154926b293248ba974c849125a155490292ef2b2624be2a492ef0de6530438d94870da21b5495c92f30b6617a602684f48bcb06b404345ad925e02122aac05b215e055488381170db2016c85780550a92055488380272982021442193c52ae249aa2a4c5e5238a152490286d90b59152602d90af0bca471402a8155220e145c968851f25be147495c9569004e530480c90170dde4f1c02685430a9213d427185b5232a069c04093bb10821dbc2aa45e580b642bc28b92d10a3e141496f45ad82aa441c02d90af2ad2009ca60805529d2016c857851d2572147c96f851725a2055488380272982406480b884310824f143b782370aaa17942d684e30a864ee435986bd25d116b62a485ad09de20ac3759195072a4bca2aad2ef00b642bc03c80730aa9179602d90af0a2e4eec9684555a45e15548a444e38bd217943304155a982016c85784e30a2e147c28e92d125be4ae4023854d2b0e4f1c27886d10d661bac90285870b6a4f04979802b232a47141ca81a7025a055411b44e3ab1a530402d90af09c64524029959102220212ac8d2ef0de65304424892d24d61de4a43871b25721b44ac344e389c64b4403981232885553e02d81b9215d18be15492988aab0c84aa244e3a5de1bcca60805b215e138c08485552b1a504a2aac55d02464522271c05b215e016497786f329821554012804700864ae48ca86d70ab21c6c01b892d0b22212427181a7010d1566ac992ee8aab016c85792ef0de653042aa91490aba563408894128aab016c8578555005a553a2aad2ef00b642bc02c86f32b2250d42ac855509fe02eca60862f232a06e404388432732567caa7d2b90a9a511a317d2ef0de6016c85780592b2213fc2e594350ab2155405680bb29825654ace92df0b6e542495c959f11ae212c04381a32a9e18baacfc6d72b09567602d90af00b24bbc37994c1038a53f404391c5108221240378133125a55049178227004649ac2698779290e4ae2acad2ef00b642bc02c86f32b2250d42ac855509fe4bccaca959b8fca4b7aacad2f30daa02ecaca892b2732561495c95998a9a565e2da882aab2b4bcc36a92ef0de6530438d95938ef249aaac8c05b215e0164a6088e310965634ac7c085023a49aaac6c05b215e00ac01692052572562e3779586ab13012ca845587808e24c2ac2d50527e619ac2ba95838a7e56064768642a9331beca4c557f875e092aabec3932af955de37d8027021655daabec6e1046d55561bc840082ab55540aa557b838a4b7aabcc05b215e00940158249240955de1909575810a509412f55678a364b7aa87c70d04f1532e02d81ad215d530602d90af054a49aaa07d40f0105016ea87827f2982016ca65929903ba049c051550fa98200ec02d94cb25320774ab392d100da543aab3c6f52acd55ce03580a0aacf530401d805b29964a640ee926b2ace00440358067245e4524a468887278a049c05182af240a55cc28792b90a9a13c406e85b505b2465401a8914aae7016c935956700d648bc0339149291a2234470805129964a640ee84ff0b96553c3195567a98200ec02d94cb25320774a87c12701395306ab3827f29964a64156922f24d653048e280610dee0abc902910700620b8448a88790ede54848a4806704be0c3402d81dd024a543c04e5567a9824714883805b29964a640ee926b014604240929149015207e4ab3806d00d64b4491787012ad70a344a65567a9964a64ab39106a983441ca60806929964a64ab3c1832acd5306a65929924d609fc15782ad240a48bc36c86f72ae221e43b7948d2292016c09294c10a0a4b429f6c1d327d9532e02d87e725e6500495c94cb25a2143cab554cbaae6532c917556baae648bc03592f700b61a9c3f392f32802) (ReplayFast.packedGroup 6 0x8b41da807105690ed64a492d1076a441c02d90af2982016428b926b168300ac08c941d2b250ed602d822d065e0be40aa80ad056a0cc41da494982aa1c141e282f8920f045c00046ff815a0ed60918100865f1bfc1da92050db20cbc08485710ada047c97b432f8dfe016c85783b5240a00ac0aa82f9065e48bc02b94c116820214091884324d6441c9e295708dff0be40aa805b215e1bfc2ecc07329d90ed60aa805b215e17641da94ed0dff145c96843b58bb205541da94ed25a11b7e01494ff2836523a1dac05b215e055417c832f245e015ca6083b50dbe1bfc8ca804925d20ebc979824b0daa1bbc95c802d010e210c3f2939925be54140ed879f17ad1bfe1da815505f20cbc917870100b642bc02b94c10052021c420876f283e097a36fc15505f20cbc91787012532016c85783b50dbe4654014941f12911b7e974954c876b016c85783b50d5b070c94c43b580b642bc1da83af037246521dac1a3299647141da8605aa9e46521dac5d9044a0be40248133076a092c12286b9004650fc05683068bb3016c85782f900de47140d6805b215e0be403992d10a2e0554197922f0e0201bc8e280572982181444694a50bb2000442093f109fe060461d46aba732015c111802d0dae20a4a8293f30a4e19ac2b186439072190a2ecc15505f20cbc917807325a21c0402d90af00ae530403791c50a2e1814446825f294a133411180e50eaa34843558087108621049f884ff0bb205f44148527058a045c05546ab80b60fcc8574605a982016c8578849010e0fce01680272b4a4ae2197c07125fd0be6a8494b700b642bc8a4805327c64ae40168907010a21043b782f9245e406417c86f7245d038e94c805b215e12d4a5b914900a64f8c95c802d120e021442388bd10864e6480b82f9245e038c19792f30dbe1814a8292df039e47143cf9532865f12d4a5b805b215e452402993e3257200b44838085108a228c80b82f9245e0fcc197920500921bb412682d925dd0cbea5b805b215e452402993e3257200b4483808510861aac9e293ef05b20fcc02d90af27c64ae401694b72292014c483808510864e6435593f30a66405c19786ad018e05b437f910687e71aaca5b805b215e452402993e3257200b4483808510864f1480b838507e51ab602d90af27c64ae401694b72292014c483808510864e649f993c5202e01240219205220e031c9f746aba96e016c857914900a64f8c95c802d120e0214420876f05f248bc355901887e708dc1dc920481c752dc02d90af2292014c9f192b9005a241c0428843278a4e6480b80e30092481437195052a7e08da071d4b700b642bc8a4805327c64ae40168907010a211c45e8843278a4e6480b82f9245e1ab41c29533238a04cc07183f30b0e4814a8283b90dbe4bcaa99c1b3079a10aa356d4b700b642bc8a4805327c64ae40168907010a21043b788432732405c17c922f02d21ecc2c391c50d5a5412a5bc05b215e4f8c28e92b8a7c7405c9f191072a1252dcacc92deaa130be4917805b052642baa5bc05b215e452428f81112a12016ca5b90aeaa130be4917805b215e4524420876f124a49aa9f1d01700965424979959b202e012ca8492f30daa0be491786f700b642bc14991490b6a13d437792052a66221c9f1553380b642bc01393c52afa08dc94c8385282f076c0b453e3923e49aa99bc0770c012176014851b10b94bbe935831306c54066a90926aa02f465480b926a920f241c8a445e98dde17a280bc2f9245e016c8578293005245240298155022652344468849010202140d381c10a2e471496f92d10e0a4f02483c05b022242ba317c2970dc20e54040887b046d0fce3719416865f016c857802d0b0e16dcab39504865b1e1c1c142f980b642bc8a4926b022605543839019202e0a9431792ef05f2068c00088431082211c9cc88bd266e09e4a5a830d065e0cb41e3890727c64ae436b95050b0e000c8e295a707e64a6423a84b708560e143cf92f72a664bcaabcc04302d94f8e48381550e0e4bbc02d90af054a044c0d1800110864f1480c901727c6481436c82372b26441cac386eb25e61f9c1ca87e5253246540ed92dea7c71bbc0269564920f0554383805b215e406480b8025005600b490292b90dde55e4483824aa66f016c8578007266e00ac0168027240a4ae488393cf8dde24c299bd14900f24b4437a92ef00b642bc029926b054a044c17c81a3000221049f894350aae13fc3438075238a53f496f88432732568c95c86d72b3a4fca483c279266e52d217cc62f00b642bc93582a502aa1c1c80c9017279e46549f19205120e01d4ad38279296a4a64197832d07e606fc23a805b215e45249358113161e04a425b804505f22f642468244a7c74bbc02d90af2292014c93582a502264f3c8ca8029010a210c9e2862f02aa1c1c9f19299120e569e03a83ed29694f3e977862f00b642bc93582a52292044c0aa870700a6406480b890700ea04cc13c94b5065e0cb41f683f308ea4a641da920500561b64ad3808510864e649e294172afa08dc95c92f3070a4f3a1dac049076a1eca977c1550e0e016c97790aeab4f016c85782a50086012c88392b92b26147444088490ab14ba602486ed0772092a483d1c50c5e016c857926b054a45240d689068c5f0554383862f25d1568602384f0a9c71c1ca71462f8c5e)))) (q (q (ReplayFast.packedGroup 6 0x463c25f845908b6117422f848f240a1d3c86f80e311ee10a489f9107245e42ba214c4290846340c643922f228d44fe946873703fa337247bd31b185d038e2b484ad206e2f8486088190d4a1a7c8c784bf08b2117422f848f08b6481486f874f096a04248e293e312a623dc39b928d24be44fc15187e110b2038c91680c721fa0fec09381e6a033026409448f7a61a21ac6c48c5f0d1e12ac95c881511ee40629f1c6710a824e146aa51c59d26337473f868f095647140b881911d3213ec3df88130bc64b7e484896aa38b079c04c92dea1bf437c9f191c51cfe30bc309861b1d323a5c0c885790bfe1004a47c1e7283b1c2428351c5a63647146bc8d5518be184c9a484ab0d2236444a98191261a10043dd8812a7c7148429186611cde184c30d8e8f0af23a3298dc67117fa308c5f693850a461cdc8ca48c7918e257286fc62321bd463e2198435104b209497f50c1895a40dc26280a508b6123c2488435086643043548677107e463c97fcc470e3232da860c74f0d2650748c78cbf218233728c7c74f23164304902518b83fa30ba860d2e10e6e441a695c5310cc1349e4ad88ed0a7d2f8681b84ad0ad2048c0928d2b25fe1a9c40c86a50d3e349c24784bf086a10cc9f190c12316523c5f0931b231e4f1c37394b786020b3c3a4518f8b8a506c69a814b09ba463c3cc8e7e9a6b39cc38c8d34a637523c0b494630b7e405c18082cb020a4c6c7378def1cfe52dc6df531b820a4c6c38c8d311a7e33eca5bc79b0eca4b8aa47d41d107e15e4a33c5c30b7e518e025947ea3170c1c182846f08e202cc16793c70a62198480b85c5231620fe41f8c190c36309a41fc623107d405e0249016a317506c29b81ef23155076a0e8c190c2630a2a0ec6170c4639daa0dc1ef23054f8e9818307060a02cc16786ed08de14c49f287b0a6071b943d892f78d8a1d22860d2f70e5a430460c8def02924c0a860d31b2606050486052f7860e4d4c97b531b8e32340a981c673090607dc432886911da257c29f93490a463a4a97bc0b3020e004c003816521824b4660c90df83fa32da860cbe10e32188c68181492181349e2b48123024a34ac97f86a510321a9c0729037095a1d3c693843305720aec25f826d278e11641e292f725a2519c87090df0a1e4c6a968c949018e49ac34792d0a5ef1d4c376824d0f6201243c285c0a06f12b421693029a4f4bfc40c874f206e10d40f3819125ee349c38c8cef1a7e34e406387370c2643f297bc74f26361c6467792f71a7d4c6e6bc8e7f25ef031c39b90e4a06f4c6c97b8d27206e2f82693cd27084237ba98dcbe1090e40dc6bc52ff895a13140528477091a123c2488409086a10cc3a792f78ce62f8481b8d271bde35e473f879b029208bc06381f727120e7a81bd03700fe340c6778d3f0f36052431180c70e6e43f488290c325e716dc3a95037a20e031c81b873725bf1c6469f4d2b8ad24b7c69580a4a5df012412252df8ad22064745867525be34ae2198d2aa5bf3a0434680e5095a12fc22c848d1be64e144a9886b261a32fc95cc4ab25714b3e28a92cea5a336546aa93490956254c435930d257307ec409817125331eec200526b818e317a8a3c1051b3a35547048df901e61d9439b9146a45f09941995205997e3a047458df30d1e4d242558953261a20543aa87650672370a857c1051b12317c80c90af1aaa2fb42119126a38b1cdc3388541232b256c4769149818e14fa695ce690e3234aa883ccef0e3235e2857c7651a9540666a580f31b1126b674980f31bad25266c480c71d01230e12382450d66001c13c484781e633ea412c1fd17c11ab603b93ba8c0b39bc2f2c7191a6115566df871919f50fce256843509850ed63719570865f072ca3142f9807e09220aac05302260202055c06f2635029e380825e80b7055402d90af076a4814053805100aa015c02c91c5245e4b442f287072a924a62053c0a712924b42053c3b5240a016c85783f300b642bc28b86f5099a0ed4902832f29820be40aa901910862104422876f27e2228c27f86050aaa05c40559545245e01c419882a924d64a643f392f30dda029c0ef80490772047425b824d0a4f0b641b140a785f226b40838bc3014e549a1e9c07129cd02ae18683b5240a016c8578517203221049f886f50aaa53f496f876f09fe181442388bd065e530417c8155015648bc03894e705520f1c93592990fce12dc979842b0dda0e1497b8107001202b4059824d060e1a9c401848f104902ae37a805b215e145c80c884127e213fc2aa85d50ede50d434384cd29820be407281550eaa088ca5284a107a605f44138527058a230c29380aa8aab0be437a805b215e145c1da9205203221049f884ff0b964714a60876f0aaa48bca5283c700de1ab494c9145232a07bc8839149015a06749e681d525721b7c96f5149a20e4714a6082f900de006409195408dff01bca6f81a08d5b016c19784090571155617c8155066215548ca82f900de07bc37f91068aab0ed4902832f05524a643f392f302aa0be4198870707721552302c5cb076a4814197805b215e452497791c50c0a0aa4356460580b60cbca60922f057252941e391450c094bbe19794c100b642bc0d9817725325294154922ea293530417c807100de48bc8e2817729494066a60805b2b1e42ba80bc13702c90ed619782f900b6) (ReplayFast.packedGroup 6 0x148c3b280f3030223dc2b154e7814a102433a81fd190e3264a2dc371090a1e6c9c281491b234e041cd494992ca20fe98a93848a6b53fc4a482df01c615a43538535107e38747128e290a46137430d87991b21480e40a910790e6158a6c8c671265a25644ad88ff11da167c6c4853b0282506a41fc94905be15a407186a70a6a3644346931b12ca25a441c883e9a6b1cb42b99106907f4c54474868d1292148c2b480e305be1a9c34f85350ce2122c996882d0ffa1e642b98d35107e10eca8d8dcf199e1d948a4c0f30ac534d6739872d0ad20b7c2918d89091e441c29b9149024e480c25793051a69480e34681051b9e1d942af8511214d4526a9681051b9e1d9487f51078a763f5c7ea80bb0cc21ca618380b70e5214c26c8c6711cde3a3430d879909ba4cb44a98959261a23fc98d863d0b2d14d62478d911c4a14d43488cc88a6b122c338931b12ca218498a8d95265a1ff429a87910e5a07dc0a085c5278e39a61e18469060536466c885230ce21a348838e690b8617142b995811b11441e3388791265a254c4ad88c111da15cc6c485c11cd3058460381fd193136462918671091e1a3498d896511d24c546c48d910f221fdc396882d0ae617041d983b928b612fa6c4c4db1b121cb429c4d919b2216fa6cad31511d219c4245932d105a1ff43c885730e5a16fc6c4c4db278e14ec05d830492930b7c07185691c4239a47408675091636246ca868d0f824c6c4b2896710c24c549c9932d0ffa25243c8872d0b7e170c9e38141060a02ec0fb4e8785be123c0718569232a42bc2b24d9585be123c07185690d4e189c8ca85649b1315a474080e31c423a145f6c7c10f321a3425288130a834d9c99642df81c615a416f95090d4e20643528d950a8238847408d85094a12243e0868d1026259498a8bed1d0a35e633687990ff52fb63468e21094a1f0440989672726259498a8861091239a433a932d0ffa1e444a485bf0b864f1c025814102c213cc0fb8c1f0d6e1acc17486230f9e480a4a4c5730af23a1c27d86130bb9150633894e717da1cdc2a0895312b64c344768d791c4a252498d863f0a7d35e639b86711ac3148c8a44bed8ce235846bc8d890a46122c34687c12a9a259498a882d0ff615cc3c885bf0b86012c0b084f317da1adc359862308321f3c9498439220d539eaa48d891d1a252439b848929cd5526aa4895b11da254c98686710a461a34aa687372291553698d8d60aa9319c42a08d8d29971e649964d959d263a2c73f8e311b2a148c34684a50f82204c4b288e92a923a5c33584dd2995552647488610ce6121c063882d0a7607dc2b984db02821702a9fc5632a6721cc40b45659c4239a47408dc31d0e32fc251868d0eca13ec3e380f3102e21cc2b255278f824beaa84c2df29ff0294412c43b08722092a73c6710f321ffc4ad88ed0a7e14f429184dd1cdd537e9b387faa997031c29d54c18fda481641b89669c073a4c3b28dd69b2315cc4164c2f912225aa16fc0e30ad20b7c33d8819092220249cd86e50e9a1b1435e87230e4246546c887b51c4a387433d87ef0f9e42bc2818e2b0f7e30ba6c8c2df103212442b4867b10124e6c372874d0d8a1ed416f88190cf642bc16f8491103219ec404939b0dca15a43a686bd094a465428192051ba236447478e030eca0afc346848106e21f04a60520581c60b7c24888190cf620249cd86e50ad21d3435e86c50f9e12948ca87210e461e443f786890f8e481445494cb185e37bc6bc8dbf238a12041b882bf2983515c40b4c2fa98230baa65cd891bf212041b8841107360e641178d310292029421f8c22a9831d9427d92d4a40b1f1c34480e305be124440c867b10124e6c37285690e9a1af436287cf094a465439187ef261a205c8e29205185f30bc6e552058f8e1a24252930d102e1d946c48df9057e120490251c59cde1d946df5195895e1312617c4fb1ff630bc34d86132591340e2578338985f1aa4432c5a30cc10e7627d85e285bf038c2b48d03073a38847408df31d161a3416f485f8d1a13ec3e3860b0aea177216fc4a509020dc4208879b26362594455931507321fe416f8454873b340c8e28523232a382434680e31c6212942408673018e219474b8677298214fc29d84db073a217c0fb8141029230bc31685c10ae615e44168e9912ca4e263e38812873b19dc0718e31094a12041b888b3118222fc2b982df073a1a9c3168627014a30bc74c84090f8205dc1ee439d8b8216fc0a0879103ee4e241ce54c18cee12042b488e711e221ac46088690ae607dc0a08149185e18b42e185c10dd6561c279809302520784072817103f633728cad1c50a46340c07186710e6e46546ef868d018e14fc473930d2635465624487370ce2148c3cd91950ffd4f8e346931b894a48b63e08812a40b0dc445f51c581c6340c7498e6f0ad21cdc3388df91c4a25242a0895912b610443e0879b106e23b43f685190a7942be34990ae90cb19ac24088650e6e1e843ff895d10ce463a432c66b1cfe1374063918f10ca14ea8c7c4810cd6031c8a3c15303ed44fe31690df8cee1aa2860c43f014942be31386a89a07038c2b48d851ac236246ca8d550ce21a345f0c4a50f824da49c248f790e207ea44ec89d11f1038e07186a7231e0292432c8ed10c910a601f80a081c712b45f090370ad2430440c86a50d3e)) (q (ReplayFast.packedGroup 6 0x306634884ab162a206460c84350876365c6dc881510261d5c3e08e189b73259498a869110322c5460c84350876365c21f81ff18462dce245867526921ff45b9872f0ad237aa6cbce7f1c3a37bc9b2931a98332064348848f183239fc25f8461095a387498d8965262a4cb49a487910f3237bc1df81611ce53066a8d8691095630645fc8814983320644b293151b2e1d6460c4d97aa36123c6e0932d26921e443cc8d971b724d5c6cac16108c20efa60cc969107220643488c1903fe2e846ca80d51cd639c46dfc0f31b6d36564b488391b2a04a42b480e51ce239ac6dbc5230ac5365604c8c238e2a34a260cc965262a306424586750ffa1cb4aaf4c198176259498a8861091e12fc2308d351846035424581ff265a4d2433a81f70f2230645b94d358ce21cbc614c48b0ff9309e0b083be98474c54430932d2692122c33a81f70f2237ac60cc141077d305e038802298271d6445c4c0381220aea5fcc7590eae36da5edc6b725ed2c560fe8c0703fa306424784ab0d2207fc58a8c17182613140529195095a2fbc6018105102a49cc4b388b712ca10241a58bdb08721f045fc83710906115460fc30f07b5304e60b88191836122c33a881512ca4c543fe872f0ad2304a60bc7571829301e1018c1697fb2574477869888530abc2144be181aa0c1a4d6c66d2709240e3e083dc91f303cc73648b9a6da205243ac8e90a7d21c6438856290bf217c1098201178d217e60481fd19391cd610182011c75179671e872f1c65178e65b872f1959175e398933928fa0bb229ac89b06450c7625484ab18d10b7e248919485931c2428140e381e61a3c3b2856311ea23e441c882d10ea25a40fd85d7102d02fe2b480e305be123c05f82c9063a38747128e211c62148c40c939b0d1a19cc8ca84c50e5a36a464c849901e61d942b188f511f220e4474882d10ea25a429c81fb102e13742eb8e29215e38aa18ec0bf0ad20c7429a88190ce63a2a29ac56905920c7429a86731d0d14d6339866f1d090c7616f848f059202fc2b485350bca46542628499063a3a347428dcf199e148c34680f310bd0c7616f848f0ad202fc16485350bca465426284990e6a029420489111d0e42bc2f18cc91b9637e474787c10d22120c1b8818107ba22d445c88b708aa4c3c4b381fb063a205a2f1c5230bc632dc6398cd50f821a343b284fb17f923de439855e8bc71a3c47b80f31b7e36746e887c106e2060427d861307ba4e442f148f78d1e217c6df85611ba1217e3e087652a7d1cd67498e8b1cfe3a5c6eb8cdd0a4642bc07985611d31179635388191d263a2c74b87c10d1a148c252881312ca25a445588e9105a20e46c485730b7e17042f2951b1bae380c8a48cdc8bcb05043c8840907663824241933e8a6b0b7c24782c9017e15a429a84c50d4e206434f8e931d1639fc3e0861b0d1a148c26e84a510262594474882d1b1234d429c4535895e126405f85690a6a20647498e8b19ba380c4d685658d1a155629192028a6b12bc24c82df091e0b2405f8569014a159429a8cdd197e32dc664939b0a461374346872d0aaa14e22b2c48f238a380c404939b0e861e4439685650eca370c29184dd0a72239c475890311fe217c6e886930d521824315859f02962fca2b2c58709de3a0426e85870f821c646988439087e1ed46fc81690f06054c8c34535814a14d473781fd184610fc2f245358d220b7c052848f095e041424c846508c6161c16480bf01c615a429a80bb0246034427885650a461cd44d6939b0e5a14fc2aac8e7261a155239ac5232266158c26e88f51cfe23a49cd872d0a7d15962b286930d5218ac0fe8c1e8a6b1a442c38301060e1ba429a87350a42148c745856510121a4c1d88825a7ca1ed239ac563107225a42aac7c1102d14d607289ad0252131c40442c9817e0b7c24785690cc61a9433b867b232a131474b8e931d1639fc66e8e0308c61a3429184dd135a158c47a88e90a721cd429d40bf85be123c07185690592198c3528677232a02942628463017e14d4204848f0d2215547128e211bbe38a46d48523090a1e840a9876501e6158c47a8861115607dc1cf80bb045a0c022aac6910aa91cd605d872d060d155698d8965262a4e1447b453585921a94a7f40bf891e131424c80a5193233244128cbf0d1a32dc6678a11142a0b646438371017d0b2616f80e30ad214d42aa86a70d3e1cd464c82c90d1a33223b0c76510291cd633a84ab0d221d845f087350f82204c4b293150cea301c9c285231bf12f866ef8e2b270a1efc9b447618cea0b247128e211bbe148c9c28953261a230440a88130ae61d543b287bb1b5218042fe84af05960cd403b93b904d21722164c6750e6a0b245f08df88e6b2f846f942c98a46301a05fc4850a461e8426e932d12a6256c98688bf118223b440a85770a7214ec3ae87650ec21cd405f82c90d61301e33a931b12ca4c549c28d9511ef4cb43cc8e008aab14d416f848f01c615a48ca85548ac31a3c0c084fb0ac207ea2aac48f098a126405294e711ee15942aa8c99196e33246398cd509f6148c34687650f8e2ff6a99855e91ef1fd434990af0d521d4c3158bfd184e05a43cd860582a6465a2aac1050aca23dc21f87d10aaa387438c8d0e8aab1f042aa81811cee1c6469c45558c0a15543b280f3238e1bfc8a648f78d22308c5f98c071852) (q (ReplayFast.packedGroup 6 0x32d44a088cb10c6127c65b936b013215a40948cad01ca32bc29182590eae1a348834b1591fe166a465c41d171631ea431ccb701aa32b438a8c3b013219cc05d849f08fa380c1a78c691d2e32344658b1518f6218c0a0815303d218b4658486383ee218c4568397045a0aea465c8c9119622cc43081f7028207a40ef862b02e232cc3e183dc9c07127c23e8e369283162412b844b1a22086c65a89411c3a31ec58a88c9261a113c7014e1d8896113c65b841d06e2323470e8c3b06ba38de25c88c9261a096270eccb701323a5c0f38c690d4e0d3c92349418896113c2c482571a2232dc70e8c7b083a0dc4646819119661a243df881312da233425c835d069e30ec4a08c689c3b112c227858904ae344458a88c9261a380e12c8cb69a2320ec12b4c0984e251a258accb7171627cc1ae8b149717109458ace03187527ce24f84b89283026474b45e3843632d2163c6891c390b163c8932c84b34dd465742578b1232dc2c482c5196a32742478215178e086417b8c8d0d0a0b6458a8cb90bc6118423184af18d22504052825718f638049b54257894a1f044098967116e25945948bc713ea27cc24183710822095c60c845507b61e743cb8c3b058e09641878099124641ec421800092831294204843b087e31ec60c8c3a8bc7162464e82c5196a08545e3848f128212fa17bc4ad05ed0b162c48c9d091e178c65c88190cf632dc4048791058a3234388c4ad09890b166f78c690eb20c744fa89f305b21f04408896512ce22dc12b8c7b1c6e029212bc8ab09060dc4208845507320e6c1ed82c5006a051412b82510e22209c43c93ee8bc7162464e8c090cea122c2478b8b2a3612fc634831d095a32dc3ac8c8d0f8220444b293150ffa1cb42f180d52abd2e2e2c48c9d196e2e2c646843326d52e2e2c48cb7081232745c58bc71a2238e663d8e3788724daa688c67528b530262c48c9d165208445e38b8b996e2c5624789412a3612fc634831d08c212b43ac8c8d0f8220444b2931529964cb49a48cb10f22309c63d4941887e4daa43ad2df0bc118fe45c877d0c7e21d44a048af886612fa2f2c685263517363e087ec8b1307f458a88af0402302439a81ff1716162471e85cd1c7e39cc47d867b092e18b471b866f0c5638e42ba868b0c1212ac3df881312ca259c41693930bc205c42f2880d0f22166c0a087151a22077a2f2c7470bca38ca739c62b1c721a2c9868de1895638722e6c62d1c6e18ac2e68e388bcb148c71a45cd8d1612ac3df9369299516260ff8b8b0e6a38f42c485cd0bc9344604c8d109b1303448a445e59c7e122c33a87fb12a64c348e38e348b9b162433d85691c6638d433985230d221d5c8e3896512ce25a4474882d106e20e42b9855f0ac613e407280f31b560b2c6c485e51c721efc2ba85cd1c6e1fb42df87150f5634446f0809908223a5c70545e58d2617f42ff81910bca1e0c9bc92e30fd64a722f2d36f129e0cda2c4c5891c7e122c33a87910f363a2c3cc86911bc2179473952f7a61a471e34784ab263d16263c884970cf615a44068e3d1c661cb471a86730a4612ac3488757102a2594474882d0a7236242b985890b7e38da701c0991c0547163ac8814a293032c0114e9784ca0ae2749c6e709e92406448895c907b20f448048af840222ba746c953261a39de348931a9cdf231c29c45e59cee254c2f24e6d8a4614e2457cb150e6a2c5445781fd181239bc7364e739c6e05842e14e6f8c5a38dc3cf8e6e9cdb2c544578e8b0f2207f46048e73094638d43478e6d1a2210f46f0879b0f3e38fc71b934f1c6619cc29187c110262594474882d1b1215cc2df45e58ffa15a42f24e8b8cee19ec71b87991c7d22be58a81fd181222bc737cde1087a39ba457cb1503fa302473983c7070a11044578e370e6a18b40ff84831716026458a8e350d1e39cc1b881fd1812128c20487c1102625944b388ab116e0e6c1ee814102e20782457cb150e6a19bc58a81fd181239cc1b88153081238f40ff848317160e6c04c88a9115e23cc43381f7017604a407285691c6638d434785230eae158a437c4a30d1606043e181fb07ba22dc4374e87800e004c349862b0bfe4f4c0f04e858dd613ca740c071067139fe10081ff171539de71a85731182148c2b48e329ce72c5442f82011c1610dc737cd111cdb1c5471e4e3b8afa04fa718c2711c5303ec1994e25824e0c1a710c869120138763df88129c37254c9c24e0384720aea6fcc68f01e607ea6f6c3011bb71ba41254dbf887e02440f34b9d840607fc5ce4b7384fa0ae258ac1ff091e37e45b98ddb097e12b42318461014a206c34884ab162a36fc3e0881312ce22dc6f58e011bda10441b883db049e0ae404c82031739380611c8e0110020c0a700c239077937e658a843f1bb62dcc6f54def891e46526f5c7152a31377e2bc85fe9bb72dcc6e5c2031cf5370e3cf87ec9b7f080c70d4d9782c21e441df4d1f84a20f6a5b9cb73173f07fc5cf4c1986e21f0412883db116e259c98d4b9f817e2e7a5b9c1ff091e2c5460c83f30d2212ac2478d9712ca259c4b49315116e20e4052843b087e2dcc33d939b0e8e465468f4db98d2618ac3544d1f8d221c5467b8d1f1a422fe46df4b73891e36e43e08b731be20dc4208919507b602946e0843f04a234a26dcce1f2692376a6cbc81510261d643e091951b41) (ReplayFast.packedGroup 6 0x22b444b831c823f096408f894296cb19ec65c42778e1609da4a1cb9f1b9522e63d0839a823f096408f88b91739232e257935891730964465811f11722d940988259023e250c99c8953261a471c5cb4b6596ca2dfe248881907e522e612c811f117207fc5bf48b991721d5c08f8b9696cb07fc5d048b98262096408f88b912860f644b2931503fe2d94257933917422e6e2488b539032131245cc2590262232c08f894311722d4c47c81ff17352d4e12c811f01ce4cd245cc2bf068a1a4425586930c562d4c0738bf910322e8439888b897f31aa433d937117412d4e2558327113625a41ec494383fe2d4a47cc69109561f1c646411f9196096409888f9023e250a58ac48d0876130a4a1cb151af62fe46a2875907b225944b388ab262a22dc4a1843f0132308c6ad8cad1a9a33dca658d7499ef18b49954cad890a32b2611d037269235325fcc4ab162a35ec6888d4d0f364cb44a985e31ae52c5640c90c112871c54672411f823e2c541f991952182250c5fc84a3094e36824a1c89b12d2250a5fcd19517f2465438a8cf71a420d1415f80f3064d2c5608f88f9162a20644b293152672308c6e0834519f9308ea1c843f18452c5658a84350d22471c98d8e18962b047ca1c894397f20f62487cb1512b1047e47c845708b61244246890f087e029408f80992672254c435930d12861a9c0f3494382e212ac348881307b207ec3df87550eb2039419c8dbb03224c6c6d043d989564c8208fc0991be212ac348811f068a37044a1881512ca259c4b588fd116e4c3c683817103f60394199922f049e387c208837107b1341e0f381df0c1218b431581411cea39e4337879f2675047e08f89438eae39c208fc691095620544b48943023e1df43998e6a99fb1a4425582bf0eb220544b4889b064e03cc738490f921e124422b84590e2a34a499c84ab0d22254c986931b1026341c3dd87bf08020644691490f891a124423b88f9081210d425e87151a5233f4683873126721e6c251837112a6256445f88ad121e49b42b4874e91f323e46f584911aef206c05248f99aee37aca1c82031b7a129c1a282bf0d221d6440a8969113623e41934deb887e37aa71bc4a726453876240822f08420e7a701c6e904912ca633a8731165135de1018d7696532ca43fe489d864e22742b14d11895e4d5a65cc8192735306e33887fc982b1f041b8945710251e263c4858497df0fb403a93a697cf0d1460948cba5a2096409888cb03fa2f9c5f78c1b2672254c98691c718292fbe25584911032465460a8bf917de4dd415f834501e64c92657c94b265932763f69205102532360c08c3b902e301e98881fa90df03cc4374bc78dd2091a465c1fd180d096612c8cb68ccb25049b981f68b1319dc85742598262314c3328cb90b12327412c88cb1c712e2e4b38959263618dc3fe48cb88121cc4244879b0ff225644ad88ad112e0c7461d843f08662f1c6468149267d0c761aa822f05da114c1cc42598cca32e40988c530b12327412c84bf095e12b464694270f820c7212cc589193a199465c813118a612242468c7b2672254c986825918760d5411788cb0bad09660988c530cca32e499c895311324c3422b845904b232345c583ff0f764d7c657431d98d20c743ac88109717093c1328c69063a0afc1a28b8a996b099419a42598262314c3328cb92672254c98684a504b132b61b884a50f3610443e0839907b608b412782b296530afc4a9895b1132225c191828705d9232e22882588ccb04c462984870cc920ee381876a8ccb162464e84910262314c3328819196a32dc10a8bc7107631ec10c8b2926d610ec6568099097e40dc24c84af191a31a446582bf0eb225a444d8323049e0ae241dc589193a199440c8cb5042a2f1c248813118a620ec21f84bf05ee12642578c8d18d2232c1b882bf28ad32b61a284bf095e31a2388c43b014919963328589193a124434088090f221c446348d11063a162464e883b014a162464e8409087e10e42198bc718f632343e08371102225944b388ab106e0e6c0de87ec90774dac65b471185be3272332c589195a19944b2883b196a327440c84910e22323425287c1098a12bc63488111a231d946574b8b8eb20c8a41dc66512ca162464e821510762f1a465c685245920ee24882f70bca3232332c13118a6031c2c48c9d11d220ec40c8cb5196e199439988ca85e30afc1a282f0907721840988c530b12327424880a51076202433d867f196a32c410a918f178e10ec63d483b8262314c2c48c9d09220294455879110762f1c5c5867b042a32d25c5c13118a6162464e8491171632d43c888ab0b1232740988c53014a20ec10a8bc697171e44455886109222064063867303ee029441d8bc70292052c63d8911196120ee20483f3087610fc6468c7b18760dc411783988b13162441d49418e6e19c43ff45e3a61a4dd22c4c5890bc5243e22982db0731232e29f8523195d218e291853e8b1304c42c48c5290bf15d430685e08b1332bc2b48cad196e126e1ac873304af127c0c2c7570d1a22e2098c257096a217c12b883b04ae16242f1858904ae32dc4318409119610dc21e8c8d0ad231ec656867306e2126c0d18caf0f8209643ab868d0a4625944b38969105a22dc41c890f07b6157c09885d50e020612465ccb7081230ec1ae8e0290c7162412b8d110436))))) (q (q (q (ReplayFast.packedGroup 6 0x4646bd82bb07da3d1402a8de1010a020428e81a71ed2012c7944de18de61b4c3bb865f0caa193432d88451092228c4968a570e363c1428b8dbb878a52fa6bdc6f10e1a3dac02c86d30a2e16b26bac1ed19be0c5c0838f049a8f0a947544a878532297422e846f060e00cc01b87671ae61ddc11a887d1162228c52b892103da2a1c0838f0c950f00cc02581ed020e07bc7804a5d926e11742378307006600dc3b38d73004a3b6c74e86dd052e4fbc43c876f14ba3b7453bc057293129763bb8edb0dba009414b93ef278a24ac43c885b0de61c6c28e85170a3e3b947748eed009653a49ce89351dae3b642e583c700aa069ca62493788ba11bc1838033006e1d9c6b989371db60a6436e8777004a4fbc43e88a314a23b5418b8c4b03fe0d9a528c1ed1b7524de326865f006601042a9845d08de0c1c01b87670eee35cc0f6893714a208d443e88b11146248452b8dbb1e19295e18b810f06cd294602081ed1ed214dc6a38ce7062e025407e8f04926f010414c89371ed11d9e6b9865f0c9a3bcc7ba876714a23b1402085531fba14dc14c8ce694a31d9c779865f0c9a0a5c5288f3d0096154c7ee853719cd29460f78ef28ecf1b74779802504fe08d4440884911aa1d9c020804b1d8a3cf442ec27f0cbe1954326865b03da06e40aa81071e391d9e77980250cbe19342a98fdd0a6e4fcc273851d1d8a00f404b8f3d02962fa201bc033009200dc77986f983de3cf201bc64d0cbe07b40f593cd0aa600cc024803f004a117423783070e3a1ddc3b3885d1dca3a7476b86db0df23b7413c86f1054a00da37cc28b0df12176173885d126f14dc6a387651af9217617387771d6a0a9467747678eee012401f81ed03d64f34012827f047e1d9c173885d1d6a3cbc08c89371f0224ee18a86fb00ae0d9c442825e926f09fc0f681eb279a0aa47dd81bf0de624dc46c94ef120d24de232846b0a2e147c7e88fd5126a4e7438693c10bda100242ec2e70a6e1b6c4908d4f126e23549f984e702a61474751476784fe1ddc38e8049007e07b40f593cd004a3b9474e8ed70db61be476e86f3006d1be60f683150df6015c12f8887111222349cc893b109221743b38eed020e3b542ae81551dd2069c2828ed880671174237830703d611940f68de114ae089411693cd1bd638a40118a5100660b9c6ba8ef31dba0cd43bb8315150d00ce26a864d0cbe154c23784651de240447ec8fef00660cd47c58315018e29da019c6f9006609fc1558ec10232144402c80850ef253bca434a5188ba11bc1838a5703da07ac11280230d7209346f5846514a2276a52bcde108ba11bc18381eb08ca07b47198e1f1ae6295c52e8335044e008c6bd8e3d1de61ddc5334e3d8a6e38f26bdcd731af529766b981eb03da292452e9011062a3e2c1138d7b0045297652481ed020e07ac0f68e39044e008c2698a5c9c7b134c53387771fb935ce71e8d731de1387e7198de108ba11bc183865f03d6119432681ed0aa6134c0118227066a38d471c8a491c7a387c7784e3d85c20b9c7b94e399c720c5c1898f8e9c73197c32a864d0cb63c1c18a8f1c9c6b07b40834e339bc2117423783070cbe07ac232864d03da3eac7708fad1ec638cc174855309a6008c11383351ef6292419081071e1138ce7b182e903d607b452b85371f3e134c01186bb09e538a67708fab0cbe07ac32681ed044a4f3401185531f3e135429b8fa30a1e2b4a70fcedd1daa3b6c18982e3149137ae0f581ed1bd5386603287011b7a3a7401685111be307b40839387061a0424aba4deb8492089435c802294a34c141008a509bc307ac0f68a59004636863608da094b31b0c364876894af07ac0f68a5714b2008a4d5c1fd1355372e0fe89a894bb297452c89db01e63c3429b8ed49b87370c14082971d55370e7af828b1d51370614c828d1ebd36f609293869b77049407e4da18d8e1da26bdc4d51fde134c7ec850f14a935d635c84d509a635d4173877b14cd35d60f58ee51dd23b6c36d824904fe0aa41558ee31d3a00b428e80590ef61bd438d892b125a4e644249505010e161c0d181bf02ce3b5a524c1eb03da292452280229ae70b8c76d4d65844e07ac0f68d6504fe0a9474e803f00461ae41244d6583da07ac9e68ee50de6089c01b802309aa1ae477482490a1e5364155871b1daa3a74496802d00b221240428d5b82124e1a01bc1ed03d64f347728025007e012474e8ed70a3a00dc38d8595125a3bdc42486ed1ab606fc77182a91a99356e0f6800102aa042407f8ed4922319fc24a89109a9b0ec41234d4584ca10dc15c41e582c210f40f24d298dce1b942df4d278fe61c9c3304d218452089c1994d078d0a19a44164cfd84da0ad267bc3b91959301e16883388f4b1e943d486ce85e71afc35987b485df0bcc22682ee9283080c59347358432261a2cdc66d0f421ffca01859a8c1f1c8c298459b8aea183c2cd42598ce2349c4a041318956301a08fc11f04b204c439a4cb988b6115c1338e28873f4e041cf4cad8dda0932646c26705610cee21b826b05610cde19d8463066d308e04c82ba97f31a2c6f04ba18aea23025cfc26508052e769f28584972f0994a8b83349287204c902841d1b85217e3df885e8263047c12c81310402359473f8e3d0ad238d471987330ce6031c291853f25ee239a18ec79b09121cc43fc895912b6) (ReplayFast.packedGroup 6 0xa1c7ce8eaf1ef625440a1485584fe0a9c14f8f9d2afe3d8a01bcfa700661b7c7cf81ed03d600dc01184d51f462116287811e806f00cc36f8f9f00fe3b8411282271ec63dec143811f0a1e3e8c9e094ed078a3d247d68f09021a018401b46f983d607b436591428dbf1b9c36dc54b09e507062da85b31e5a0e547d741438fb23eca07bc0590536072404340bd94160804563407f83d607b4a61405f9e922fbc7bd40378df602a4190825f1112215407b855d27723e8a019c033006e017c7cf804d00823d8c757829f08ba11bc1838033006e3eac770805f1f3e0704026804b1e5a01040128f63046a220442482211d5e1b6c0858fa3099a016428b807f010a050c05e882e82174f041e2810a8db73d8c11a88790ede3abc37886db0a2e3e8c38687091ef63ecc02b87c104c11b6e7b182e91d5e07ac03f8ce50346069c67e81971e91042e7a48f090216234a0e0c0411d5e3e9c28f81c089cf21ec04041c180823abc0258f2d1f4e07040268f63053e01fe422823480bf00dc7708fab006601fc1748f630092017a03fc64d0cbe136c2a980371dc23eac29b803308ba11bc183807f007e3abc28e8d7080ff193432f84db0aa600dc7708fab0a6e00cc012845d08de0c1c7b181551d5e013c273807f02c60ecc6bf880d0df23eba273ceaf1ec614dc7ce829b0576339a03fc5370db601fc0d181db039a3e9c7a4851b00aa045ca5993f280ff14dc36d8be902d2161c27388d7106608d403f8d7082ab00f402fc1ef1e5900de01980371de2017c760803d03de3cea02fc037006605547ec8ef1004a0464152851d00be1b7c7f788a5202253dc1e289290e1a1dbc53b8f8a914b38d419888a51f151b7e28e82a503da016437a80851092041c6f8892d1f1653dc198901080bf00dc01981551fb20094778864d0cbe154c02f8f73009214741528f3b00fa3c6402986df2006565480d405f852e0ed44408849023214742ac808500be3c6402b90111c6a0cc47c541559de200940268041009635cc7b98ec11e760a5c08c8155114e400c4698f57122a21e43b78921120e020428b80571fde53a47c5492183d6068c0df948303323f141e385ef07da3fbca528f8a91a701540d38080914f070428f890682ab3bc414b8843278a564a01bc03308ba11bc183803702aa234c499803d114e0b9c490853703de3cdc6a394ed1e652486020803d124124ce4698033006e05544538ebd29da3ae45aa8537126e1b7449993c512561dec14c86f50a261c6a5aac155006e00cc22e846f060e229c46994ed1d723af41738d4716a9356e054810f0191351e32f864d09b614342a98d7091a7055422e846f060e00cc01b88a705ce197c32688d309b614dc2a98c5508ba119410182011b06359c35384c491a711742378307006600dc0aa88d3114e2d5675a804b127307bc7514933853208d2469c8a7008200f4469892183de3cba469c041007a0b9c0f785370c9a197c2a994ed1ae2143c79948a7804a3a74020803f1dca35cc76d86db0ef60a6448a93c5125653b4774850f0dea1c6a0aac03702aa229ca768ee8914f055401b8033004a229c76a81130b59229e6ad8059004a38d418683311dba0a2c380825f1c3222347728849009602040dc8ed682ab00dc019802508ba11bc183811902aa16b602c877b0da60a9428b86f50b59055601294ed02320b9c3bd82a5114e210c44388a106ce0c34469804b1e6638d4788948d02aa3e140d381bf0e0e4eac7a883ed1f7d234e32f864d0aa63f4429b8d84914f1b4c32f81eb0caa193432d81ed27324f1411a94bf279a3f4429b851d27e5229602b86f71be121164408849120d1d9e353856a8df31e646c343698a6e234a01bc767054a1d9c019803709b60a6449b4037908a3a74173845d08de0c1c0198465006e0ce437c87770cbe19340f685531d6a248429b893918aa229c07f830d021208041b4484588de119401b8339024a07b42378465006e03fc19c46f99de63b1401e86f88ecf11bc232803706720c34019845d060e07b43b388a5004a21143bb89331d3a010401f8ee51ae63b6c36d836727de29769e288a092671ddc1738367114224cc9e28921046a24de49b804d00823aa249bceb5007e3da2422c65f0c9a3bcc76282e70082154c7ee853719ce02545aa476788de119401b833506720c340198025108a35cc3b386dd27de21f4451893712771dec1b3493788de11946ad8338908b11bc2328037066a0ce4019845d060e197c0f5864d03da4f342a98845114b042407f4845809207b40f593cd061a009449b893b0eee211452e82e706ce22844528933109224840408f2f0346069c0df8f4d1f762a1e1f6948294bb3b942888a5c908b1ddc0f681eb279a0214420884527e2228c1b382e71dca1b6c6b2493b9de63f74173853719ce08fc13282a91a9e35742088fc8926f07b40f593cd00b2297449d89371fe5297649b8ee892771ddc1738367114224cc4908fd1126f1c341e24767804a197c32a864d0cb635cc76d8f7502321ddc6bd836711422294499884912423da40258f290ece020402c8dba8ecf07ac0d181bf034e3d9c7a283ed032d00de019845d08de0c1c01b8d730ece1ddc49b8a5d150e3aa408c8d471aea24ec7af4d75806e24dc5438d4714ba3aa408c845d08de0c1c01987670eee35cc0128d751af64eac01287771d52)) (q (ReplayFast.packedGroup 6 0x3f7452883151e1a157453c4a5789aa11bc2328d21066a294471c8a710a1e3e147888ff3291a1de44428a569a4301fc5eac46f08ca36f4199947297a707b40f58a3300461354019862f0db63b944228ee8946700cc237845d044a1b246c246db8dce010436d4a318c5e00dc237845d1466089411383011b82287c6dd8a3105c236f41138edd08ca348476a8313144528c63618225277238cc5184a338c5e28cc01f803d1b3218bc519845d08de00fc1808df117a600f401b8bd505c23b5a5eacdf10c5e28cc01b81ef1dca2f54051811f0a1e14647748eed29da35d40e98ed527d63b625eac62f006e11bc232812501263b5408f850f0a323ba477694ed0bde3bcc19c8ed9062e06945ea4bd3986207f40ff8bd301262ce26f8c62f146600f401f80370532366670f8eda946700dc0f681eb004628cc35c84d50c5e0a34151807f0142047c6f8824b1c6a143c7c08d991f7538d67c28d991f7d37c614c8df11c67143c7b54d99886252d2519c6b90c5e11944eb8a33049602849ab8201145d28ce26a803708de11741808d991b7637842878a329c534e3c9f94e1f83de3ca270cc03d02d937c614c8f689bd700fc6f54dbb9b763b922cdc203159105360a6859a9bc3197c32a864d0cb63ba417094be9b9707ac0f684d30082008a6ddc2e11ed1272e4e581fd141d276e112803f004526ae04c8d9d004626ac4ed4d9d9b9627626ccc1eb03da287c51080229b0b0c043a64ce1872633826c1c0572976526259dc129167535fe28a811e9aa7144408f4d4183d601241d781db02c9043e76e8f8f1f0a043c7834cf7804e00b47724bf39ad6080c6284bef88ba119425f4b5596aa2d745a8834517292d761a0834f16b92d565a58b5516dd2d8e9d1874a96ab0d645b14a819b6a29d61008c7281934f9c0644a738ee2097a523c02b004e3b6a521c04919ed1bf602c94110df918be019846f03d611740f6811f0c5e22849e6830112652286a76885d0a3a145c6a9485d9d72143c75a462f823e00dc019846f08ba2a041808bf30a3e147428b885d1dda3b6c7728ee900561b9c2a5946309de35d476b85b316aa3b5477b80530c5e068c0d38bee90bb0a94237845d08ca11ac0138d7b1aea0ce44508f75200e3f7417095930dce152ca3184ef11023cf42d98849203e0f0c42e839519c122866ba82a50ef2291c4508f6f14863c52523c7791ed2290c78648a18ef235d4152845d08d61b9c36f854b009613bc2d983c311423ca47808a4385c2564c52e8a56914311bc2328d750672046401382a511420b8478280a900a60c5c0638d99148605246b24a43818e05145398a75105122863bc8027054a22849e289371e0a02a402983171486291c6a081451051228608c8027108622844698a5706ce3c0ca748e389af7046401382a50cbe1954326865b297e3f447f98feb05c2564c37386df0a96012c277877910fa220479985b3114621247fb836711a61f6418683151ea23fec13e8f8497e711742378a810602047c01b803308d63a747628ea90ef20b8414c959310fa228c52b8e9f1aea3ae4289850f1d7a3ad437386df0a96012c2778ea30b663b241e183951aa92a0608f803708de07ac23281ed279a2a047628eb50ef2143c28c8eb91d7a35d474f8339062e2fcc13f828d2a1e3aaa5f9c1ed03d6089426a802300923a8c67d823f1b3a054c0a48dcf17e618a49dd4a8183da07ac9e68225006e0a9428e85171dca3f747e8877909aa008c5408d7588de11940f68107276a0f12540c0491e5e04640138fdd08de119419c8f0d0152014c18b8a8519f62a0411f8d9d028a05244148d65908602026aed4f729b23c326a9d4ed1fa1351e4998ee499fb16cc2774ce58bde3d325f7c5ef1db12fa676d8ee916ef0164a804b558226046476a48dd80ca13f2087c0a9021e157446e4a778e064ec249bc2992b2524ce39086e70a961d32490c7052761235e46b87070e063e5246bd0230e163e3a452d43704bd20ce02c84fe82c7058c9d8901e82c71b940b1902329e240ca0b1c6e50f0652b48138f9902171c84a144037806e042c3f58f9c82ab0a1c7b1410b806600dc085811f0a321b7c7cf410b806e00cc304846f08ba193432d87df1f661f947d78fb70dca1e0c40094ad0f62058c1d885c1060213ac3a7405f87de1f3a01bcee11f4e00dc02f810b1f4605547578041038321147cf415584fe009414f82a70a2e0a4c02c8f631f3a3dec024884d1e5a3ecc0aa81a303aa3d2408b940f122d055602c8025022e2a1c7a48917034e503a085c05f02160554757410b80be00dc01f8f63050e042a0aac29302174ebc7bd405f806e20cc02f80251f4e3b84019846f08ba047c0aa8eaf0a3a145c7cf8fa3009a012c2a583011ec63cb427781c1046e2204424810b10f71af43a645ef83d617bc0cc48338dae1b647cf804d1ec5050e121830080bf00dc012800d001e3e9c770803308de11740f686d10d661b9c37486e51f3e0c047b18faf028621ec757804f0a3a22942c393a52a0a235c42588332afa3e7408b808500ae015402f48a780b2015c02a8fa31ef64e5c7a448a59d5e14747b188a5110208dcabe8385282e3e72452c84911aa4fcc061808500b201547d193c11e9121ee7d78f631f3e1174326846b0cb600f479685c7078616541ca8cff1aa602540608b7682873d8c7d7829d053e) (q (ReplayFast.packedGroup 6 0x1fc7ec803300a2001c74b49319ae639d403f8fd90066001c04789311cf13a5e04088d3034606d479d893b200524c649886ef056939e60198d73011e03940944d7381ca39d47c5807f1fb200cc003846f08ba119473c8ec11d0e3a2c0938fab06660c1c189955d03f235cc6254e8b82e239d47c5807f1fb211942358e7301463bc40fc81ef1e76075c7e283fd079a2c92743c07f1fb239fe0848e73021a3bc273cc0e51cea3e2c23784651f560ccc145831303f230ca73ac11f006601e40358cfd9fde145c760407f823e01fc28e8ec080ff00cc036850f1fdd00ce03f803294e71bac67e407f88de07ac22e81ed00fe049c760811f0a3a3f649e680470a9a29ca03fce731fb201fc01d8ec113b7147408f407f9cea3fbca7690110de613547398fd90dae07ac0f6807f01b238f401183c505b23e2c1128f191ee601741908039050e276a73ace75023d39ce0238e729ceb145c2878ec11fb200ec739c54d288939c6237845d03da036c06f8045060539ae093803b013d38f60f581ed044e01e40114a73860603824edca7327dd1abe0f581ed13b5096e1d785c282f3088c429876f04be096c07a86af02f2209a71ac62b0a05302e03f93b897932f2465081fd18152f261098201179138ce08481029c53001c0834e1faaba3dca6f8c203193d366636982930e3530a603881069627346c1008c4494ff07f45994a338cea30a2518c5171f45278636d806d0146077453849b58db601b4786850f1e2126ae28e851f1fa9262e4da81fd13d9260603c950e92ef0a34783493b83d6527a49cc293054a3dea428c93706cf29741b3473f986203cc67446f9862a5384a4c412d806e04b474f80711d563abc3178e9d0df20c54762830d051a01bc75280731d72001c237845d0e7e0c1c76082e70ef6047c2898ebd1d563abc1468cef056a0ae40f78d411d451cfe75c89390e4224643b687031d991be674f80711d563abc14680731d721c040378051000e097c444888d0ede228c470892906d23b0437c82b90e7e03ec428893909fe172c36f8eb529ee513c76249398dbe2172428cea51d563ae432a846508d6196c76684070c0e176c1eb8da48e7f3a7c37c80711d560a3402880731d721c0412f888911460da47608887278a24dc75486e9000e1cfc16c824d075e24e239fce9f00e23aac146805100e63ae4380825f1112228c0378ea506c612d47688d210472080410d821316662c3474386a71662174475e46f980e23aac146805100e63ae4380825f1112228c1b48ec1000e1cfc1b186f901f64fe237cc201186504b601b812d1d7201dc7528eaf00f23aac189846501ca11bc199897686d30b9c49d412d931621447578981062e3b14383830d0df23af427c84cd1d3a02a43178037000e11bc22e846b025a0aa41b486ef0dbe13d4a5083070b6a0efc126436989f23ad442e8368825b00dc03a8ea51d3a3abc02880071d520b84018812d1d460aec13f81eb03b6059c2c385b510ba55b475a412d80620884096882710f224da4c5c981006e214403a8ea50df23af40728e9d1d5e18bc237845d08ca04a40fc93eb067e0d1c0f78b1f164e3a8c1808d41097d260601b885100ea3a9437c8ebd01ca3a74757862f08ba11944c08267025207e49f5829903de3aa47518d41097e3acc25b8b268e7f0b6439f4981806e214403a8ea512ef0394317812903f22c82428c6f91d7a13e40728eaf006e11bc2328eab066601ec1898e9d0c5e04a459081ef03fa3a8c0e78b128df30394757862f006e04a442880751d560a3437c48518c1213e432a865b1d4a17fc0fc85d116611cfe1708e031d511be60728037049e119423783331d5e1c0474e80a90c5e01449f0855d020a3b121b4d47306d23b02317c0370c5e3b8408b810d1d5e019c784462f823a046c08a8e9d00ce3b5201bc0330c5e1b6c518803708de11742328a3310a20c0411e823b0e7e089415582af00fe1be43678981097e25da4c0c0330c5e1b6c518845d08de2144180823b00fe08f411286f914661cfc36784d5055e00dc23284bf13562b6c1b08ab890a328cc019862f0db628c401b81eb08ca07b442882250dd200fc155824d004613544c09305131626ae08d8bd293172ae41ab8a54930301fc2378465260a25de4bb81250ad20ccca398e3912fb29fc10189e092ef25dc100898a90a328cc019862f0db628c401b8981023621444be82e1135600f470f49ab823e00dc03f93b90a1e37824bec1eb03da25f404a89aa92fb07ac0f6897b163e25f401181fd012e2c42428c0370a6600cc31786db1ed236ec6de80311e1a356c4288881126d294601c86e31c520ed24c0c62f006e047c6cc8a511daa37c408a89809be318bc08f80330db628c404a807f27722f4a6ccc0330c5e1b6c23784651b320ce46ba8bd29b3300cc31786db29da2f4a4c0c0330c5e1b6c518803708ba11945288ed513020c5c1898ef31dba508425f8b54930307ac0f68981164225fc0fe8023012e2c4a6c2c1fd162134865a88bd584022c7a5e9cee50a1e3ba2519c0330c5e28cc36d8a31012a15b253cc11f14e329c428785191fd529c67e885131fa928ce0f581ed1466295e35c86bb004528ce0f681eb1466008c36380330e9a2f4c0f681eb1466008c26a807f006618bc36d8a3104fe00dc237845d08ca0b6418082ab14ae3f447c08bd5066a) (ReplayFast.packedGroup 6 0xbc2ae810f114e3d62087c6f500a213fc2e58917021e093c46b8007005e1b7c9d88fdc821f093c46b802f0dd2001c00b846b0cb61b5c9f995050a66161c0b1810f0552092c1d8817b0f1e042c811417ba89e21320b1c8d7005e1f9c0b1410fa7623f22000c6f50a2e01fc0178ed50002210c420939927e250d427f85570ab61b7c67b959f1dc9022e01b8007005e022c36f8cf681171194237833300fa00dc03d86f50a2e0144317807f005e197c32a864d0cb60214420876f27e213fc2e5810f1e123c1ca4c94a51e3a0f1c0cd808b2a063c82045c08510821dbc37e808b1e2a0754785410f8a2e1bd401b80510c5e01fc042884127e213fc2e5876f08ca11bc199807d00f600bca6c810f1f5a3dec39094a5078e20ec0cd8fb30dfa022c7d381d51f39043e03f8517291a041408740f58dae4fca019c8d3006e0144317807f005e11bc2328a47124a021442193c50e7e1bcc186833304e20ce403a8267099a18bc01b805100fe291c042884110a64fc4a1686f509fe00cc7828edb1e8a02a407a817b030228a441340338c5e00dc028807f010a21049f886f509fe13344298843044200cc7848ee11e9202a4414817b01e900ce36c807f0dea00bc5a08ed50066351a39fcfa31bc224547b546f3806e1cfc03e82b504de18bc028807f148e00bc4698925010a21049f88a0f13fe2ddc3798b410ef23bca507d473005d2496a168a310a2e3ba428e851f1fa224cc6bd473f948e50b4469862f00fe24943798a0f0a2e3784788873f19bd283e03f862f11a6291c492865f0caa01f401b80510c9a196c042884127e22cec50789ff297d283e317803700a2291c0428843278a1bcc50783451229283e01b80510c5e2d045f449ff9e0a53647ba46f394623e8c7848fad0de61574a09492591a6291ca16803700a218bc03f802f0e4224cc4928a311f3e021436b884327324fcc3b685330d660222492c07d0c5e01fc59d942d0c5e01f40948b39068a2d1a469c07d006e01e446982b508ca01cc237833300a2001c03f802f13fe1b7c4928f5f1ef63b745078f80924b00dc02889251f5a3dd47798fdd141f14745a04925948e50b401b80510c5e24944468849010a283c1908cdf14f214746dd4a798a3a3e7a492c6fb2932097c1908f0891a7119401b807308de01e4199807700a218bc03e807f005e29e415c89ff19fa234c7d68f9f1ef63c24770851d2aed234e03f88d3124a3c6c78395231e192496000884110921dbc49689251a833e3ca7b8f8091a701fc0178cfd19ee283c28e89ab1f023d346a089251e5e223442488d2941f14747864001800215645074a799ae63b8401b80731e1201e47bd805100fe00bc6e0957714f23eb26e0c51d19fa3e7a6b9c03708ca01cc2378079066618bc03e807f14f238e459d4cfd8a964f1a53cc465006e01cc2378079066600bc4ffc72101071c143b6407f805e09fc03f893910aa27fc01b807900fe0a9403f893904fe21544ff803700e201d47d18f09010615747d688a78e0e4ec242ac2a5053e3d8a03fc07f04fe04b475789ff05323aa2041ca5704fe28c47a48fa3114e0a7c37a8f63286a1ba44ff88e3006e18bc770884b000e009c0418855034e3cb252bc2a7054a3e724ffc04513fd213623784652a163a04426431f821a3a720aac31f02a9283e0d68ed892ef1c6408f459b8222045c76a431f85260a7c7af41559d560a1c754412f8322078a03fc07f08de11940aa859b00ce01ac199812f011a0c7c7a58f9d1e163dfc08a81f906262c8218fc59b025e023403f846b08ca055403583fd00ce001c22e84bf12ee295c0fc831f0d5f24c4317431f964e104c592412f8b3601b4035806708ca01fc22e84bf141e2f24097831f0d5e15741488f8e863f0c7c7ce4a579e0e0a247844a0f88ca166c033846f00d651024ffc6e905fa09222cdc03704fe39aa284c20113fd07d6100859a82ab09fc0f581ed00d200dc01d81f502aa089c6e5802309aa14240e98a7893c327c410d8a0e92ef3d1c1448f488d5f3e141448fa2863f0a8c1468f7e80ff09fc32a865b00fe07740e8831f0d5e089c4268dcb0c024e7453c49318a9e5112357c31f1262135435781549277048401b493180fe077408f86db14e10c7e03f827f011a278408f41f585fa37aa03fc07f03e7001c01d803682f307ac0f68a5682ab37040aa8f7a825f25dc784407f84fe1b6c0bc8127006e01ac036807f0dd2092c1d781f280ff370408f8f7b00fe143c09741f382f2049c01b806d00d61b6c0f98f2b051a3cb20f9c11f03de2f4a0dbc50d023d05e613f80a2825f0a1c7b5407f850e3da2019c059005a0214a0988431082156c2ab939927e25614419402f8066047c0178f1900e6019c67e402f823e00cc0178f5700d201dc67e402f80fe3f640198007025e00bc760802b004e3dcc9e78ef0805f04bc03f8fd90066001c237845d005e023c0938ef1060e00c470f402f806601b47f7812f1d0e05c403f8fd9000e195432d8e731d163bc40488031005e3dcc79d82af12763f1480185ff036d04be03f8fd91cfe35cc13f8e751f16088c03f8fd90066014422e864d126239cc77880a903f225d40f981ef03ea3cecac4880d166e3a5c0488ec11cf2210c420882902f204bc18f8319118a257c3fe4e9780fe3f647398ef103de3cec019800712762c340d890029cf3)))) (q (q (ReplayFast.packedGroup 6 0x90c7234ec19a821daa75ec28920e13ae63ab8e4e9d670a648354a5794ae3abc1518eb28bc712942f14eb5a0f20a348434ea986f20ff24afc95f0ffd3a9601d809a9d3b1ebc1de4e9780d2065a18cc3c906313a2e23483009d0f00ec04e4dc19b8241e2740c141077539fe2c286609cf31d94748431989420f3c18c95609ceb10646064e4780760c0271ec33906661c1c70fc06b29693806930877524bd37ae15d82b300d651826f0c17307b93706143906a9b7b11fc3fd431b863620426ddc16107813666218812e9b07125470047618d1a1d826bdc0470b8135cea4a86029abb191c32b85529a9b08ac5ae4d4788c20eea6a0c7f3059e11d21eac3d5064533de033809e99cb07a40f18069013d0c6e229831b07b5306e0f5837b260d305e3d783be9817109c20a8c0497d310946224be78086059a5e9c415192d2d06234845b08de2d025bbc46908b60ef25b2c15700452c1e1de83bf00920922581cb03160e1b3a5aec37b00452cee19a8b3b06712d069aa953708e92cee03894b48fa71adc35987d2928f251c1e14a7988ea4d5416786ce941f124c5074a4780d609d2518c453064528a61218304941f0c0c1d0c3a108e927fe2bd85be936b1cbc60d49ab85a2197a4a3c469061115862518560927712a45f345d78916175a1f0c50f07c10dae380836a92631bdc6cc40f78a2a03da42cc28d10b11b8625491c4830f1b840c34925869a2d720a6c48502990cee048833a863b108418e41a7834e217248fc51f2a85245e02e95208a53133c29448278d22209a37ec4a50df9236e0368e6a814f019405345ef80ee17ba46bc0671b79234e3768d4c914f146ca54432f80d20cba452c5f127852286146948c833f13540cf406380c6245a2acd2a30fb21f843ef929087531ba42ac432d87520cb2272c6eb09c9227e026955c90b712445b24853809a51e2426d3c728320c02413c4ab10251e3e24a81610f560efa39fc26528d11bf634493888de71c242f9939e8d5f3bbc776866087ab4c3440883d5117d1aae2318457060512761a7849c8cbf12c4917455b866a0ce40568c1689931d1c2644559808a0bf412643e1805a1b5c37a83e1010e210c420939927e25414306883287c31bd401686d70c3e185c46d950487bf0f8422783de865b04d4196455780ae551227fc6e905f60922272c04b2a610daea7e949b2add00ce0f581ed0065097e2f687d084431b94a4b41c18d4e206a0d3c5170a3a3f420c3c395046d05f6272825e82f701bc08340818402391a03fc513023d00060008081025a00bc03f8ebd023e506428c8eb482c710fc158411380ce24ea03fc07f0103020403681f31815022e06a874880ff022c000812d005e506475a8eaf0102135403f81ed0a9e048c74f81131c7a038475582d905fa5234754888700724f1448a41138002022c096802f2832048c74f8eb50dae0424757808100fe11bc2328007004a010c02294ed1d463aa476283390ef20c5c08982370292051453a885906d63aac44f870d273a216c9e085cb29123a92089c87910fa1dbc451948d06d63aac25b8213040224d44c08eb3086e2f0a045c001025a00bc757808100fe153c49880df000e009402282d929da35d475489151d8a3a7c43e8779062e0454ab44081800200bc040812d2832217408f408183e601fc01786db0116020401b817b022607047d1411380d201ac0b18f851dd23d4437b811282f7019c4da811e82c701a403586f5023e143c5e98f811e9a044e05481f91299043e38080650ede2292045c1271261020608486ae80a7153c2b6400180fa01fc017846f08ca000408f941914f2145c28e89ab0a9e3f440458007004a010c02288a11e5e3da47ee8d7506721b6478680530226043c0408d83108621047c093c510b61c349ce8935046e4f042e583c7028a061c7a6410f8346069c672408b89aa01fc01781ed1c7a24c40708f8102460b6417e86f71e1a3da448f802b0ee22452019c225008a008a000c07f005e00dc317800700a2234c00080710116043c0198f7b1dba009c0428849125a1b7c6a0403380fe00dc0008071011600bc469810f00de014431786f702c633dc01380291dc23ba476c80331de63b5c46e89470daa3b8ca1d8ef682c71bdc01b8051000e18bc03f802f010a2104424876f125a55140b183151f46504c3ad86df290e3e7a0b1c03700a201fc37b862f010a21043b7826127e2210c03780e5000e00bc7f98f59099a504c27f86870baa05f436f86ab1fb9022e469802f0116043e4928517021d022e000802f0e4200dc037807111a60144317807f01163ba47c28f51004e0214420876f2a8a237c186883b1ff5022e03f862f006e0144000807100de00bc003808b14ee00ca045c6f501ca01fc01380852826210c420876f27e2022c7a3941f2a89022e37a84ff0d0e133401787210eaa01fc48b85d501165514a52830d02fa20ec35586df1fc5022e3aa802f11ae4ec2019ced91dba3bec28b89188003234c01980011e223e8c03f8ee9005e043c2ac88410ede52347c28037000e229c7748f11005e3fcc045810f8a3a33f47e8408b805e01fc2ac8849125a53dc36f8fd0800300bc01988d3006e0144003862f00fe145c37a808b00ea000401380852826210c420884927324fc449681631e12043c78d86df1ab9043e03a8f030eaa043a0b1c03700ea) (q (ReplayFast.packedGroup 6 0x4e5e0b895509287127c4a15391840608544d2538f827617f29c4c203042a2efa948c3bd2b120eea75ec6971d79485e10d92909ae3090c6b850898022001c070430b82ae0c2a75ec1f5043627c2150c2a1242e0a2c84442a185423af2906d07d241a0a3c91c53838dd613da9c0c4b308e94dce008800701b14dc638686cea6db4eb42fe42d585aa1caa845d0890a1e422a4a3c94709e14dae83e850f20fd4b7e96f85c6a6d31254406536388c2115c1de5359826e059a99dc22526754a8e2be92a2a67f15f40d0506f808e1712836d06f20d91bee18a86faa67708a41815335a64a4254287909ca64b145c28e92a6a6471cb4000430b8b020c2a990c21928194c7e9e384ef10561bac1e0531382e217fa37dc6fb28294a4e21c881ea43756441de51b1a3624a4c1eb921aa3871f0c8e15311895a12bc49a4947809a251a586c2030d2e514c10a8b0c874f124c1d352f786f60682971c4950f4a2032837c2a5051a0a8c8374e7f86f611b41be8e7ea487089492152dfa78e0f02968c4f3001a1b3a069c0d300454a8e1bd9524a53b1aec364875090cb1ba417c430b86f60c2a2d7c5af10c929e62498a78a48f086c9235291840627b2923c2031871490e11382b09be3086c6f84e69892639a25e2c203043608545e251cb8dce13ba5b2c03d16ca028286bc37b078541ce01e83c29de73bcc86b4d7182ba013a29bc5371ae1417601b8660875701b401f809e87430eac1d04edd83c20ebc0f342a7854e4174143829f1db90a9e15382911db9417682e8293239541868308287053e41ca830d0610526473a4a3c493008e012c4a3507b88d2116c1e1506da0f6482c153906ca0f70a4c148907aa45f1afc2c2520586f6055c09f49418432086c4a04b5da6aa2d7423a52038d7e1acc3d74e9d844a08ac36686bb1d39435e61c8c67067e31422d6d0d705d2477a08cc027023216b28edc4a11a3d3bce7798c33068230c2779c34706a6312a60bc3bf0f063bcc60b42598e6e122412c51c58026001c0b6518f8d1606040fd4895893e4ca416342f185e222543705149867e0afc1914c19881a3062594c759090e2ca28a3c22f06aa47a28a1cc5d03fa2faa88ccde106e23f2445a510fa6ce1ff27ddc7911f75441e1b88fc8923f155ca12891e9d2b1bb43d84dff9bfe3a547034dff8f3637fa874c43308720e0a3c5c6e90499104e2098d0d1a02102c68d43f787ee1e2a869c217158d1e2e09c878a847f10f411f809705611e2e3c58382a15f19fc9cd5079890619bc8a34a3184a2105c5188d1e9c3719fc2df431b8636386a838c1090ae13dbe0c48f6ea03f085c0ff8ca68aab1a343ab85549d1b3a344d6501b83fe31c2808c4350149053e0c0814ea00f063c03381e6a00710342548c189ff70a4c90a4f0d894a3c327f9cd3b045e364a78ad2ef1e2937fe3cc8dfe9f8b1cc47e24fef864248527f1cdf70816388a7eecd9b0816369a7dfc47f0ff90c6e242831a9b2336447df4fd9a102144c83f4fd58e124fea7e4c2bf090211527e2c79b0ff137861b8840f1bc13efe24287fe9f7705041cd4fb7820a1c3a1c7d39508aa0e3c1764fb3a7061c84a2844c9892e13227d6c49708e93eae18087210dd21d2274ac79f1d291e1e3c387b09ef73eac7bd8de49f5710742088e149f470dc41cc4f9f903637ba457c4ad115d3c363448f0c86370dc418d4f9d8c52170a7ccc48513693e56112822705653e3e7c78dd30eae37227c7c7591cf10dfe1bf84009f171bdc130431b8f820c6a053c4cd014d20c6159883105713e16256843309811e5e3cb879d0d613e060a9879f07353dfe2ba85989ef710546ee4f75a61a1b827b9c78305e61f3a136c26d056d029e032949d014d3dbe1bf873e9ed710cc0524b63a4862d8c91f4831807e32b2175c453070e0baa0a7c4a50f8e515437e4145828a053c4184b638dca2d8a7b4c30106531ba41944f6786fe11d2194c03f04950c96194845106493d8e9a49367058d3d7e9b1886c9173054c45c47ed86e225944b388ab116e20dc1cd83dd03561fb27acc03d02c93d5e35987b09ea319d47a6c9491ced106e02695628827104c6ee841b1c29104e20684131bc93d2e18383031e930114aab4f478036003406d4f45893e4dd279ec47b05d93cee0038166960f1254583880c9e6f12940c24f3386720cd403894429e5f12543d5867f10193c5633e85530cae171a605cc0b1e5d39d678a803f0775302e6058e749e5f302c70a4f29891a50e2790c54f0e9d3c7619a833705a24c4a78dc229044e0cd278cd23f23b60ba48694f1587763bcc1244f118dd21d2a786c7c7102d3c2e3f994aa9dc33b8419b4f099e0a01d41994f078fb21f9c874419d8af20672782c33906663c0e38394b49e0319f49e54efb8f0625543d74ef78b021982779c3bb0dda0efa583c3bd0dd22c1a778c2b3057601ac9d54899a2320ba488743d5895222641ea4eed80de065a774c9651d990c6e250930d11660c6c45f4ee589520c9e3ac83269dc71c243e745e18f8615d430681810bc13b8638587ce9dbb41bc14e90589db73aa4a9c84009db319142e0463f86a212a43ac863e9d8b3b14149829f23913b5e34692029dab019c03583329813063460443a788d20e9c1814ed18fde124c50783030c9a0ec44064ecd89422e62764d087242a0a148f44ec5a0b60a1c8364e478926) (ReplayFast.packedGroup 6 0xb428e94af125e02142c381a30c6a1a9c08e8fb884831fbc7e98fe10fb23fa47f286a704be10cc40f408380ae50dc13f80830a3a145ca3e86d5048209847d08fd329321b4a130c4d30dee015c13083c70fe2089438d94990e3e4fa49b7883b9ff21f647fe471f8fe6197423986530c9640847fa8fd50fb2409238dc7f30cba11cc329864b1f4a3ec47ea94088dab1b542ab8fa08dab52642ab8fd30da74fa47ef455790a61496026847108be514207ac6d30daa33f480a4083a86e1fc43f7941f286e3edca3c80f5125a2124a22805704fe50dc7db9479125a2124013892927e2526445086f704c20f1c2ab830d1fbe3c3c77380ad0a4a237c7a7806f01063f4c84795410b9604248a2808500523cc2041c7f3010514967ef87f310763f9207ad40d04fe015ca4c86f704c20f1c2ab830d12621c6c38f87d91dd200b4265855706a20c3c13f805729321bdc130822323a2210c424939901ea1494a574ee98fe23f949b78fde8e3f041481045258f2a2394292871f1dd151a6a348fb0a8fb1fc43f7941e9f6f50dc7db94798fe21fbca34941f1f6151a63f787e51f5207047dc45518dde1fcc3f783b10472405477c85510ea1507e1d88e949f6f09fc02b94991f6e24b4424802728d2507c2ab54698dde561c77a4fb784fe015ca4c9425009a24c47db87030dbe404a7dbc93100ae5264a1294690e0a3edaa34ccfd202524c63bd89309f6f50942ab830d1f6d51160169444a8b70ebc42953e98fe611c423387050bb24fa2a28d58b0dbe0c1aa22c11d23a150563f887cd0f9e172c1e39414a86f06a415c54358f7e40d2a19c82702631a440985415a90a423aa09c6ef0fe21fbc7e34fcb8fde1f64a1b8fcb0b66480a9f6c25d1f9d3f1e2d987ae9f871fcca19492f8a3a24ba7adc5170a3a3f4a5e2c5171d7d14467f485111da5097622f84670fde12fc40e41a984fe0aac157811f04ba2f14a0e81a908da119c1fe86530cb217fc3e84f3f9f86144c7e041a9807e117c236840527da1bbc2f494010b6a0efc126840527da16d4a00941508da119c1fe847108be1f442e581a91f8e1cb4a2841a98fce3e4c79f81a91eb54fb6a0a846d08ce0ff49f6850f1e9e3e0c7de87f10fde1f9c3e787d11fc21acc2e587af035216dc79853eda82a11b423383fd0fe21fbc7e08f871ea61f442e581a91e6a1f9c3e78ff90d6616dc3d74eef8c0253ea6acc62b29f52e4e4a0901f166608045c94bc5855e35624b1cbc512c607f41098ca69ab3117c23384bf0fde2074605cfcf0fc240d212ec25d0a0a0abc12e850b1dde0974157850b2825097623882ab08ce00fc157811f04fe09746ac94250ca619649f685fd0e060cd43e586ef09e6134c034865d08be089436d9587097e0c1c1268c0b013a0c2c01181030171302e3f780990ad220745e28c0b1f9d4fb601f825d1ab217a49f685b528893566034845f08ce11b4a1881d30be20ffc25f93a7286a143c7e08fa51f0e3ff46ac8f34a86b117c23384bf08da0ffc7f28f831f7a3e847988d59879e50d212ec46708da09741ff8d5903a6066aa22c03f08e2117c23686ef09e650041df824d01aa504636d83069ab311b423383ff08e2117ca1886ef28223f047d28f871ffa0f3c36d9587097e3fc41838eeb096e0b9c6ac54118a263bbea088fc284bb0974a1894251dde3e942898fa8a86350c428785131fad50c67f685191fa53bbe3598703286211c4233833508be143c2898f891f8640247eb83150db6561ca0784bf060e3bbc25b82e71a8550c67e087eb1fd90976a0a803f27da0424a228fc11f4a3e1ca1887031fea1de418a87d1078e097444488a329b551163f8850f0f9a00fc9f681d30d661c0c319945b007e4fb408486a7024a15a4a2293c71f063ef478784b710b1516e7d094578ad213caa28d587060d51163bc9028a8831c241e24dab896e36aa3fbc7910e5a1fdaa1dc5d9066950de3f087df1f8550d625b81bb180150c63f887cca85b1acc3e654258fe61fc411284d30dde1b3aa10c7e11fc9505e80994f71fb5505637a86f71f0d504e3f587df1f9950463f0900c9f8f1b6c7e3540f8db64012a06c6d70daa3f8298cc4912631500e17193eea7f74fec287851321d94fee875851921ed4f3e33b93cea7f3045442c530785c6433252eca5d06d93d2635084e29d831bac6de417d8dee05f21b5c3b11e910a0e141836a910b124c9838ec08a2b145444290a2a7d704242b64885a55a146c96545158a2a42ac28892b48a2b143428a909a86cb019418a9499110a0d92013c027051652c28e8c05705160212847c701286141d64b2931514653fce7f98e04a0c71a4c6ef458f8b1e4bd2147c28f20c6423c1419074851f4fac14d828f23a14fae8f6828524394f9e03582789e77004c79d53e181aa0c122c7d2e10b1e4aea9e9c73319e14f3e2df864f0d514c6640c88089b7b19dc31393189a5334a43a487f329e5309e1bc8431184d252e4a58dbca79b123c17b53cb86b212e29e1c41d11294f0634b93b5904613229d7c2bf28ae1b82487c9ad0f42243a0fdc4ab03f54e8e28e851724914e761228247000e1acca5a45e18d1617821f0c05907c135d62ec8d7481ef00ac07b518f8946463a7b7c4371edd1d862548760830f00d40c352b988de0004396845d060d3c6e34892b88ab73c6c2ad4c15894a3052071c4ab01c5))) (q (ReplayFast.packedGroup 6 0x15c0be42418fb23fe20e4c7bf1a5d0706035955b07da04940dfcf05148d009e013811e80bf1fc4385805e81eb0124abf40838fb240c202cc6a700a31fbc40d404d9eb63aec2878eb68053514c5868a7f1631009e01380290a2e143c02c40298052009c75d851d00a23f4a013c029004e11c422f803f01060134122841b04961ba407a9431037e389405141bf80d601a47a98f8700ce3c4c233846d011a07740e08fc081eb009c026841b0106019c034806b0a1e06fc7a7404d8106019c034806b0052009c238845f01ea028c09381c90a1e01340df9411113d06fe233847106663e0c78781bf1f410136013804d1e9d072623384710666009c7898f871ea63e940dfc31303f20a3461940f5837e020c03480291ea601ac7c380671e260234013846708da07047e081dd01e907062048291079a0ff459f8c3701d234220dfc083011a068c1c2846700d201ac013846d0a26143c0e0840907fa09040e4845f08da3d540df8f4e8483117c2368f891f0606fe0ec81be83930f3414888d1167e30dc44588bd041610aa0e0c45f08da03d40ee81d91f7a06fea0083be81eb00a4325865928623cfc2f484c704b5020e01f8029004e020c26986b9049650c40508467013e4d5c0928e6b291653740ee80f50a1e3bac0f78f3481eb134c7878fa11f7a3d3c0fc84b713e1020e013803f013e11c432e8083010b39ac0424083804e00fc050802908e2117c2368659044a008c0418e6b037e2d9409f81d11cea0c1c36d9430814f02a411183130512029a014c02901ea009c01f806d01420eac26a84710cba089446d81250172008c0df830b29f506fe013847108be091412586e9060d020ea4594dd027d00a6014851f00a21fc47eb81bf01063f920dfc7e10fb23ef4a3e8fe083531c743ba873881eb00a402cceb700a3009c026c525113d00a626a87f308e219743f884730ca6119c325846d044a132c36b851d009a01647ea86cf0de21c14014805100ee01cc03685011d4e101c19e8ea11d5a3b3c76383d70642088c6d28da304c61d743e294ea80531474112804d00b2146407a8ead0fe21fcc26a86cf0e0a194c325865d08e63f547678ebf004e119c23685051d4e101c1eb8ec71d5a11c423383351d620a3401440f5844a1fc43f984d50d9e1c1402c802708e219742368659007e0eac12482d900c6522ca6e813f00463624042c1250171018e0849009024a3c5c7d48f890ef20a3402e86f8809b146428e86ed0dd21acc36b84cb078a551c028807700f201b47538ead1d7e3b0c7658ea10dee4fa4763871d0642013408c8ece809b088c3bf83d70d62223c1314029862a33ca013c027292a047c01481a91d76147c28e8fed009a3f4a02cc7f30fe213549b84029805206a401382a904ba3b4a026c0270552117c23685e90b6616d41df85568053009c01494250e1601343f387eb0fc24034a09902c809b009c01494250e160aa47e58fcc8053009c15493ed009a009c154802900b20974818405980b2009c13f87f10fde1bb403183b9010a24bc42193990f5e161c07a408587c206fc0d98f391e4e22943f08f4080c71fc43f78e94805301347f08029034607240df81b31fae3cc47a785b7110500a60268fe11f42145c37a805904fe00a403188328053238c470884b125a021c48388d900523b9c7ed8f3107720ea2031c5cb004e145c0318f4f28421fc438583fb0fad018e2e587f100c653d47f2404d804e0aa43f393ec804f06a413f9437004e3ab40268f83010a3e1c1f08f890fde07047cd4085810a3e24a3e8f9302321f647cb41198fe2020a042c4d50fe6197423986530c9608943ef8f971faa1bb4042404d804e50dc0268f870ca6134c11286ef0c961fcc32e84731faa3e5ca3e87d91f2502163f28f92809b009c7be81a91d5a1bbcac38cfd1dbe04647c6402d8fe23b8a013c02d12521dbc0d49437004e3ac413f947d1d961f643f28ecf1d7e01341e383f1127a3a9a026c7f104be4dbc75d887f1d8d00b60d49437004e1fbc0168eb728fa3b2c3f28ebf1da61a9c9498556805b06a4a1b80271d6200b476587e51d7e1fc43ec8ecf1da601342878ebb01071c242f687cc809b09fc3f887ef29ee3b1c40e843326dd00b6a3e9436804f50dca3e80830ede24a40168517286e0134a3c8931111a212402b80270fe61fbca0680850fb23be41209014810b020c3b7892904fe00b428b8057286e0134a3c84fd12622234424802711c2423c2e5808504c21f44381842f282e0ea477a42618fe61fbc02d8efd04830bf478840858fe61da4a0a9024809b50dca3e946901062234424876f125200b428b88e1211e172c02b80271262155ca1284f9286e10bc11c85510fa21f64387893300b500b6041876f125222344248887273250dc13f804d010a51f40168fa11f52229c7d8402da81a015c120802d0a3a541449794f71262187c8048fed12424012120cfe10fca3f5a07ac6d70a3a52ba042c7f10fde507c67e86ef08e2117c32586590bd2561c2e1830728b501360418887286e1024112860928fa0214269804d0dde509407a85570dbe10bc38d824104c24fa4381883a84c31dec37b822308e2119c3f783350e3e0c5438e8a851bae36a449187c10f2632ba120c7f30cba11cc329864b202a3fc47ea87d900b50216a1b947d0106223442488872732015ca06827f0482) (q (ReplayFast.packedGroup 6 0x117c181447f88fe26d23c9c7931589212e1018a168f271e4c55c483f8d3220fc48e45c78cfa171a41dc7c100b507d625a81f4906719bc3cf933c8eff4d9c1ec45d7857e0d142eb476d903613123aec43901491ce6216953c89b3123426c471ba116145c28e927a8dc71f0420b8251243d1b5e3df9365104d1b1e8f291d50516419a2cac6cb0d721b043638b030e262b62288c67f0b8113661bc842d077d076e1bc842d03b312b41fe416b8dae27c410989a4804300849a084d31fce13544228ffe804311b422f8027030600840b581d9004e3de42698fe909b23d0c2e3875c83b3135480084d303b2144408f416b8786076c1de402182d6161c010800f09a63fa42ca81671e8505ae0c1802708be11b4010800f0dc605ac54b816707851b8e36086cb0e361b8c31387cd286a2b5a38dc4d52002134c2878fe88dc726f410a8ad882d7009c7bc8021001e0e141ca816b1e85135e26b84d9205e40c433046dda7b61a6236bc20103fa26e2017cad315b61b1c35c84d709b22b7c3a4872f005e4074330459b8b3640e408890be8b37045c086903a863f4e1c2cd831f1d3d187e34985fc829f0dc40a7455d8dae494a1b1c6930bfd060e08f801d803a144c0c14245a4aa477417490d48307060c26984d514e2187c7e9824506c62b2438d92ac86c7188400e42458c3e1354269800f002e1ce400e818314e20d8c04e809f087e09121b1c4d309aa3f4c36086b9002e003c0928127249244b48758363014215748f8824b2aca48841468313145e3444512455d89a6135492486c1002e0a6449b82e1145e21e4510876f091e228417b94b524410d8e26a84d3024e43ac92481090d8e1b0413f855d23e224dc170887d11460db41b18779061a1db4955455d855e09163f5824487c312bca0343aba79a4eaa0c1c01d0a26187c39c84d5002e134c1d58e6b0dc643ac93d818303de46021d5c4d30c3e13542ae8fd11fa61c6c39c827f0dba49ec15782ad249247c491086f707560494093912d107643aa1d5c01d0e72005c007809d03a2075c1f086210c360eaa36ec4d30c3e135436e46e389aa134c36ec4b72491187e28c801c8abb007428984d509a6146495643e18c2600721d5c4d509a62bdc30f8afc84b71b74a0142458a261354269851924f5014e28c9248803b096c26984d514e2014c00e83ab04fe1ce428792af0aba049c42582450ef620cc1828a6680a71ce41f0812700a50f8600e84d509a6143c9fd83e12495157626985710e364ad21f0c01d0a1e1ce436386c109a60f843b492b087c3134c3bc83e1024a44bc2ae8af287c3046c4cd425b89aa134ca1840dda722272a00ec3ab04fe1ce436386b909aa008400784d3254e0f8491482ad05564a1c92991f90072007443e884f10ca0264092812710f644dc87b877b05c2356c96592c30a6607bc3a4918910021dfc0b3401d89aa134c95386e30072003c00e8937122a096c87b82d901b921ee084812721ee12dc1708a5d126d20ee3b8891687c313547f68feb0e720f84092883a87c3135426992a707c247e401c83ab04fe1ce4007801d226e494c4508887278a24dc48a90f705b20b8c06ec12701ba153c96147718ee224da1f0c4d507561ce436386c1055e4a1c929886507c21de43b492c490cb13547f68feb10774b2c38d857087c304941f091368757219441d8027001e005c39c809f0d821ae426a84d314e255941d5887b24460a34122487b8a1e0eae007883b004e005c35c86c109a61354538956510ca1ce4050809f021248a414686f71cd6049487b913703de02a48c4894d03960eaa432c4d509a6216642592529077135441d91f9001e005c39c80a10346027c08486c11cd6049487b9253226e24dc43c876f114248a40f794b504f246241e3830d0396000c8dd483b89a620ec425c50f249520ee00780170e7202840d1809f02121b0426a84d31cd6049428793fb23e644bc49b88790ede2284911941b296a09e40e583c7061a000c8db483389aa134c28793fb05ce4aba3ebc2e121f91ce626984d50e721f1628f93248a1b413c286904c8f2713ec560477f89a6136470d473989a6135439c93348ebb16541ca8a968e731464269909509aa1c7e28990928e3b1a7435186608e37135c26c869f0d4a1982385d30d0ec11be633a8e6f14651bc624684c48ddf1a0c56a42a18542483236fc7790df11b5e93185db23511b5665f83e7840239221f1c3e707c51b4e39087250671149e359887a87c312dc9fc436999fe052c5eb424980d6060a0d9c0550365091637a8109007e1b4c093812521da492c897836924460f8493e84b70a4e21941228249255e1acc1738e1f206e338a1f0d12f09f20b744a891b72566180c0fc83e08a4f00fc03580a1225e492c20484b70a4e46dc0fc8c39091e546c17b8a468a4f4eb43f092b286d302a401f83131142253444481f9114646dc1b482dd255e49f470184b70a4d1b4e92582af24fa0aac9118109023e049489784b70e2621620d9c02b03660a6c043461f8af23b646ef4557a7464daa2a8c4890e62199c3fe45258402084c5df44738e321c4c623442b8b823a142e143e18bb6310a1d5d1bb03f244da1d4d24716250a2605284bf0922206a0fac1f513c1098e1318d3b0e263492131c7150e3239ea130c0392a09097e33d931884b70b8c14a93ee82fb1fac7e740578526) (ReplayFast.packedGroup 6 0x277419f89d8821f194c32c89510c02541a010c02708e2117c1809419004103de28d811e810f021c3b287571ba1021e6e387591d1d020e1f8803980b217fa01ac035201e046401c805f1f36021c8008083205200d48078513004e3de436c817c8107021c8008035201e1fc4329865901063e6c4a780350232403a041c119004e3de41438536806b021c80080271ef21b6401c84710fe2117c3f780f70106017c7cd810f1da6061c2878fe928021b6c8188fb9203a0c0c3bd82e303524dbc1e394a5110e4f1401a82331e861e6c3cf85b51b1d06a60138f791f724074171847108be0c0c7cd846720520cd418a8d4a830f00e4041805f1f3603dc0138f790db2021c80094150e0640a40bec8dd1f71043e04382832001020e043900101060a0c7694083a06a03dc01c81dd02fa020c15683ed2906522a041c08720023e6c03280690072077407b80271ef21b643f9847108be3ee40c384fd2052020c7f481b31dfe0c041848a51076a14cc43c8527021d061e04390010a1e020c7f4417da06a021c80080271ef211c422f865308ce11b432c8f5d0c0e176c0be8f9b080e24641eb850f1fd21b6c7dc8303203a0b8c6af417d810e400401c82ad00d6348c050850f00823fa207bc0271ef20a647dc4087804e3de4043828701ed020ea008082810f05f480781b5004e3de436c81871e8600d443e88b1010e40d47e19029046a15340d48efe846b29cc04141a9804e3de436c85330a96407417481a8830f009c7bc81b502fa403ca5385b50d661b9c415901d0a66061c77f803105d208d41e2887d1e46213c6ad8fb8830f06d40be9599201d00d60138f79006a1fc43f78237030e0e14a359030836b047c7f4817d201e00e40138f790a3a3b4c03681dd2a2240a40d98eff0a0e1c347cd8fb90ef20c5408d87928367049c743417d810e04663ef9034810f1c2404385071da5021e2858f5d0072046480780271ef200ac14f8055036a147c04388410ede017c0168f9b078e3e2a07bd4951f3500e601c8fcf004e1fc422f87ef08da05f43f38c0b201e40c43e78efb0d660a5201cc0f700724004a83817d181617b4807403989f203dc7e780271ef200e4769829b00561fc4329846708da196428b86d907263d7420081b310864f144a78261046d0e4e07b83fb181503de1e38fcf004e3de401c8ed3053600ac233846d1f360ffc1fe850b20025294443888d278a212407b900f04c21b6411b42838a2e047a01ccfcf0506098401c4295a8de16dc1dd4261804e3de43f7838507260e4481892f31e8500e61418c0b080a400437a80271ef21b647e78fb9052a1fbc26094011fd200e4287823711024f1446a892b04c24fcc46c85870a66088480e44c19f9e1f9c818428385063e6ca4a900f00fe4002141d00f004e3de47e784c11eba154c80085130505154e233846d049e0ff40168f5d049e403c0138f791f9e3ee414a86530cb240d430085d305664e5a260d00f1f9e1304285885089833f3c7dc900f049e117c23384c108e24004444855320520cd418a85131b5522268078fcf10a31f8c81a4553804e3de47dc82950a6f1c0c289941486133fa480e80271ef211c432e845f0c963bfc184855305d214da425c5790c4e16fa332c48b018e19923c9c29905c221420b5c16b17e6080462e40d3801e03340694595a2a241040d2904a86d305241b44509977e08045ec41f5801e1ba40854033801e00cc01b418380165202040cdf1010232f20b5c2030436314200ec203042a2f0200bc7bf1285003e0b58183002e18b400e800f1b42222428487571e8a259498a88df0fde19ec353869b204e4d020b5c1f5003b005c0078ab9003a18240b585950c5618b45628ac30d121efc2ba89f1104e259c9c987930bb905ae0078ebc81bb23fc475402f8dba1b8200bc16b001f005c00785950d0a212a00bc02f001e368448b801701b9212e0078595109624b44688f7512352346007859511b62342496c00f12f924a61a8887f8952304a360c4ad10fd0eae34286e0802f00bc2478da10d82005c25782cb119622f459d4017805e1b0400b83aa9247447c7f79272922f12bc9bd491591c64472483d2f9246a0c5493a48e3a4260c8493848e1891e232a46dc00f0cd21652441c6dd0bc900be017800f01b921fe21695548ddf0a7c6e046cba68e0a6414e88da805f00bc00785708d7312a49d744d58e6224ea017c6b909aa00bc86046b989aa10fc04c86c1002e124446582f727560ae226ac00f0b2a135434285e512d623bc33488d089ab135424882f7001e165410189ea89af0d5476244d58306003c2ca860909aa295456f86ef15b6199c5fe855089ab003c2ca884b0e2e220a269c1dd03a2180a017c81b001f060c353800e804311c443f400f83061a84007885b0e5a1fbc0c1869b00024d02007c4d70306005c007869b0042027401789bd04222632017c4d509a62382010c1830d36008435c86cb0f62135c26a8017001e134c2b4875d005e0284470c04d034e4d0226bc1830d721b2c31687af0d36008601084d691bf11f41008a051af2287246dc287241509ee247827a91a31a6408f8609003922f621a951a8e73123439c48a7a3d20a348ec48a5849a0aea447d09b0a1e428a445d10f07b122265678201142d220e10189d690ff009c181427b87c209eca8d487b889226d2432c02708e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19d43cd86650ad228d24a8c22f0292253e113822522ba0a348ad4943842a269c49ec22f114f089c11288a6927712345138719151d24c624688de83e300049aa848d11b2236c25e892b0812003400f8099086650f446f86bb0d9a1ec4000935508ee1b24112892f03e224c435788c502921d448b24931844a4822497ca690cba293433a83710f3636420f8c6c90d76003400d81f10d5e0e548bb82e1118a1d44496c0e12185231610a8569111907c635d86cd0f6200049aa84770d9207c43a5926883e31aec36687b1044e08a416d82e1221604841999197071a05244e889b3135e07c425088c512bd24ae35d800d003e1b34112801b01b2260c4bd892b087e50f44b787b111120524862916705c245ca495c9830d76089c366822512f208bc3d8888923d2246614691d4921f47b491f82e121c9236e46d8f9511b9237e4d881fd13c5237646e86c90d76089c112874b23da4874140923e91bb1b2435d86cd144e29043d8879b0e964a5a46dc6c3044e1b3411582251f2a1b2c51381d9884610444d38a2b03b2534c1ff4163844e08940b148d980024d54246800d0036042406c86bb0d9a1ec446c88dd11b6046c458910491bb1b2435d874a91b71aec36687b1001a006c08480d911b5236635d86cd0f62003400d810901b21b243a588d911b7436493480c10d9d236636486bb0e961b343d8811b06b61b3c88248d5801a005400d80d9006d2346114822b091e4cec991847491632a743cd8b0a911b2a6c3cd8b08911326743cd898291031d1c24b933a817b485c05e4879852e0a0483b4851837640fa427c84f037a07140e39040909f213c84681bb2085213e0e181b922f92126424884f035a06e48aa484f9092410c0d29050909306f40e281b1207d210e00a801f033121060848703042e27b23eeca8d15963e6455d47db86ae0d84532476f8ede2a723eac1ff14251f0e11387a5844a1b2a3c9c09924851dbe7a28a9283b3089c11581d88dbf1a3c36f470b801a006c06c84c91e8d1c0e10081ff130d1b7e29195828d9f292c3cd8a688d5f26c43cd89d08cbb292c0a489a88c97289c31dc79b148118ce550879f15f517c622b83fc8bdb1e6454a42b1812e08ec15845db8f564f5a2dbc7c1170d156e2ad928d0fb64a5a2adc7dd0fc64b722a9c5c9122d14de15986cb143d146e008800701b513f60c084110f86128c99844c18556387a236c1611b7910161bc8431077d0f4623c93c283eb0b2c9d0833326a607d418043b5813207a21c9c49510110bee17a82fb08e90d961e883cd24250c268d683cf233d05be381939b0e4205ba16ec07327750a6e3499514852b06240c680d284eb1bac40640ab8e4602c4298400f801e02aa139c00f25a109860078a7884bb003c9714241801e353211bc00f16b908d60078b408467003c2ad410b801e042a0e0c00f274906fe00787a4836b003c6c441b3801e50fa0c3c00f285105f6007863a82df003c0b7410f801e1b3a011c00f0045028e9dc86bd0a6102760928cf6810b19b44874083808213c2031d539080209d202cc70b12a501469b38826809b1d4ca3685c0806b00d40268d4f0e5e3552026c7370e6237ca01acdf51aae1ccc704402d806a00b412e403983961eca016c035004e00b4026803900fa0ad408f80590a2e147c02f847108ce3e247f68fc3066a018c8044039807200b40268fc30106014408f408388e2119c19a805f004e3ab415a8ec700c71de418a8cfa80a300d47e1802d0ca61964a0e806300a207440ee8eee80c7016403140518fde014440e80bf28be2cd4032c1fd1635007600e914280c71de43bd90092026146436d8fde807300d4016811f030e013402f802708e2119c04280830a2606cc19a80391d9e3e5c7bb900d204a043c03283150d4e1de436f8d49043a0d9201cc035010a047c016804d00be061c0418513036605f43e880390be22f14a1880a300c601a40e88041013900e63298659007105f601a8085023e00b4026805f030e020c28981b300b211c423383350a26017c5e28f890146402418a817d19bd06ce3f886530cb20164806936f289a164a041c7f10ca6196475d8ffd03664dbc0418592836706cc7c384710ca6119c32c83351fea0c5466f817d0fa206d45f181d103ba17fa0dac6231fda1a9c6a48209189505f6219843702fa350a042c035023e021402c87df1fd906ce0138f6d0fde0b8c1708ff11e423baa051c0271ee20b8c051418780420164a18410f85c60164051d40f2861021628980350fb2016432e86530c961964a18900b0dd65624ac38f3903de1aba02fc02705320a347b0404d806a0214a4a805f023e013475d851300b23afa026c51f0a2e01347f68ffd030e0902042c2ad036606d404280a303ba043ca18811e810b003c23682ad049219640da813f00d606cc02f82270fe611c432e865308ce04940428023012606fc0e089810c0e047ca1886a70c65070619c82730ed106fe035847108ce06fa0dac2ad036900b60168034836b074454382dc8367003c156824900d6089c238865d08ce11b432c80412aa607040429534805b00b475880591f5206a628f811e805b1fbc08f881b03521c4c35380bf1f52144c28c87df1f4a3e847da806d0082554c0168437013906a63ea86a71f52144c3ef8fa5283a3ed20c3c7f10fde1bac7e3417d9896081c5f1411993aa) (ReplayFast.packedGroup 6 0x29145358a6d09020dc418b8163144608bc206839911524c349168a6c862f12b42578a6d14d60dc424c89af02e6103c18b88b512050c5e25684af14da103c1b8848111560b6e0a4839a82c702640b14209862e076425784ad0932082429b82db0d9a1b0c3e786c90d76005400d825f10321ed42c48773020e17b45538aab0eca03cc3df914c8bdb0dc47e48a5b071e298229bc6bb0d9a2a84545825f10321ed42c48a9315320e3e3b280f311f1082610482031535082634881d9095a1264104853721820e3c1128a4d145608bc19f91e88a6f0764256849909761e4c1c787c314550e3e1b88fc91832287a16dca69220e2aca104c2db220e082218bc69103b212b424c8965062e2a2c3e088170eca2a4a18bc1d9095a126418b838f0a6e07f44d94537916a259434887c1102e37843b289c0871f0764256838f12ca1a440ec849924590e3e5598819218228ac193c715017d0c5e348820314c618cc556420994c608244d442db955a08244d9428f8eaa248c18b8315222d0a163c881d9095e12b424c8457044e089429b825f050a292c5268a4514c61a143cf8c1914be287c33f880909760aca142c7910a6e097c0ec84af095a115c16d880d0cfe0a1414742db8a6e1b340ec84ad0d861f3c396879104be12bc2568457051e0b6c404867f050b1a14142820313c50a16240879f14f60a1455442db895a12bc3c8825f051e126436486c30976512c34282db155e2a2c53683450dc2120415f838f12c90b6e34282250f8217944b4889b05b6089c5358a9d057e0d14471832685b71f042408411182a491416d91ee851f282c5568a7d051e2a6a29bc1d9095e12b436785370bda1cb4256865d0cca1a4483a931a8bdb1b3425686c30f9e12bc45886af0e6217b2357caa114322acc544869109020dc435c46658f362a2a32ec79b13c518ce24082848bdb016c3cd87c1151514de5508a1915662a24147c4810d220a1615f8c1483e310e47ca405f844e089402f8f65050e3df202fc22700bd076601681d9045208ac248847511aa0004396885b044e08940f88155056a09ce4ea8203147907c600a8127006d076635d86cd03b207c429b865d091a09cc3d8800d044a006c14286af051e1cc4458428f83fa2862139c1f1051e197424686330a6e076436486c30d761b340ee87b10d8e17b42e2866504e51b1e35d86cd0f620034112801b050b0a1409380d88ccb197424686bb0d9a0a3c3d8843f03e214dc0ec8015044a554c0938569050a22c444687310406286232ec1f1045200541158475006e049c46a4537851e14dc21d8d9c8a6f0a3c0f881d90d76089c0068229002a1b34115853708ea00dc46a87b102420ccc52486cf1f5e3e441898f1e8c77436c0f791728c67003400f81d702c914de25e8a650d761b343d886cf0ef649da147c28f044e089429b428f8f86076414787311f2a28fa147cf9514810a1614282e905ce4792142d0d105c6436a0f8c1d903e218cc052848d051e18ec35d82270d9a08943d88285143e192e93b82e3241118ee11382250d9e192c76482e320d60a2c8ec428f8d76003400f86cd044a058ca1e87b1051e1b3c357863b22d20b8c8bb463b8c760b8c0dc906a8c7706e4843428f844a49dc904828f232d18ce0f884c4851f0b8c32e41f183b208a4115828f08ea0894113815503e20a3c25f800d002a007c9828163086650f40cb8f2513a226cc4d88f5113410a3e25e87c3051d17b6319879b0bd90a3e25e924303e3290450f8731147d07660009355091a23640f8863b097a490c46e9243051e199436182270d9a08ac0ec428f8d921aec1138225051d199636486bb044e0894513828f8e960a3a31dc48d08ee19940b1863b1496289c3a88355153918ee0b186c70c761b3c3a8835511611d4611382251d911b1e35d86cd0f62058c11382250ea2287c142c6c710f2484414290828ea31aec36687b1014a10d40b188db148228ac33a87ff12a64c349f18a368ccb1234495801f001a0594052840908ee1994219875111be24bc44489d10d5e26cc33a87ff06e2254c4ac88b3115a22e44e18589138e13f44d048898d921aec3a581490d761b343d8800d0036464c8b88889118a0b844964751803e00340b286c90d76089400d893b1262260c52585690ea2038454880c7219d24ee11286bb0d9a1ec4357920892631aec36687b1044a05248b391651112231494e4665891a1994113822512620a647624665944e290450f89790cca269a498c48d0d761b343d8801f001a05941128931144e29044d381490f36459a498c48d0d761b343d8801f001a05941138225129e1b1c3578149126124ae0528409091a11dc35d86cd0f6224ac219893d12761b2435d874b25e924f654d89c9111a2c2455681490cea0dc46c8492b8d9a1aec24687b112a21234495893d126224ec46d493d842a269a46dc227044a236a49dc2150d5d24ae11382251536223451e88db845e1b1a0f8c00126aa123446c847711b612f449581f1127624f44a1495194c608544d44943943e1c64529493d88121b2436186bb0d9a1ec44a181d703ba404449e8a41145619d41b8879b0ffe254c4ac88b3115a22e451c85c504e653942bc8a3b09fa275248cc227044a24624a1c6bb0d9a1ec4113800d003e08940b2894312a2269c357822f123324648f2495192a2290451e86658292)) (q (ReplayFast.packedGroup 6 0x1aec11482250602022c99d40c9806203249f7436581b603640b1821d844e089410e831e867b0484180431f86ca262a10ec21d062b28b410089d4850b089c112821d81320ad20bfc227114e0a64143921481b71f0c06d817f01b2089c1128ec5043a09ce56587171569087610e80d902c6089c2598a59024a0cda10ec1dd03a21024361801507d64ee4301847d112a0a120bfc0db04fe089c0068015044a028476240db8f86036406d80d904fe11141468225044e1b0c00a8299054a41640ee811f239e144c9dc91cc81b712c414682990d921b0c3b58227044a474c06d8779068e2a0a06cc227044a0364139817f043909ce06c8819043a12ec7ca8272843b1fbc107c8d10231036624884c501b21c5410740d9841e0b7c36486c30ed612b4366821d144628ac3ac80d8843b0b7c25686c90d861dac10784990d9a43043ae80a50f9e102410e821503fa282c4ee89e713c6097c5cc87c109061e443f6421d935e0c543ac92fa841f0b7c36486c30ed612b45098a83155e083c1288a3f218207f44e6420f844e48cc3b28aee82c7026c0b18317130d058e04d897302c6080c4c9416390321c2c0b1885b0e5a026c4b984910fde1b0c11486cd045608744b78b7f130a1f3c3e0903308ea12bc107897e843b026c0fe8972841f129c4cb8691182503663e795268137026c06c90d30212087439a420d86c20d4453741858b0a34aa06dcacb0eb229ba06cc0d90309026e06c81090fde003411480150456036c4208819095a12445bf84751f0a026c18f4163845208940c28163092e0c0206dca59002a006c08480ff01b21fbc11382290456036c01b8337030a12cc7d68162830b08a411284910602046206dca59002a006c08480ff044e08a406d833d095e210206dc84110b61cb43ea81ff13ba27ec254818481b30424006801b01b2220406d420b841627b44b9821d1415082e105820f041a261a105cac70416264a206c1d103ba1802102ca8d040a007e1b28201003e18ac25a831714321a4c36486bb001a1b3440e8a130b121aa42b48a010f5e51643a489f70e5e163a1eac713023d0d96109820113410c5e100821712e50826991933a83e3296419a401f803e1b3436187cd044e08ac0f88409083a100c1ff884308ae082410089e2841308ac112820883e307c41008a1883e307c4142c201140d07c624f82130f7e0b1c1428965262a4cb410089a10f220894500865d02c210c41e0401f803e10241098415084a26cc0f887931455007e24f801f058e2aac9f18ae8803f127c10b8201042611f41148015003e08944b2896d262a233425c89a1143206844b98a33265a532c396865d14020584980862d03c2276404c835313a90c563e089b2861320742c442858cda1e64306894a85031aec00686770af2515c2e042098776058474e420584362a6a0f8c2171309076623c847b1495073e342881482e70afc3ac83d482c7058c3ed897b06b2265a0b1c98715960d6c52741198d9a076425686c30f9e08140b184af0932089c00a801f039e10e421d819703e2046434882091446269c3e0817323420c4c18a8c3a8413089c11287c1041226bc0b9919d05024682104c227067e09444d48173234107c60f887c1044e484c8d6825113ba05cc4d741f193aa269c3e081732359073e36681d9095a1b0c3e7820502c6115c113822b044a0eec0f88209039e490c14282db85b60c5c18491a2862f0f5c1b2920a85b749141b291ac850b005400f81cb032d073e11387c1248a0d9420c91ad134e073c9ec42098f82105c92241f183b21b3425686c30f9e0814257822703e20a1410486e3143d0a16113822514461f0420b921f050247ba104c345067e28fa0f8c1f102c508160b181d9095a293410281f11455081625684af14da0cfc1028227044a05fc8f44205895a12bc536833f050e089c112921502ff12ec365416383b212bc25686bb0d9a0894142817f0fea058c3d88205149a2a2c5368a2b067e08bc8f2416383b212b4257820514da29340b1817f0fea0a1435d86cd0f62082425d8f9484131224113822524ee48dc32583150efe1fe2102c17f0fea0a140ec84af095a1b2436186bb0d9a1dac3e787b10d921aec3fa874b040a291454187311075081611387c1120d058e0bf87f5050a076425784ad093227644f189e713ba058c4f386c30d761b343e787b10f8249d20b1c371057e12241a1897302c6268420788bf09120b6a0bfc28503b212bc256849902fe27644f189e713ba0afc1b88481040a275410489a1081e22fc16dc8a905b5082621f8f94840b089c112833f04a208bc8e4417f850a0764257817f040a0c5c522420582fe082400f81d9095a00540cb84af003603f424c86c30d9a1f3c2068985040a26ca206c227081a039c29b8343040a26a229bd115223a0f5c886440d930625ec4b787c1223105fe10481d9095a05fc0ff898482ff1b340ec84ad0d861f3c3488209081a12bc00a801b01fa126425a82270a6e260c4bd87c108220dc47e48965116a3b3440b83dd1a3e0f6c3aa817f0df6245229bc6cd03b212b436187cf041210342578015003603f4073853706a20d0c53245378f824472206c1d9095e005400d80fd148a29ac4bf84ad095e29b436182270d9a08943e787c1081a08bc511843f05651036889811523cd0826348828503b212bc25684990412) (q (ReplayFast.packedGroup 6 0xc5425d8a1a863f12ec4e94295852a0a5a18ac2970ce6134418a4297852e08ac315831f12e207f44ba431f845618ac313860909961344267856915c626fc337814b0b3223ec35d8ae0862b133c2ce42958cd60a54115860909961344267885b04be1cb43c880dc852f08ac315821113761c4c4e74295851627bc115862b051607f44db422b84561a4c14a831503fe27e406184cb09a2133c23c829684570a2c1158acd045602fc4cc422b8d260a54145822b157e0a54349831f072b19ec40c86a8845708ac18ac663062a1aa2115c7570d1a1334267822b11ea157a18ac28b062a20643398abc862b19d43398ae6852b1a4c14586790d5215a418a839503fe26444c4868f1032267c14a91c6872b0a2c26884cf13de20644fe8a1b0d1a0e541eb43158ad226640ff8a1485170c54145859e8d771a344604315862a0a2c10b899084e71e7c13946af8d261aba333c09b003613ac2e0428b851615a4572831515c1190e0168660862b1a3426684cf062918ee28193bb0d66001c279463989e6103a2cfc217133111e6348847885170a2c1008a148b3b1a44460453989de472c37588068517080414540dd8a7203742cb428b8ce6127c4fe84d1099e1a34145454fa6ea21cc1eb450991f6165a25dc67509961344a658799280911e634689fc87af1a3426684cf0eae157a1cac6750c850c7e26584cf15ea2b841408af0862f1a4426684cf062d0c5618a8f44862f471c18ac75711ed0a5eac0853a852b259433a822a851730bc9ba4285879a48a2140c72f0df108a61408228844f20b41134281a726259c5fc4227920a089a139c59d0c72167a12ec51d0a2e4ab2115c4cf09a220b2114c6390c6e089e3df85dc844b1cec00f420f882a10642088bf6841719ec40642098a96472a0fac47b2795076633389490bc907062588433172d06fe145829723ad06d616880b882ff0484752417d85561422006c00d03e905be006847882c7003414a410f801a05ba069c00d01a5003e006800e81b7003412e40d9801a372a04dc00d0381022e00681be80bf00340da4023801a05f200fc00d021d006e0068022802b0804595400d802a017c18f800d002b089c3d2808a801b022c1128227013608a476281dd001a477c143920e801b006c21882250116089c04d82291d8a07740eb8015001a09fc04f80db03a21b0c366801f0f9e036200fc08b0d861b34112828723320f5c3e7801e81b72a9431086130c362ab455582811551026e02f801b0862026a06cc08b044e0894762921303ba1f7c907409b9546022c36182270d9a1f3c3e0801f01360a1c909409b803e0a64045401f8116089c11291e7051a475a00dc08b00be007c114801b06aa2b2a02fc08b00be036a00fc01f01b22b4435d86cd0f62026c0458227044a4794143921081b705fc25d820e81b3007c04580d904e5007e1128227003e3b14045401f81b612d400f40db896a022c13f844103ae07440ee8409044e08ac06d840702c6082c10481d9096a05fc36186bb0d9a208c38587cd09720a0446481270f6a4c343b78285072a18ea142c08b044a477c3f2891882ff05fc045422981160d4c00d421d83f22f3a105c08b044e08948ae828722d5046633386210d0620fa05ec4a9264d026e3cd8a8c81170c5410e808b017a082408c809b050a261a05ec20902320c7a045c08b04160464247822504520c0c381854f1e8d022e18a8227044a1b3c0458118803f007c05e421d862e12d410e46cf8d9e0ad2385c49f095627b218ac31513aa1c2c0ff89788e170464104808b891e022a381c229044a535408c46fb896608da377c4950f691b8e15f8ee4819302a406446cf862a026418f42938dde370414991d88d93199c5fe89ac8d8f537c5fc46af8af2189c30046658b924db232ec6811019192e24f937506ba4ca2120c243048118ce15c803f056517b6a4a82b88bb72004110436784b60b8c1b3458f816215149ef4547886a1f42292c3b12aad142601f957288f307ac0da92b884e314240fe8525187107d625882cb066609c43f7849703ea06d40f58f6683eb125c3f784b105964ae41c081f4871b12a41c642fb804e0bea235c6290bb5112e0a988328537189c14d440f8cee212a124c2ad049107ee34881fa840b118c102432180e635d2055c54701550c66190831887431284518438d868a2ca21b2d1cb128d0d362358e7e862312047e242eb88960baa11ac0270741083610c901e840b11c411a41f18afa1702080c4970e8e2f8200dc40f0412006c20781010116082c23c897f03fe2772080c2270452115c24781f114de086c00f8a7c8037103c11382250b1e083400d8101159608240458ad108ee124c33a8205069a0c1405d80d515761f74397895312ba48c49038867061e0c440fb838d117d0d361048ad115961b2435d872d0e9228cc4a9930d0ad20eac5634209892e08241b24101869e0804509401b841a0c3436486c3044e005400d81010ee60a3a106c58f0bda0c341a68acb041a261a105c20b0e06007c4f645ed8b1e17b499d808b0e5a00041b245ed892e20721b2c22904560d9429b405980b24d222c7c48f26761cb406c808b0b1e28cc4a9930d0bda0d443ea45ed8ec2263a147c28f229e0c4c919458f933a0d44585434d869a0d3c4cb45378fde3eb223cc22714b2245a207c119149e08044ec408b8d92) (ReplayFast.packedGroup 6 0x352a45cc00111724ae214fc29f23d11fe600f844d0ff121369e3884d06050a3e147892287cb1f243e583e48f9f1f3c30148c18d0636da45fc1b306010f0e37283c2870312b41c048bd887e0ae2402c8050e7a34aa45dc06f275122e63968e70916b1e7c66848b381d630fa41fc09b03d108d611a830087cb0f9441f45118af2144209fc469027e06ca458c443097d22a635b8954914f00640b247cf8afe1f3a44ec2cd01712246a3f95891019223e40087ec911b010401e85c0911301a40368dde84fb09f42ff4883926a0ae2420c30710821d22440d495283a100a026c04d0b8521e6073887890f701049c145d98596123c6f6938a85af1acc16b45538bb2154a43cc0e91b9921ce0f593be909752dc182484381d6330a361c4af091e51741f086c326f24ddc78581868d8712bc1658f0528ba004c3614841860e1ba4180483f9a82007a235c67f08d50d9627786eb06c920ee05a8660906b15e42fe80772921181e1e28606906717a4182476d892e191c2bf88090eda4e6a417c04128fd20a60f58ef68fff010402581e08f0f079c70c81e2819f1e1c067801a8ff30b3c18347f1a78e0a9a3f6c307060a01240d947dd81ce03a46e247db8dda0ad2213c727041f02d42984195832a083c3ed4195841e109a0c9c1950326006a213c427083a2fd23edcc01084637623ead47b1bd21e646f147cd96ee0c023e1c6472a951e1e3c3801a8f4b06cc05c47978836555c2df47938bea028c330425d84ba223a3c3c1b3298d1dfea4a85d926f51dce00c85811a551dbe21e8239012232323a5c18f0e951db63a187b48ea314c436286bd0f9d0b6e10182da87431f041d04417882e476a187c18f1b7d0b6e10c8697172600a459a848f05b6232c38a932085b70864342869700522e4c59082db087e10ec21a93211646400c59242db84321a5c5c98029166a1d4459b82db16461c5458e9305218211842318d8285b72cd459083ab12ce22dc3ac84a90d0a120c9e68b250f8230541b8841107ba0f6c0b8824f061e0b6c2f5c5eb24811d4634b8b930052123c17b8b250bca259498a94cb0ea24cb4597843b0ed74d5c3c88d948ea32c8c0ec8b248e97062c00d47458f3e18f62f287c108225302042c63d01091cd6a0e86008e17188434c4703a83a524237cc49105ed0c5e04386bb10320c5a367c0ab0cc11b363489002889b1d0c39e801e810f08ac043844d03fe33541ad8c5a8a371f04709444d810e113411586bb091e146c46581ff19aa0d7c62146c3a6f20e0a28dc087045607fc28d46638f8238aa2cec7c11a15153e34288828a3731bc1a88cd4810f021c11581ff19ad021e11580870d9a07fc62d93611989037e33c869f0c8502b603481a0810f02b435d8087095e0c5c226822b091e0b2c68888cb01be035c799937704964d1206fc48f2a36151c46584af117a3444165938b060218bc3a282fb1bb603d43c386c30b3902b611580ad01be1d3c2a786cc815b1aec04384af062e1134115848f05963444a8d88bd11960f5c2a3859d0c5a198c28d8f05015a511c04d906e8cc70b2c247938b06021ba407a841b0b89167633186cf24e9153e2ce854f21b10f5e9818f4a810f08ac081810507ae021c88d46cf83fe0a52366c1ff19a91aee11582170d751b0e31684eb0b891aee11581ff19491ac620a849c8cc71e6c3cc8dfc899f124c202431784560c5c0ff8cd28997132c267459f8f82357a1ebc3d718de03ac662459d818603046c0454f8e5e1cc46c043818fe20e02268c13f0035089e1138796828b089c0a24005844e0012267c22711c9133611386b08997089c41744bb844e20a2226c22b097607fc5e644498eb21cbc1a893170efa1134224931c89770844115447990c6239c476930d12b621ec9ba43d781ce03a46e3431f8eb603ac41a4317843208aa18ac4af0ed90a563e08c94845708ac5c88201166108ae14a831510322e6c0528b31095a12bc34881fd170a2dac58b843b087e08ac5bc4315976e19d42458315062e2de4246903726ae10ec5c28461166239dc4b2931529961fec6cb8bac862f2cc49a48953261a21ac7a883d9170a1d5425682f7086a116422d8f1b176a039471b833916d50c5658b81fd16610a5614a8bb2852f35e49b385e4852b080c598422ba0062d0a114c6eb09dd089e11382150436080c33484d1099e27bc4d186851a0e22444b2895d0bca27a41148a1b09164d249968d7913ca1e44501848d184d08a61138203042a268c10d89ef09a2133c68389650bca27a421a84912872277c1d58a14844f089c50684ab044e2c142a78aec844f047c11582290cde182c113428b857e2272114c28b09a2133411586890f7e08a455b86130bba4e4c4b38acd26be2afa114c22b052a08a418a42958d1213442678675052908a611587bf0d1213442668819052e08a45bf811f0c26177448588bb0e262be450a8ab1122213f454f42298452184c30b89ba84531efc34484d1099a17749c98967062e4d7c11489fc862f28540fe89ce862b08ac2668add1436184c1148226845708ac504822b15d60c5c57f429789a2133c3448295844e20b4309896517f227d2113c4d1099a133c3448226845708ac3158609052e0c5414a814b063d0c56115862b0c4e0c5214bc22b0c56189c14b8315938a07f45014297852e19cc1158609099613442cc88fb052a)))) (q (q (ReplayFast.packedGroup 6 0x38146c983731a763fcc1c48e2d19b20dc425287c1084212045808691104e30544b2896705860b0445588b707320e5c1ee83db0f3a01840a2c25502890e261ea805d1cc61be41c3437380ba0f5473183871b2638142408491119622bc6e983731c590e1e1ea8cd907aa07f46154373857e3a443468c1486471ee4aac812884db09b45ef431986460c641a9c5eb24890bc60fe8c9683870bc40e181af20a90bc684881ad23650bae38a8bde84db07f46224223895606043e394551e1905ce04c932e82d7184c1ce410f86aa0bc2085c53512d101764ba805d096a05aa02ec21300b903be169937e818b08bc622405d84020d6423e849f00ba331c9ba896d119a2f4c25c40bd91a20efa02ec201093e017425a82270d020d6423e84b1198e4dd44b688cd097210244b08c85017a4de49bb8823092a043c9cd810b27a102f6100805d179e127c25a8227198e1d5c9ba896d119a11f44b08c8512ca4e5424a84b50fde208c136902711f501761a9847d093a0414266805d12de12543ac8173127e12d4113868106b2208c9cd872d0ef9017624f847d096a04247ee8413013205cc449805d0d1a3f8a02ec759096a104c13f82bf06b211f437080bd12d2226c191822300ba031418c8ddc818b0d6415f8759017a11f42058e2301de1ae41b9838707160bac1c480c50976192a266c35913e6232498684cd02e74c341ac81731e8a388a24ec35917e230140b988c90d610d4e2c58201096a089c23e8c71057e1274642897f11262324136c431092a127c3408359096a208c9cd83530e5a1cec1d48f3d09c20264116826c893b31c423e897f11921272325d0b320ca290c823458b896a258a27ec44b107a25ea26fc41d129d13367a28dc886770cec16688d086eb137493e42578bc2202c8c7422784ae02020a2c145099a089c1ba839884af137c653825709be3994731848b0e5e19c475c888a89bf095c1008cd919b619c426f897f12a50ac625b92a084af095c15884fc8acb032c02f874b011a079a27ecd1b0e2a398a178c22f23c50ac612b821d05e2159465382b11c2a128c24b809910461f04413896512ce22ac45b939309fa39743b78de51ef6120c1b8897b07ba395c0b8867f0c5220247dd81e08acb095c65382571cc636cc254836f1c9d0bc665382f11b6619cc4a88e631ad61ccc04c8d451c2a1f04413896511d22552178cca71ad6398c399869112a2121c178425784ae25d42b2820117d115961008c4508fa192c6634257843a095c4ba8497093e208c100867308fa331c2918f450d1a1d5c2b2896501ca2184474882d203202ec29d81f710c6162c39690af1999095e4ba820118ba0d643998257198d25fe9868f45198d1dbe185876e92fb1d641a7927292f7120c7c04979a0f23884225495590c6393a27ec4fd0bc22552158c2651ede237c21b82b092eb080466c4973a4da12dc94d4971811a006a4b7c4151b4d0ac607d80f90562006a3b7c2cb0edd258620e81f4893b107424e44bb89763592468c15702ba006a3b7c76f11a1257e314951492ab395c4888de492a3031c6b5494f884a340210ec21d0ad90c6e208831a92971e6c24286c692931d641d04947a8be2c6a2eacb0f03fe2efa17dc5d50acd087617d821d11cf0f5405f47f7a57e1464973463f8ce2222a2b7c6731ac1158e121801a88a7097408f428b8eca03cc145435386a6109425c43e18d0e2e821efc2c712c218fa17dc3d505f62f421b7c7590a46252217dc201181d093e11c8439260a1aac3fb9362843b15bc4b188e7091e30ac60e8947095e0b2ca8d84090ce63084291821d185a1cbc2458d35000225644ad88ad11da218c05d81ef271608d41808bfb045a0dbc17d421daa361024615868d0eae114c4b38969116e20e42b180e507c200341278c050f8208741ef4947983a30842918946929303cc76b494798562fc461084a90eb63b5c0798bce92871f04208892906e2307a1d0c9691136259c45b83a091cf30ac60e8beb0e6619cc0638c2110c6239c9868453a38e2f3a195c453065524f633b85c29277017c18248fb857a23ea3e2c7c50a0524a62418c148c7f18347bf42df90320b7a31bc9290c6e18fa498c5ff0c0615fc9b78ee0925f125c4068f2f1e950e9e1d38f4a90eb111c47d84448f8b0b7437e471fa66a1f1438f46fd8e0a525419b427b84f651721e1c84b08d20f0a0bbc6fd02ee21d2496ce0f09f6382a0bac17702ea322a495cc5f06a6311a1a8c35116a9249663983591895248e16888fa923311a422d83be922f08e474048758f8e21d248ac71518690bb611782ec9217122414b49078e66399a481cc5f0e6e3372460c757118123ee258942e91f303e407d801a86df0dbc1cb48c181ca2302250c4a104a2452240ac21504062f0a407c68310291b7634286dd101d23de04a82b491eb153c63248e58e5e1ccc63048e397ba054c5eb427d84fa17f2448c75718d51db6025889086af15e43b6435186a204241ab46e3868a1b8a0bfc06702fd237e165865e846b546c16584af2572123c11a48dd90ca283a1b4c1a306d1138624a808b1011137e3978fbe8997138426f84ca91b70b34167853091b3052c6f148d5807a04a2468c05f2685205625487650dba2052462cba90eb22d9a1a8c3511b6a0d6c6a1435186a20d0c6b643618eb2394216ac52f05a90d5e1b0892506ae) (ReplayFast.packedGroup 6 0x1ee478a41cf810a0a5c4648697062a220c3428145063a073c63a4145989213546194085852e23242488145010a31cc34282bf1252326445792fe810b0514042867f119212441338253087e026461182c30c120b040f442c3919212444578669005d0b060af8a430f162032017c685005e23d2129c1450aee1c5461986690e5105164648491052e50e446582f70812051433483aa828b1a142408a11188e326411783710bca1f0449484a511aa25944b382c105861e7445588b7072e0f6c12981448757232424888cb05ee15dc38a854f186d0a5e1338c8711920a5c34b881b2182245214bc669190e0a5c2bb8935075625aa14bc49111962452042c297010a080c62c408584060a5c1338c4d0f3e18440a9863d010a318231ec267189a232424882f70c7a313a30cc6e11121021604286c88433080c10c45518aa216b62d682e7260d15468ff87d724bd13f6977955903d10a5e101829709fa188465844fd8c320a5a1d5c8ef0cc631fa1cfc31d18810a5e10188c907561a5c40d90c1202219a4133890b090e24fc14b8551045e528c4a9839f261a179464943ab8406232424883ab0cd210d4457943909fa1ca497f44fd98661c6463443ab84ce232433489070756333c64987c109f90eae248879f0e8a32640a983ab0cc632421d5c91b123a4c3445583ab1c3a31944658c36920f12446438941120e31da4a0c685086a50e401782c4920f1f04483493f99a21d1464d490b991232044858c76829f10440a744fd89fa330a483c4fd18fd1e8639b89068e770644997455184ce15443fd873b0f42321a49acc8707560b12296c1ed0a5923562f2937d1f45232608f82030e2624ba462c21b040631e233ec16d03d651d2296c67d0cc214b429a483f918a1d943ab8b6e8dbb10dc5cf45e38bc6254a27ec7570db90e261b8841109f9099e33482670d2e20fc4b14267870a0e2449a88d50406232441f892f04ce10f449f4267925e099c49fc715248d099e066809903d2234413382b8926b2324101883f126a08fc9238715125d24d6101883f0c12086c2a78c8a925f086c6544923899a42249d980e091f7086c65548d58d2e15aa464c941107f0e1441f83890462080c9c487150429224e9b394ca852f30dc14b8c409107206c86041cf8d2e206c66e83f321821d6464d81cf189120fe1c28d110711079604c81e4847f10f41bc82651ede302411f801b01f226aa41ed4cb1945208e1bc8c0911a220560f68922819b0b4407c852d019a02e2407ce1f066d202e25782888f9f1cbc43147c7811e099c03d471fa66a146438f42a5a76e53e214fc29f054a3aca14fc29f210d1ef601f90728f2b3ad41528ffa8f1f1dec14c8cee840b541c10283368f1b38043c0c7790ef64b6a3bec7cf0bfd0816199937926ee1c1410241438596124c0a1476f85a2531a3a3c18123851cee667855118b11ca6342802e8713080c39482c4839f12a41c481ce8e5319a408f87291992188440747298d0a1884017421984322cd2393c09312e11c2e4078cc8842b08545e846e18eca1d64664427d926a09f2358c0f301ce2eaa308c61918b115de310811e86ef1e542bb87bd06ee1e02162c2c50406318a162c8150c221ac4101843b091a0bdc632935708c2122c14b85e518da25940b09315058a0efa308c8150d62080c30886e12b1a3192370c6690a9d1ac6101821b18cd184663a86110c3231bc2358c6c8d0710c40c887cb08061c3430146818d7e3d5a1c1c78d07050956128825486c31d941b0451b8f7e146a20cc4190b99199e341870a8cc71a0c34c464b8f7e198a31ac03b28e117c63d985eb808623522c5c629107d129e2538df88a6b19f433345298c5204ba268c09303ae13421cfc9ad0f42054c1cf437f83120dfa292c4592a3d13360058007034112ee359824685e3012c27940c598ba03146424227801238a202ec05d092e15ac3a3934f09764f840808463044e0ec425f422780ba15ac25d8101059a4d3c3a393e10dda125c06a93531f1e089c0d184cd0a4a131c09480e5020e05ec009800702ca092c21988490b664e3429082f103fa129476b8cc68a4b01742b584bb0202118c24b84be899b01742b584bb02020b34231849701aa1d1c9a993e1269e089c0d18169097e131c094817b0c6a212225dc05d276a15aa25cc0d11451128633088050e51127646d8660890715d448985e085d7079c1d981e0857b06340c4805e844f0174113856b01aa1d1c9a78101060a118c17582bd07620a22175c05d02020b34231874701aa0c149a7849726a6557c9ad84c70a4a38a409442bd80ba089c2b58101057a125c6108c2b17f6120c3468c15180a22bc175447d8d664ddc59d436f89560dba22ac1f907b9104e03a81e688173b341a58948879719fc49743a18822250c1a9439d81320ca2113c05d276a089a002c52900090e2e04c8e74830f1c9c0c34389a61212821b9d08906e50e1e37e93b886e7038404d8d7a84ef11642f84255a42a09dc93c40618402321202ec3d519b20f541c48e2d00ba398c030838704aa1f0469d8d111ba6364c19f84a90d220dcc73c881686e738b469d8dd31cf20e8212ac3d5071238b46c98061070e121c02e8e631a22374c25482bf08760264982846119b21f043c7882712ca25ac22a930f057609541e581fb01e63a4212ace7b110617a438d406187aa)) (q (ReplayFast.packedGroup 6 0x23ee0178bf091eb00bc6ea48ef805e2ee246cc02f1d351896017862491ab00bc6d348d3805e3772466c02f1c5d23260178bae918b00bc66648c3805e3092460c02f19a5087e017821e916b00bc64b48ab805e321244ac02f19b122460178b32910700bc6064879805e398a437c02f16f521860178bfa90bf00bc7034843805e30aa41ec02f185920e60178b5a905b00bc62e4823805e340240ac02f19d920160178c448faf00bc68647c7805e346a3dcc02f1a791e760178d3a8f1700bc5a24773805e3a423b0c02f1c451d160178bba8e5300bc6e9471b805e36ca385c02f1d111b860178e2c8dab00bc6fb46c9805e336a361c02f1cf91ac60178e0503fe02fc5be469986fe05b20c9c0f90326513a342d3790322164a310d3790f61177e109820286130b2c7d59352840700bc7328309040639843158c1103fa32aa101ccab1cce394c71f84fb0612182425587570f7e080a184ce3f0612398430983090bbd080e343881712ce25a49c98839040617722efce671ca61d5c730881d0f7e4b9ca2792ec8acf06cc9a14309805e39943498e3f0612396c40e86a90ace186c31045679c7e0c2472d861b005e399440e86930d52177c71f4309805e0c2473243e592d64c3c4b488390d1e03cc3b284a707ca159a310c02f1cca19e433b95912b42472c182802f1cca19e47258d6f0c42031c87e45df805e399435286771cb619e472584dd25690cee11c849326860ceca9d42e588ae0b9229dc6870aea182c27d85de8a6b00bc80d447b805e31c464b8c850636336a20ac90f05c60b9c86343df8a6a047a1e8c6ad277653ec8e281e085f702640938f6882d723e409440618a461d844b2896912d620b441c930f05f5005e00b8685093e1b5420e8201198a07d466a4017802e00bc02e86c9005e018200bc685002e0d641e880170d0a0d6423d8201093e0b1c44a8967081210949c98c35013205ac64082c502e2077c0a0856907bd05ae1ac847b112a109461a841518ee127c163896727261efc316817318fe05c40b58c7a802f1a1436182d90402127c34483d1058e005c34b8341124a24ac4b2862d013223a46648569197e32dc3e2867324d6148c30984fb213a147429d468587aa1a1434c86b1005e1b241008cd28d9300bc24f8f630402336a358c02f1c091a6634c86c285f71a24253876501e60bea34cc6850d62107440e849f0f7e1a2400b86970c5a047c3098c9d25da4a543cd87d10e3210dc69f46858d0a1a6436182010d911b561008c828d931c4c63d46c38402321a34cc69907aa1ac234cc69907aa00bc02e85690daa0804017849f058e2594344841d00ba18b42b48497199219cc291882d0ae632dc34487bf0c2609cc3c88c9c8d331a6436486990d851b261008cb28d871c4c358c20119a91a66344801707aa1a5e1008cce8d2b15a46a746858402317c3898c528cff19fc6408799191119fe3cd88b48cd31e442ac46678e66327a0fad37512da23340fa46638a9a5682062c02f0189137e01784df1bca108468d46418c8234dc3cd8cfe8c831e643cf8d048c7b1c4c9fa43df98fa320463d849f09ba19ac1ef42238eae088a310ce671ade1ccc72546198f7e12ac64e42dba0be33dc88842158e621cbc6b3408586e21044437402f805e0f5410a402f805e0b6c042459d86c21672308cccf1e8a330a2f2c7c11c4d16766da87571b5d158e2498431102a0e9c1bc953b1812158a2adc55b165d03ae59b80eb18e9158643c856081d703ac0738cca8aef110c05242579762095c5c445618d622dc22adc84318d9153e03481988a6f07bc8c444d582922362267d4fb27760c560398128843703cc29b42038c82157a0a9d31510c2122c51981f70e5a02ecaaf41018dc21864639402f805e047a040c7bf0b3900be042802f0d2e02042478315010a0b2c0808d11279a1a1433486970c42080c2a78699191e31dc48e88fd02a6135464940818d0a00bc33486210ab6153c34c891d262a0204042821b040623ec6459349107a4cb446281610f22133a040c6690d0a1a6448d88f30a9e1fd4042821b04060204645800d118232822adc203125d09ce33f85c30eda16fa017c273010a4f3410186210cd200bc3858c7284e71884334821b040632a43948c6682a7054c13945379c9a390c7088e550a461582139c4dd04e514d638d84b70aad14b671e812889ab0b2c08084af091e232c6f78d11279a19fc1e5872d1002000429b86c3058203e407d829701363e7434a43e589f24c4a1edc0cb0596050c185805f0e96023476e9300875714b429a40178c1a005a1d3c43110450856101821482d71a1c0b5426da71209b21cbc469074d05de3448176843308649fb438381f61f1a162c68910bd050e068814285870b146cd42c1827a0e0a14bc7ef1009099e1f583e4823307ac3b940818d2e0204101821b19564f04042c0850406099c4648c53189a19a462b81190cce318448d930d052e1794627429798be124445781d98e2a30c2042c2030109073e0928e3c810b02141ea8218828b156c02d4085828a021414b88c919ba1a5c40d901103b232620a2c8c9010a1a5c44181cf010a099c34b868510360b04aac88c30f2a05120e7c08511921a5c44188c9039e116c22b808504ce1a5c40d90110582091c9ce937706690b064649011052e451c62481d9186d094e42988d3178e) (q (ReplayFast.packedGroup 6 0x17563ab875919f1171e4238c46894f129c68945c38a1207f41098bc90eb6319a2c6c1fd0426327a29fc53f0a830404103859c8a7f14fc0e381af238114fe94781b1236514ee27281352546486a297c97704e114a62f78f248a13084c0fe8ca8888b11141dd44798e5e11e2265c6eb041505462b486a702a101866548e510d1e06046da8e511952397c339806081c7005c68c8c391a26345467a85230ce6038a253c20118790dbe1b78d1286c336d47288ca906c21a3429180f310e2129a260c67511151276237849c86df345468e8c3906de33d2236ce9309e2215c32e438f802e1f52150cc9f1b5a3914720838f1c1909f60c486fa84b30b3406580b90a5e21020a3c2cb024e04949a983010612051a0bfc1610a5105460fe821d0e2205440ff800482a306040fe821d08da047c2608259040219cc101848b02a218ac2c486931b720d9472c86470c9213740bf827d087a18f213ec30b07c224fc0f3874b0aca0b3405c80f904fa4d0c1508d1c87c302340498127024a1e94393417f886206440f388810bfd054672881811cbe13ec1f086770d420d9472c817f09ba182c0a88431254e05c4a7d81e687c3397c0c08e510a46184c2658e5909ba1e642ba83e10a11132e316913f02c2193c36385c2898319ec488849507264e6c3c8872d1b7208047288e591cbe186c2ba892a84b3132c0c0825904021e8212cc74f03fa087423684cb030213044b98e51040619d424580c70a461a3c12c853f2b061e44478886903ee05042c683c11cb24f1c31693ce899708046b644c1887a120e08f82010c7911b60fe821d0e2224d21f3c1fd04390dde2bc819729064e9c08c85c10d6a13ca162c615237506060c08cbe84af085c0024181830212d41f341819c92060400281ff197d060605f870a82ff385c72f8e59030239440a8c5750d1e148c489853a828f0cdc16b84c081e3080466785750c1a127c34487bf058e259c9c985dd196e13ec66440ed80ba2362002cb3501da00145de40ed81e203b411593ff0922051c8ca8b6e828f4ffc47781fd16362dfc2e38b88800b19d4076822b12960012078c0ed04564ffc00288ef10321b5c5de40ed83fa2c6c47793ff000a1a4c032862b177a3d449a48b8912a612b421a8191025e4c340f3817f104d0196349862b072900169fe80ed172a00140328965262a23bc12f8bbd0d6207f4a658b1b08da2ec2076c0ed17122e54002806512ce4e4c4b2931511de097c5de86b104561f442f08bb103fa4cb458d843b0c5a19a2076c6b1206e2e52032c6b11cee03b2002cb950d62001407888270f761f045c486c103220192078c8ef000a1a4c3c88965262a07f458d862b072a4cb45de40eda06e2e22002c79111de08ac002881917f215045de400584561efc3c884ab0d221ac439c8b892a2617545de87ab1762095c16289052726242447e896706ee205c032860d0aea1ac439c8b890d22265458a84af0cde2dbc99e84830b2e0e3c07680f10ec61d7c0a88147099600122eacb890a8239da1c9c67b0725171e1c78ba88b5b017440d451da57e00b43fb851d09c653ec85b4577a4e615dc485897d17e515de1a283590e35154e3bd92cc87170e2c0f444bb9fb2145c28f92528827178c99c436b8ef649ca1b4c6f10aed07ce2fb87510cc107268e58832834f15a410e417f8f7600f41bf93d482ab363438a8cea825b387c20994b48227210c41e831d10c103fe0ff88b481af07fc41640d383fe2012039c59522a22142038c8e518aa1cc4660406f920632fa02bc05702aa07ac22e88f901f6044c01b88af0086034c7768f250439015e4a7845d095e12fc000872d02aa11bc22e80ff11724ae4181817f06d600cc037807100e6015c1d789491e4a175202bd2b901ae0004396846f08ba0c0c0f5865b061a106c12581651292171c368805706d2238a02bc0011e563cb4751877b034e015a07fc1ed01fe0554000872d00e2019c9b9812d0052216c317800112722d1c59c8731169105560aa8951087e098a0aac46f095e047c0f9943b023e05544a8843f08ba10d421d846f0caa193425d841b0aa6001c07d81c90d52250c18b8e7300020c04309862f0b5a2ce20e4c00708ba18ac31694a109ea3a4c10587d30c82021c8158ff709f607222a9c951023e12ec0f581ed0036011c01b44bb94e207740d341f392a210fc22e843503d607b425780710b92006c01b84c5008e1a9c538415592a210fc21a81eb03da055403885c9003600dc01981f3008e215442e415592a210fc21a843b11ae18ac0ee815512aa154c03984bb273d25560aa841b034d235e4a8843f08760c8453888d7083605524a8c4af08ba12fa4a7c0fb024600da4a4c9391d560a34757494383d6195432d81ed00361d2c03985fe9283446c0fc91aa88f7017436483850cea11ea3e3c6d5115603cc16142418f8e20541ac879c846f124c23a823704820344486493f81a235c249ac895040221e2363c7910d8d24be38f811e809f017c00d83050412013a486c4591d1513460e884d084f3023404c8278919f541c15c46258a32233c486862481bb19ac06e492b8a4619ac26e80dc8d63321c10086b11bcd00be0178f8e80bb00bc02e421d805e08722dbc02f0b6d098e0178262925300bc6ff4925805e2f3a48ec02f17d5246e0178b86921f00bc5b6490b805e3522483c02f18e1) (ReplayFast.packedGroup 6 0x12bc19983391e0a04a413482310d3e02543b48165026e349a129c15902be23e480c8f0483b312bc5cd801d00864224070801901f2301c782823102ca10fc316809903ce4ddc9bc89230f62178a087c01d095e37bc05284c508b6043c21f856903b2094c0ac815f11f23c14844852c84a712bc05284c5021e15a40ec86f103ae116c41591c50292114a0ecc0a5095e1314087856908b610fc00e82531e12074407d814908a607642c484cd08fa13ca129c0a5095e1314087856908b610fc00e81cf03c218ac31687c5023e09740ecc47d09dd043e00e84af06d2131422d80a5021e0ab40928332821f12bc262845b003a0da465c8149021e114a0a4d3b7277103360a480cc832705240fe8c4c821f15a40c9801d095e043c262845b08b213cc2788589033638ec47c93770671064e00e84af06d20254023810f290615a410e8def17361d3c05f81290de2214c47b83d3292a047c2878517035a06e48a9410f803a12bc1b48193021d070617885be832700742578369098a32e437881690b12116c5cd86810b7a4e7c0ec833926ee1882087c6f102d2162433b84c508be117422d80a5032615a408786a90f8a565c0e081d9824a114a0e0c33306720ab42c781288327193c00e84af0de205a42c487d10cee37bc5cd869b017e16fc2b494630096087427993770f1a016c08f81fd0c2a0a5202dc05b03fa01c20b1c1ad2089043e0b485b121bd014635b942c803b007402880be818b05a44274051803a15a4257801d02c612fc22d84592a36043c0288b9b018a1eec81b8193043a070438a8c490c7a33c4413896511d215ba0c9c423034612bc25f84592a361d3c0a481fd1982318403880c7247e45fc8728355008631243d9873e82c7043c257801d173610cc21a821d0e2a0c9a087c01d0ad2043a077c33301de0cda087c4af018a043c1328433115e533422d865f196a18cc0c9410f818a12bc0b1848f0596546c31783ef02de0cd4087937704cd058e06287bb00a2058c413935f03b1058e2428965262a26d4188871519cd043e25783350702164a028d037021e01442198c350e2a1ac2087c051086a00740fe81a680a300742578b9b018a1eec81b951b097e116423b845b0d62014408781c102c6355c4138965262a26d434a41638d621eec413942702c5070639f86851969058e35887151a09014681b801d0d6212bca8d8b9b018a1eec028810f9912313499c8953261a4d7c63f4051a06e0074358951b095e2e6c06287bb03fa2ffc0e08be4803b0074129810e803b0c8c08780c50f76007440a879d091619d439887fd00a2201200ec10f00ba40dc40d9011003a058a191c5ad1ed507060289338821f017408787b90866099406287bb115e533422d81710cbe0394a1986c8821f017438c86c2818b0c8c02e810f0d92031421a81c0864f07f46244323818a10d40d381fd018a10cc18ec473023d0bb608f86230f1909b6311811e829719ec02e410f818a043c81b843508661fd440d825304da052c00ec1fd0982007444a42538fea3e7a0b1c86110860c7448e401d863a00720a5c21d10c2210c48e8253228d043e0b1810f206e1fd40628753086a05a4176814b0292465a0a5c7f50ea6465c066c14b01990bb60b190370fea07f433f4163821e40dc0628435043a15a43fa875302d224a443086051185043e47387f5103503360fe8c80818b0334a1c845b1a06039425884590802124408780c502c507060fe883c82c705c466e81fb261e25ac5fc8e990322462a062c10f017e0334a1c845b096211642008d0301ca058c23b951b038240dc0b8879b2692254c4ac886b115a07ec40280c5105a108470e83990292113c4928f6303222302087c163019a50e422d8d0301ca12c422c840102e2124423b951b038240dc191810f1ebe07ea087c10f03b330fc18e8c56821f1d5c0ec8805105a0d540878731178e499a0ecc1d90e624ce423c895312b64c3444b937508a20bb42b48c3c86470c8c3ab8131189231841aa842124810c8e38a8d3282c70334a1c845b1a0603942588459080205c424890370d62058c64481311bf5058e81b86b1019a070448a90370d620334a1c845b1a0603942588459080205c4a8d81631aa204c609891c682c740dc35880cd2872116c68180e50962116499c895310d64c3478d4113882a3c62066c4b1206e50e422c8491091e0ffc200826506620c8c19380cd0ad2058c2f8826d003a044c260822f083e05248af44c183fa22aa0b1c16306fe1c9c09443278eaa50e422c84770922123c2b5832709620ffc13284c10c7b18f431f93d31a5918fe398872f19cd18f60c08cef0e6e34fa260c4b107fe099426081811a7e18fc62344c189620ffc132863d19e21304618463d89620ffc132863d189230f423c8c3e8c7b0f644b288e9262a28cc2b7cd2d0ade34ca31cc639053a0a8c8f04639a47e0a648f6462f896238c22f1c5e30c7118960dc81ad22b117be82481a520ad178e207804b1b79143e8588775216d09d613a91810a32462213ac5130bc5071e27791cb04e906f6876850f21ed06ee0e381bb037a49f42879286838f071c8c485e38a1e460a0e3c1c70a2645ea2eec6a10bcd1646313829b07ee377a2bbc5910c4908963a082248787208401781050aed090e24984b904860f0c18044798cea031c23c42ed86aa0bb22e3c5c71a61))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce2ca81af00e5055632886a8828b07f46524053828a014c42c41498bd24a420a3c4f31d8213c20a2c4f90a26216209ec2d90e620d6c5b140298212035c014805980b203fe838810a80b3017440d80ff0216123c1f9805d232a029421d80590586241c46a8f5111e90166052843b00ba123c1f9813d00b2233209ec48f098a1264052843b232a017486083f3027a1b2442f86cd0f7104f68608145115619d409e41459ea211ea0a1cded05c904f63e0831b1cee208c36a87c712ce25a41288765116e226c195841680b3234c02c876081ff123c1f990c1232a034c29a834901fe1f0412a410b972600a40a1874500ae1244085890f11961c543c5410b91222e4c0a18745005204f402b81450b6e209c4b388b70d22124448d84a3061a102c3ac878b087e12fc2308463021620e46c183a110dd042e3ac830d090e0afc1a286b902160f241a94145a18212440a2891b08161e2a0a2d195121d050e2458675027a246c0148b9311223d3473b886f12ca123421d931529961fec3b588c8827b00a45c98891086a12b481b84bf10de11642488745095a10d49a489530dae4c34115882703224a62085c4a90216205a09cc6710f9e231c23f410f8c560782079c16f046d033605b847480af015c066821881db12d400b40cd81da03cc06686e1112a24d421d8f510d6103ce49a80f310161ca2079c10f112a03cc3b9410f861a00bc0878219061a041402e813910f22084158413980ba35da087c10f112a0c3406686e107b225a44b5889b261e0c940fd8105079a4902087c30d005d0336066893501f712b414440cd926a10d402bc84303fa2252007c00f00ae007425780cd011a12bc234845b05a212fc393858109a1033604c81ce80af043c353805b00ae05a410e800f003a03ec3e2811f0272003c02b813d00b605a407d811f024a033209ec01d095e3b54047845b116103362578131019a006a09cc0950082110c0dd413185a2301c05c833326ee4de40c340cd8f8a087400584f1019a09d207dc10f005a003c00e86930d4a049407289311d2e01a400c81eb0279039637e850680af043c3538d11091a08c42578b9b021e003c02d801d0d4a1a7c0e78125005a11a423782d305a214c43308057002601a4036806b12620cdc9bc858480af028400594830f7a480c3c293b90efa1612007c0d500b6043c2578b9b003a04a42b486a5017e1a9c34f805701f203ec3a7800f026204e4688821d01ca53b417640e5843a00b409e80e5109104f60cd819703e64e3a09cc02d088604f40f081430272227c49741398e9e047c38f84bb09de05149bb81390f1905163a9874f0aa20d54320863d259e42b20a1c79307a104f63a9874f25de20ac08f871f29da17243c6813909ae190431e851f215904e630d8154826312bc79484bf018a116c0f4814901cb20ac497400f805a1d3c07282310ea604e406281e903ce05c400784cd03e6051401a807103f604c4436930f262a25ac41393490bc90316062821c827308c425784bd087e08740b488490336065c9d48f0b023103562578b9b091e0b2ca8d814301aa0c04154856906120cd206ac02d095e00745cd810f091e050c118951b087e016c0b480d5027a05ac35b872d000208741658475058243a40098139040a1cb4000810f10921a7435186ce827b546c0a1843f01aa0874068805b046205a4165848f021e0074257830310ca0abc15483350666109c02b80fb11f211d49d4813d028d05ae10e872d0e9200043f986d30e463c2c45d81210582051e38e884882870b2c00e84af005a050c6888147038238f20a3c10f005a050c68884af003a0b2c23e951b091e016c0a3805701f61dfc23a82c10d4e05ac0f0813907ee187c0d0416b90e603d4abc8300828f0b2c7828f09238a1a9c0f04143895e0074165847d2a36016c5cd84431836050c11a816711f203541198e3d1e120874a5e8f2511b9016e08786a700b6546c165848f0cee12bc5cd801d028e1a4c2bc8569109a17042df83b30d02535c1eb86af106a10fc9d3414780b60b2c257816b028d08160b7951b0596123c13d84290679051e08f805b0596123c2578b9b003a15a40a3884d0e3d070604981210bb105ae152820480b7070416882d308e211bc33b810f003a15a4353869f0a6219842be857900b61c9c0b584cd02be07820b5c0e102d5016e2b4821d00b6047c0fe847280b719dc0e0846f021e1a7c23882d305a215a429886610af200740cd821d0f8a1f442be84af17361d3c35380bf04620e0c00d809500b621242dd90170086099a0e0c677021e12bc5cd801d038215a4353869f005a094c10e831104620c8c4248ed5024a02540a4833306720ab49bb84f3064f06ec08f43238cee066c6de83770d02535c41a4311843a073c424819b1e1203ec1bb4253821e00b434f86a7003a12bc68881d9039e07840f48f09097a015c07d8475029204e42c881a083b310fc1da41c18ad212bc0ec81c101f63b5409441c1895e043c00e81c108fa1a9c0e7814905e224ba0e0c1d9095e007412993a7043a2e6c087874f038202540258049017e1a9c34f81491bbe1f4402d826784ce15440e281b10a1a047a133c7bf0b3d0706118867703b212bc00e825304ce03e401b810f173623e409b86a70d3e00b433085310d8a1ad43d881c0852b0f4c9bb824d0565099e01b810f003a) (ReplayFast.packedGroup 6 0x3143b6892e82df23e419b40c583d2213c10e4073815e013c02e85690296125c3f786a70d364e6c404872d0e7a000405586610b5e4f94a118585026e077c039821c815f013c02e85690296125c3f78693015e1a9c315862727360874396873d0002046405585dd052601ca057c05d0d26013c2b4814b092e1fbc057857904e612743d5884d125e17b412e8f4a815f052c02e84970ad2071c349811f0fde02bc00c80131052028c38f40af80ba1a4c0a586a9009e125c3f780c503d2079c05782cf031e1d2c2b2816f107604a2062c04f00ba15a424b821d018a213c0b380d1009212e440087cc815f01740a584970ad2071c027811f04aa079a027c05d023e15a40a584970fde013c40688090e5a1cf434f86a7000202ac33080af038e06140d8857f089a099c152825503c10a9608f82cf02da0ebc38f850105a1099e3538569030a06c410e826705270b3c0b34267823e212412ac5f50e3d06c6917826e830b04dc09d8260815f017424b814b009e202434f880d0e5a00043f785690e7a02ac33086a70e86008c2f1857d0af61134057884d0b8a061413383010246017c0d888750dfa0952133c3af202d06c60688165074612cc217852e830b213408f8161002e24bc3e280f38e260182057c14b092e013c406805d101215a43a185e3059602bc17a8129099e03cc133947e81e71a9c497404f8046017408f85690296125c079804f054a06143d582a90d261a7c9cd81b1059602bc17a8129099e099c129851483631a7c349811f0ad221342e082cf03620a4a167c04904ce17aa149c6930ad2213434f86550ca2059400b892f292a133c3e282fd00c20ad414942a9809e0a940c287ab01e601742b4814b092e1fbc24e884d0b820aa4396873d1002000489f86610a62002445342a9809e052c07982a5030a01742b484970fde127442685c10f56008c08f83cb060e032c068871f0552140c9dd86ad0f8a0b24a8e86bd002614c40b2866102e6005c28d859d20450aa615486bd0a02046400d42a9a772004c41a81650e76535a152c05d0ad2052c24b87ef0e861bb49cd83030d3e12720c2c14b00ba125c2b481c701e60614349826f05e60ecc152892e84df047c281871e830b052c02e8569009e03cc3f7849d030a1984354805d0ad2125c40083070606032c1d885490a61061602e856902961fbc24e8497038e047c232816f00021cb476882f30f6a29c42818783266d013e02e85690fde193c32b865b009e16e4114404f809e03cc497404f809e01740a5849704de1e1407980230ad21fbca4a82a90f6a15243ed8184855315e42d582a58d5a09860f0816a830b52543c2865b0c9e110422383971e96118c13081850d5a16ac0f042618cb6195c2fc85f5080d013e02e814b092e09bc3c2865b0c9e03cc08f85690fde1eac1b283a507660ec43d4830308c60b3416782610e3e06142808119009d09be32780f300ba052c12ec8010d510716082859d0a364b92079c05d023e15a40a584970fde1a9c34d8a7327361cb439e8743000202ac2d793e501e61ed422682cb07620c0409186fd04b902ae0558531016a04a2079c14b092e0174353939b0e5a00043a185690d36008c3f7810501e6236c24e80af0b5e4f94a11812929920a942c2862b043a071431290b6838b170c10e40f38296125c02e86a727361cb400087430e7a15a4539869b00461fbc079862b02320714068812301560bf402f89270cc24f942ee8f4900f60d5c22683e304de0e9422241c58296125c02e86a727361cb4000873d0d3615a43f7830102520ec41ab820f0cc103ce08f80f3099e0972079c72d0002032c05586610b5e4f9431885850f6a004c21884b301e5008e02e85690296125c05f80d51032216c12f828917361d0c2318465109a0b4c01180d101560bf40e28065087e10ec149869b0c5a2092149c11f0e3e541c15482930ba90aa608f871f020a14720e2cb9b095a119412f8819023e087415486a90d26066c42483b302ca06c600993bb0a2906b60d681c5036241520d6d1c1035a429a154c25f1032047c3f7869b0b5e18c47a4825c8047125c02e825f05122e6c23182d3095a216c39e80d5020a20642b4830102520ec415282272aae10fc154821d02ca3bb4424869b0046189c1ab82f31ee6181a011c7d1099e18c4387802285a7049c263830085a3017c45f42c585e64ee214bc297060d0b0e0b49359093a4d0a160d2b90296125c3f780190afa1282158c7a313fd0a9600c8013020d0a2602e8819014909ee082853e84cf03449e4822684ab237c0cd838284a751fc26584f284a3017407f4245829619ec07f42378cae160444e801a807300fc036941d29f61a4c3538039092608e404f80a10ad20c2c00d83e10366096432b8307081a20042ac40398a0e1acc01f824b055e1afca7d869300da507495c8245007208dc35986bf0f6e156201cc6770af21abc01c85c0848b009c9e385e90a863c0211bc497007e092c11b88010f6a0c1c3578511026606ca11bc2af0ab108d62ab811e846713ec08f42198f7e08aa102c24503f6432c17190f883f70b8417391fa83e7085c28d41cf823e09749e3829e8383137408f41bb8d1618620bac11f1b3e384c496819b0f8a05d416241978af234a20c3c197030e4bf20cbc7d90fca4bb20c3c7df25d506169dd8011002606120b5c8490439)) (q (ReplayFast.packedGroup 6 0x3541738ca281cf310418080e719450c06667903705f7102c64940e7896a039c00682e7896a039c6678cd1118a15a465d847f12a64c3430842e38ad232ea16cc00d1039074631580ec80e719dc40c849100e5034e1ea80d305620744032843b086a1ac44bb8c471a1e3d4469f41d18562074421a81dd0a8e0b6216fc3950ad2021a16cc3d512ee34e4129831d07aa25dc3a38d0e85a71f0c6dc42cf9b7209ee32387c3283a0d8a073c27b01ce2cba13dc1ff04f50b36a0d90ec8587010427882c18cee10aa158c48306390abe931807f24b50aa64bb82a587aa34720aac64902a90a8647c81b484af25dc1ea82571a390a5e078829383fe0c72145c217194109ee10b8ca284eb492c03f924884e72d845b38b6917da2dc20a1c46308ae050a069c0d3086a25dc1d440d392ee0ea413980d3021509ce02e87b90cea10ec41187d71e9a201208fc717023d099e28c811e84bb186c08f42558c2a047a129c613023d08de305811e827f1a3c09f40e98c5203a210dc6250bdd07d6099853a83bf11c424e41c9887a0cea0e3c49f03e906f61228b06805300a41064195ab420722090c1210c6905d612284e081b7091406d4171872609420b4c2df00b905461229368829703442b2413f89520a2a09ac4bb023d03ae2b080ea82570d741ac834f19bd046668e872f1a2503ce9cd86ef100d03c61ea800481d315e441a949103160eaa073c201171d03960ff8ca8815f4d5c2468161087611841c540a78aba17442e791ac811f469c2ae85d324b501c603888b3186501c607380e919f101be038806e80c74f1c98f8dbb0b4e1eb4279888d2655013e91c81152241008e0fe8b26801b125c3f7805d029615a4011804f024e049400694fb00da039428386930d7a046403186a900720c14486830110020b3424e81b300621c9c2fa87bd088e09ec10e406380ba013c00685070d661afca7d806d024e4ae42b4814b092e1fbc35384e30c56189c40488db0f6a391c9a180a0801b125c02e8569009e047c0a587ef001a1a9c34d939b10121d0c12980990c5a018c239811f0e260542031c08d01260bec3da849d0b0606ca018c095011e006a006c04f01e6125c011803100a60034047852e801b125c02780f30062014c0b8832f007a049c050800d2546159a006c05d0ad2125c02780f30062014c10e814b015e0ac409392b90046047c3f78f59003215f413987a70ff21af429886610d3e003416581050b861fda006c05d0062013c24b80f300a63d642be81270ad209cc10e8171065e0494011811f06020b4c0be827b061a00343e881950426188c8d8817480a700f4093808d02c205643f681b305f500c6079804f02e20cbc02e84970ad202bc09281270046047c0a580530ca21a7c44e939b101203c404c808d03ae0f8446892e9025604d417d801708c60b2c2ce8063020a0ff4150813f09ba4a04878924f2266489c95591f70062029a078c49702960174029869f101203cc0278171065e15a40938023043a05a41d983b9279209ea029c04f01e600f402e814b0d5206f40b3805d009e052c354817101e606f40ef8801092e15a405781250046047c04c81d700a608dc0e3800d043609541a3835d01e2374211bc05d009e15a40928023023e071c006836f0e2e01820e3c7d10ab106f60278127257201742b4814b092e1fbc00c8137094105c602780f3007a0494093805d0ad2052c3f7869302e206f479d82c3014106f601e808d039608dc2ff417180ba013c0a586930d52125c2b480af024e222420782c1111d03ce02e804f0ad2049c011811f02e20874079862304ce04142ce90ff03de4632079c25d00ba013c0a580f30d26071c24b8569015e0494093811f0fde099c0de80530436025404782af046e1274180426782e20174027814b01e61a4c09281270ad2125c3f7826684bb01742b48171009e052c0798693092e049409387ef04ba099e006935312623a5c39e811884bb017402781050ad205c410e811f0c3a125c05780230b86163426e92b0837b01742b48171043a013c24b80af064d05c602e804f029603cc34981c7092e15a40578125024e008c08f87ef0132024c046823700a612742fe85ff060e29dc9d6817103a20cdc0de821b04aa0d1c1ae8a7484ab129c30d84b706e9086e10d82011881086e1a3835d1b9d06f61b781bd03020d2c6d641bd8e260d8209fcdb11946086c72640f384a6013c02e814b01e61aa432883e1092e2024327813f031215a40578127023e06f413a413f811a024c0f1813f05a5094e02e856904a60872079c0f3009e01a402e869f024e4ae42b4814b092e1fbc12e854f0306006409d8255052d0976027806900ba1a7c09385690296125c3f7809304aa0c1c40080690126074412a82fb080a4bdc1df4255893a04ec0d940f380ba013c24b8569015e049c011811f04a6087412a830506022004165907b002e03ca12ac11f04ea078c0a584c7101a0e7420281bd8e261f4408f864b03de06f428c90f484a7008c1ea850883bf013c09392b900ba15a40a584970fde082c18388db173a12720e3c05d009e125c2b480af024e008c0a580730b8a17040f885111002195c1f09353060a08742a78105098e14fa057c04104a501ce9cd86a90db654ba027c073015e013c01181c7119e5254356906d03ce09c20e3c14b092e01742b4804f00e6) (q (ReplayFast.packedGroup 6 0x118c22d8e7503963b6a18dc6ad125d0bee6528ca905f6319c344887e86330824400946686230c4403f828321490c4684f81a925850c3e85892d31aa64aea042ce5f1952394470b8db5010a1ac20e2c7d10b3a146c0e290b51afe4b52184c309214a099c84b430993b606a495743018e621cbc6be42fb98a2199c65440cd819a1982171c08301360b0a163c20100dd08561dc855883931ad427485308373080c10a81c91ad9058e0b181b9034a414a0b1c16322ad072639887a10301008e0e48679041a087410982c7039219e4106821d206e512401142c783921a8415cc1c90cee19e415c84ef2b42020c98f86b302520f1413542b9839219e4106821d206e09142ef858d04da1a942849265256a1cbc3bc884525c24b9c49092ca84f707f4073420d839218ac0c8843104f6079a0e4c1c9021640dc106426b8c8a191c16341c985f61ce44b18057048a0b8c13182fb0e720c2c11f8099057209ac1e1805f03910bee122881a85c710b42188962858f51342fe42ab908a495214ac3fb0ab10a2e4a381a700ad09d613a884504ce494a117c457299d04761aa822f0355046e133909a8203099c84c40fd81fa44bc422913681fb01fc133912c80cf034c01d8ce480b30a4c013c43f0236045402c810901fa238408193eb004e557c2a58216809f07fc0804027823a03f4033802900b210fc0528bef05720244470810902064fac33c823d004e1a7cac385450cc20454027912f108a44dc379912a809f099c3f5804e842f42ec13390bc83e707cc876884521ed07ce03f826721d503f621f811d0c6603f425782311196116c19a8295066503f621f811d057202443198067004e00a4052881917de045402c810903e6078c07e810322561f442fb8efb0d26062c1d582c081fb156489287d10bee1a7c352883b01f907ce21f8067022a01640848a4302064492090c8a90ab1047621f80590052019c15581e700ea07a409981a10092009c084811d11c208e4a30812102d9047621f805900ce0aac0f3807503d20124521855911525184118824c80cf00a421f80a51032046c02c810905760acc04b802d03e608c4465826908b6085c3e888a929ae047427a82c70516019c880826721e50a2e08a8d0329c60a2a10bc02903e610fc60182b300b2085c2ac42c783fe19fa145d13b108a44d208ec8e1087e2fbc08e8dbc842f08c421f80a510321d4c10b94950535085e21f80a5103208c43a98677042e1ec4375828b03c607c40d0428b805a16ac1454217821210fc052881904621d4c016857b042e0a2e0ac93eb0d3e0eaa10bc8cb08b610fc0f181a128164de468141f3805210fc05288191bd63bc40f992030d024d5c24681611a8d07ce21f80590ab10776901855882431a4c074856c823b057c33b84af0d260c3c2bc866101364f7405a813081af36f499f893c8053015c1ad802880b304740ee805901ae0d6c02b40678076019c0908cf711c251920eec293023a10fc17140e5842e039208ec1dd041a18ac14586a7023a042435d81f305ba08cc851428b822a0474353903c849f02c412741dd858e04245c981dd021218ac35d828b1ab20454353913c851708cc0f9c1ff0515077601681d303ba0244316862b1c660424350869b02364ef49c39443281619842c287890f0a1b740f98f0722110afe15f8e4c85df10f406942e79a3a1d5c68a42e38d4e0292163c21703fe03941af8c38857f0704720424f8a8a14c20d5c1ab23be093c0d4905a849f06ac8ef824f00fe47720fbc04103ed093e28381ab23be1c243ef91e683ef13cc359850683b30f5402b41ab835647a40e3c5ad0ae106ae35391e8827b224c16340c3906a4ee2060c0c118b2093c651813d19a2030c667413d849e328c0608c59038e123c4578c93199e07645e5843f11964d6c63684610cea3b3418d89651902245c0a940c181ce2cbc060813d19a2333c18f8cc2827b093c65188c510b61cb440c849101ce2cbc0608343038e3e1466781ab192503061278ca3118a31b425780c117363342060cccf0e62039c597835b09121fd41278ca318da12bc0e3867526720304108895b12ba2f2c44b886726ae10fc17781f7190219fc1c8813c849f039c10b8b2e83b3039c1088b2e8187039c59788c510b62064264872d1bde32ec63680c30c6d071e15f8cce83573cdc66140e7999e039c640824f18b20b8c668839f01ce32041738c9306e2129466782e319a2093c62c8731038e328c240867f171610443e088ad116e20dc1ee839b0b9a06ac0a0860903b22f2a173cccf05c633441278c590e62071c65180e7003a31b43ac83450cfe1d4c9378fb324d10b8e667824f18b2071c651816918da0d140828101118a206493941c781ce320420e824f18b2071c667424f999e093c15fc7151881093e462800d05ce328c06a8c6d091e334433a80e7190222bc18d8c9281cf333c07382e319a20bec651848d260a10e445782310932324c63687c11d9a25944b4931511360afc62c8675049d0afe3ac8489057e0d1418c86e285f70b9c171c0e7118a0bec1718ca285f720643ae42e3918a0b8c0068c590612333a073cc41199e23141808ca301ce33440b4881918da1ce417d40e78602328c0738c591882333c1c68c6d003a324c2098cc28613126c6614301999e039c62c8c41084a071e0e38cc281cf231400680e718da) (ReplayFast.packedGroup 6 0x94407f83f3017251b474a85c1036e24bc36582b300a6090205cc0ff03ca098a014c629021600a40bf946d04e902a60c886291102079a053c589014e10c409e8752814f029c31594b8814f18ac0c882ce8047008c6dc8191061618ac3498431110217fc32b8659025e057405386030f921a0c05480990ada02e4ac6881c817308940a840a986f24f9c0ed881d02a211340de40a788620de4604873f0ac6006c735809d0171022e0c8862b0d2610c444085ff0cb6195c30182cf02ba1a0c18583b7295a0e9c2188881020a022c1fc83f500d609e40d984bf014d022e75481db08c62074395808a814f0d4413a4055800a005600a8055091626d44a9930d0e5e19cc08580a7107e12bc5968bf9104e39dc0fe822b0f762e0c10e8693086a0dfc3158191025e079c01e93d4814f222c5964055891626d44ad88ed12a623cc39786730a461d5c3468e6d108a157a00acb2b0d2202a45d3814f17024c6c4b29315265a532c3c88ba500aa2dd400a8b8d1656042c0fe821d0876058431680a70b89053e02a8b75002a40dc5c640a980aa2dd400a8b8d021620640548739170102a602a8b75002a2e34085881912222e9459587c1104e259c9c985e1045601941f34055965601541008b8c80ab015410e81fd16550156595810b00aa08ac36b8ba716fe2e041b884111746088c0024055821601545d28b2b00ca2e9c7a8817717010156085805517022dfc5d38485086a35e44ac88ff12a64c342568587070a2cac225822b0c56064409781e7104e00f43dd869880ab2cac02a8e8d174d01560858065071208aa015c62d214600ac4ed92ad0cc6053c08b90fa8057428c015805513b64ab202ac0a50ad21a84316862b14e614e4054838f25b100ae92e81090c5a428c0d181d5237e01544ed92ad041217a496991fd053e00aa0a7c663041217a48fe90fb25a60ba418280731a4104f633d8db880e701cc115814f16be04f42488b530215053e039822b029e2d6458f81bb169e12ac348866d0492254c98688130f76097c36081fd03222c4212fc10b16b22c7c0dd8b4f09561a44336824912a64c3440987bb027a07f4588862b032210d41bf878684934e1481b8b4c8377224c73b414f80e608ac58f810b029e2d3c6c281778c4e1a4c0c8843520c6523ca48414f8d224c6c4b29315027a4d240fe8b4d26ae2c4209ec10b0d2611942338499095e12b45a58b1f169e1a443e0813d1032204c5af8965262a532c5ac86770c4e15e4330852107ca2d5a09ec10b0b122d6412e8b1f095e2d2c0028e3712ca4c5409e94cb16bd04f658f84af169638dc4b38837095a2d3c085825f00ca1e4420c8b1080e72f545a8814f169a01cc5ac85750c1a04f439c8177169e12bc5a58b1f0bc24e4c4b38ecd000904f6085881916be04f42558b1e82ef053c5a68739162a2d3c0bb8b1080e72f545a8814f169a2c7c5fc8965262a3614085843b0c5a05840f181e900e601a45af932d0f22136406b414f829e2d7c36b8b1e829f06ec588810b16fe2d3c0a78b1e8377108c30b824903762c7a124c10b0f221e6c12f8b5e83f718ac167413f8a460cfc09f41f5967e2cf47a88b4883a71bb4a374125824a203a0e7d285108a4a2a0d7d25d108a49420bec2cb0efe0cca0aac1cf292a1e52064d24b0c76494a053c48d02164f1c053815501920dec0fa83ba82ab19dc2da85a10b664b7a064c0a9091a50ac1dd83c108c20df437584c310321eba054c62d263d029e9e380a70152139402584f7206e0482054c3c110f60312053d037014e139409082f0814f042c9e383c1018a169c16140a18d4e0d0a047c0a7011d000e0019511024a0d0c05080a90192211489c40c9aa220aac0aa81d300d2049c0648429108a228487c877123f5032609281d32a22211496986a701910556422922a81930414117943912c502a61a181d300d2049c0928109249a44c487792a9244a02a437a828d062622844a68887278a24dc8fa842924fe12dc95d86a703fa23eca6888828143000ca88834303a6049c09281090e0e05f4050863902aa493489890ef23ea1b6417080c90a661d9c95d415582fa1c1c05086392a22049c084884524aa43e48fd81fb251224dc25b887d11460f541b640a1855a569a001d511024e04940508707000621140aa4003824a049c926913121de46e40fc800302fa47d418281ef05c246145e08249035e49fa001d24d0212068c04c80d304f2387c001927e82ab042489c9255237a07e40aa81a30132034c13c8e1f2512000e18683c7096e000a0aad0f924aa05f418291fb03f60a645e08c31035e0ab494440a1824e04940aa8109108a44e492a90f9245646f405486f701410556084924d226243bc95491b9244a02a438080a183f255aa01cc5070d6653ec093806d007e0be412580a100720c2c315815507c10d0e1a1826700fe4aa21a1d2af108a4b0a19ed2bf25ae354c85b41b7a4a249740db9264867707f4037425ba1724b046a992d8805700ac273825a865f54ac1978570838f1a9c0e343398d4a190a197c05d0d4e54aa195c43d01d9084e34b8e58828b084c0a2430186023a0c3998d8a864f0bc42dd86b3039200449dc43259a3a081c6234323840228cc101431f925e51fc188421f843e35a4671831d84a6418210fc9771a3a1ccc689400383f2000c43b821e817310c41bc80b9036a)))) (q (q (ReplayFast.packedGroup 6 0x3b40da878d0b3a01fc2a940398ef60d0a00ec09901a6024c04681b7003a02bc04e8127292a141c1c380390d66046c365830509e602f406d810b8256338c1a28cf481b75444283811b0f1a031e133810a817b0c142e38d1d19f633bc10b8341113102be04c80d304be00740db8093011a027409381f72776141ca0e80390d7e1acc08d830503ba097c12080af0f6100760db808d01b6049c01b80bd037a094406380bf037600743c6874f1a52195c16140c7812606dc05e810f024e026406d80d3018e050c91e80ed04ea1b6c9e383050356154414e8ce2818f036c04c80d30226076425b80c683b308bc36d877b2519031e0db812701b6026406386db278e0c142a88204818f044c05e81b7024e023401b809903e6031c102800d04060a8c6898d1518721cbc33885230d1e07641a140c786aa031c68942058546338a089c093036e02f408781bd01b6026410281270132034c11786db278e018c089830501da35b2102c4b70546347205ec12701b606dc04c80d3010608bc05e800d051209d40f984b707aa06040638d6c817b026406981b701b6020c1178205017e007413a80bd0f0108be943884524f908160db8083013209d425b82a30549053e72c81c1030102f605e874e803b024c04c809d01a602340829439003a3c0c11740db80fe036a0a1c1bd0132034c0318274821f0aac2bc81cb0535036e0a781b70132043c25b80db02361b6c1518143040a02fc02d94730baa099c955420581320aa20ecc1bd0e5a34a419185731201050e04c814f036e043c06d86db054612dc06981d9040a02f600681270126026404e80d3011a02949ae848f0bb6050c23082590179081604c825d1a2d076608d874f05460a246898d1727620b9c0e092aa81b7053c0db810f096e049c04c80d303b20d0c16580db040a0a8c14080a519c5036e06984fd05f21acc35a80db054618f2165c4b70132034caaf82a32a190b0e2be83e085030d0c10282a319c606ec31e41d98132136c04193c704a20c1410282a319de339c6748ce30a4606ec1408cf0821f049c04c80d3012609d404186db278e13cc08781bd060a06ac3758063053a338492c402b8056076201cc03903b10b0619c81d8857354ac0ec40a181420762156c2e303b107460e881d88557418c0ec429b85820762146c2c303b109e6a9481d884ef0b7c0ec40d781ae076206ac0d503b1051e0a381d884d7178c0ec400f801e076202dc05b03b1019603281d884c736e40ec40df81be076212fc39503b1082e10581d884af1abc0ec4251a27e0762124c29b03b1090620781d8847f3d240ec422b97360762112ce3503b1088e42d81d8841b16240ec40bf817e07620fec69303b107ee34d81d883cb189c0ec41db8c5a07620eac62b03b106f633b81d8837720640ec41b78ad207620d9c6a903b1069e35281d882ff1a840ec41778d3e07620b9c67903b1053e0ec85690132034c03f923b024e099c93d86db278e4a248f58113060a1e3a09ec1e303c20264069405383b215a4497831f0412518ca0c800b10920314094818300a63bb2097c12f2496276c840412f8352099c83e411b8a4e003416b410f83b215a413a9253278e06a4102812720fd02ae39180aa821707642b4951103ee49343ba924e82031e3418481a90eea040207fc1a703b103ee0ec86770f2d03be02c8015800a00545a440e58e0a02e69dc808b80da0c5202ec4ad26160bda029c3f1053500be21a881c80470394002401f803e03bc02e80fb00a5007e077802d003e0644349862b0d4a022c0178881025e377c1b1803d004603fa045c62b0322079c21a808b0e76095a045c0ef0c5606442b4808b0d5e02e4831408b8c5615a40c8810b03c220ac045410b81de1a943158693005a007c0c8802f0046024c440812f06c603fe32b867c8117064431580ef0ad2007c0f381e1125e10c421a808b238a4ee43e5881d0a4a082c006852681df064407f81d90c5616242b48db905a60b3c087882b05721f2c8e280ee81ff03fc2c49011172503fe0c880ff0ae218ac6dc82d3021e079c135820d0f9647149dc40ff832207ec2b8408b87de35ca033c11b2155017621a805280af1f9c9634053903e01745c9402f886e034a014c82b09e607242dd401f805e007c5bf817700a5007e014801f1039014e017862b005a06443a982eb1b325624045401f80ae00bc315802903222004401856d003e03fc085805300ce0bcc28383628217010423640678b02015c017862b00a6357401d816d025e10dc03340ff805e18ac0c881e105d656248e282f301df4ee4497401f805e00a402b862b0d2619ec2b68801032215e43578ddf0f461e9c3e59441283a525400f81e70a5625141f580ef0209015e017862b0d2600a40c8856900ae1abc6ef80b982ee1f2ca20941d01534ee409480a7903a00348444057805e15a4014822900a61d4c40c802f0c5606440b982b080a700bc315802d03220bac0458d98805f00a42b8805d005e1d4cac6881e805f01740c88629103e563400e8435299a079c3408278805300a421b80a704c500a6053802901fe0174808875306f2015c131823f013217b4017810507860cf424981488053029c0c8862900a6525430180a904a200a2054c1910c52180c80880b900ba51b40e7892f0132137a029c6290af2029c0c8840304ee1f240548ddf0c8a) (q (ReplayFast.packedGroup 6 0x1ac00f80fd007a00fc13391b5016a488201fd1bb2452015c0fc8291186d00f693d8267250d00ee00880d303aa068c04f803b007a078c01f807d22f2099c8be407d8b9601f42fd80af24fa1f7c94140af8aee07bc871403f83aa034c04f803d03c600ec00f803f002207f400e85cb034602bc2e485fb017a032c06b857703de1f8488140d78fd60b32065c29d01ae099c8c380cb22d9035e8c8916f01970f3c59f81ff186d02f605e81ef22c2099c8b140bda19a099c86440af807a00ec00881d503e61fac29b409f83fa075400e809e80fb49ec943857722f5015e14291ba802307f40ea801d00222224aa940118bd207f40ea801d015e0104069807d00ae47ac00f8011013e0b6c3a5806b2336473405ac1f9052202d202bc05703fa075400e80af01a601040088cf7013e1d2c891806b235e07e490c8663050e43840868b1c816b0f3461b40578fd607f40ea801d015e010442b8056815f0104036809e80230024008809e813b349c16a409b82e607b49a8408d83aa20043a788b900eb07f403a40858af209e203dc1f5163901e62bc81fd01f6199415381f480eb06f40cb40458bf61562014c1d5031e471409e400f808a075401081fd003a007c9dc86bd0236003c0c585f5005224ec0de820d00ea01e40948373049e07b41604079864205ec05a82c080eb0e1c07c832101460b02022c1d5004207f400e801f008900a6010850b00ee005c0148045a92a4ee4359811b004a092c123804502520b940be822680530b14a76949527720ad4359811b09de00a422085588053040405f400f80ea00840128017027a079c01a93b90e1200a402185eb0882003c1134075831e04f401a91c480bf005c18481cd00423b7421d934d075a05740ab83b3005a054404983050d564c04168812308de14041ed8885103a0554147810119f500e601a8017004204f40f382c9007210ec1d98151103a061a01cd1c5277500d600b8025027a079c0b0806f0881009601a8025027900d600b80210bda07342858077087e10f4016949527721ab415a86b303fa062c2fa93c700660c2413c82f3006a093400480a30cc209140494035806608ec02f801b025202d41608186804b008400b81e7087a10fc01286bf0d661c14384870d05e20ad4024824d001a1ec40148159048205bc07683d5010900a61e8816d03fa0614300402580424ee400b81e7087a00840088013000e022c03c82b5278e140c0b681fd037a15e41b98241292600340e94021802e24bc9e38021057610f421b843f005a00d4188802510560bc40e6802902b20aac07681b9060a017c1c191290389009600b892f278e008415d8437087e00b401a843d027a24bc9e382b500ea09fc01c81470012011c0948c29061a09a40124039899a068427881850535009603a8311125e4f1c0848147004a00e409a822900c61ac41b382130f3e097490040638ef60c4201cc0d729ae092201ac0170e5a51fc10494630156000400580070ffe035c0d081fd0b71008600b892f0042003401a81690df2088c032806328c604f201ac021002e24bc0068035063e0c4400487ff008e012c08d82090dce24cc09481e92b4e1d34392803908820fa419a817a807310c423584cc806b005c4978021001a1cb4014813d03d200d4797822902a100d649793c70882007c1f680ed043d00a612287ef105656243b6804b0b520ae422e81770052198405a80b10251008600b892f278e008406281e710560bc4ac4946326561acc18880350c7a1fc414a812c806b005c0f380c502660c14355814b057a4d74076812d040641b408c4021802e24bc9e38035032a00e40bb806f00420c7c18887ff09da011ca5e82d72b4e1d24094884b0e4a115c19a8226804306540de8021278e1cb4182958701961bac0e4807b027a16a42dd81df08ba213203dc72d060a073415e8e69088101be1ea80be807300d401c8017125e0654128864f037a0c7c188815f008e519c12193028073005c4978035032a094432793c70e5a0c1435581232b0e011c06586eb26ee0a6c01c93a1039a01eca858186806b005c49793c70e9e0c4431e829f002e1d3c188863d081224bc9e3808d003e01bc04d843b017e00d4180811d0956471c4b28967262a22dc9a48d871ac615543e0837108a9026e00b874f0622024e16381b8811b023421d881c811b005c3a7831101da06e408f80be80c71bfc491812880c30804779405190ae156201cc09b0535005e046801d03fa4eec328864f0132034c04981b702ee027409380a5007201840da8727055a03f400b8ca91ca2397c0fc823300a2072c04d814f2369014614d8e59029e08dc166401780a2005c0c4920480c300e404c80d3003a05dc05281b7011a07f49dd864500c2005c0318275096e073a028c7d10c960abc25b92a480730264069801d02ee02940938093013a06dc04681fd2776195432986510c9e00e408d86db276209d402880af27ce02f417c832909fe0bd41f0889d04fa481205ec6cb02160034425849301c502be0db811b024a12c436993a10e9901463728051030d00e604c80d3003a05dc0528127012602740db808d03fa4eec32886450c9e00e413a93c709e6018c14682ad060a4ddc07681cb036a16744a082fa80730264069801d02ee02940938093013a06dc04681fd27761944322864f007213cc03182ad26ee) (ReplayFast.packedGroup 6 0x14e01781c7005603fc019800100de04ec036880700fa014c048c1b70b1a142439785de80fb06dc052819b07d20664262848f211101b632d865900d9014e093802f038e00cc0238053061d01be029802f005603fc0198001024e017c0b185a50c61017e0938047015208d2029c02f038e00ac07f80010cb6196409385050a064eec35f80130b0a16c410d402f805603fc0198001008e049c184812f125e00bc356951d0f8a00e60d68777017e1502017c047024e24bc0db81850af217d45f382608053017c014800e805700cc0008047024e06dc01581b3030a24bca4a805300de01f42c286ad0592098401c81e70b561494105802e80fb011c093892f292a06dc2fa801f04c2079c012805f088101be0238127125e52540db8185117a01bc2bc85f504c2079c02f957880df011c093892f036e4eec3568039279a4222029c57b0afe06c2015c047024e071c02986bf044a00aa029c1d503b6071c02381270b0a004c9dd802b80562114141909a806701bc019800d036e006439680010ae602ec03e809104a203fc5e485df0b1a0514291867100a502460db811b0a0600345ed82fd05fe006439685730b0a04dc1108127008e003405d90d701220e3c12d4091801a06dc07f8bc90bbe09ec2c68509028a04e4336814d0dbe31e203ec03301a206dc00c81b30002196c32c812703aa08342f380ff26b2086a036c5a312ad00ce09381b7211200640d980010cb61964019820d04a216c42be80ff0332086a019c0010cb21cb40db801903661d3c08d90892772049c023865b0ae6048c05d803304c601b4048807d057d02461ef81d1065610c41a6849502ea52d43908725066e4e0203ec0190e5a01f40e08e45046600aa03ec0c11c8619cc36f406d836e01f403683d5042501f61ea818080db182405d853d0cd623ac47f85970f2205c407683d51cbe25e435840338c12011c05d81b701fe18c45e4827b0b1a14242f3866b0382218c29188eb01ba23fc3c8859902e2064c26a81a506b24692000c64300021cb4321806d036611940238127024606dc03e800d04564224019812f125e5254a768387056a370c71c810b19f501f60f681b700fa038440e8047024e035405f8105020101f60008127036e03440218261018a207419d821d00fa10d421f8665124501b6321800108ba11940db81c7098a4e6c03680d1012501b6321845d038e1194262846f03da049c0db80e10606024404a8251013e08e403680f514ae09c204fc1c7012a094432181eb02ca01b204ac64308ba11bc0f681b701c20c0c0f581c7273602540b3806c812b117423281c7098a098c04a823908ba119426282b0812b0e3c3a9902e8123190c22e846f03da06dc0708303038e1194262823d056101b6321845d08ca071c2628127036e03fc036809f0a11011e0db95872b424f1c02394190d6a06f4127809103f61684321845d08de02540bc409f813e49741419086813f1dec00086428123561c0db95a1013e022c07f8127008e0c7c35986b5049e0244054c77b014f02fc284409fab0e1ad412786b328324f1cad093b90c7607f4106857905821174237809586064222048c1bd09b6024475890811d5e01fc83f93b90c7601dc0fe85f9292102460de81a905063e9c7d480c924a607f42fc80c2811706dc0ed802080fb00045f7843f129218f2036c529043900660e3801880a71a1cac1403181ce081c72c4019812215b4396800100da046c04a8017043a05dc16c8507011600c4160805327621c8c298874d00321ba403e85ff0bfa51dc74b4095823601b449783c5015101b639693c72396518ca3f882f012a098400580070ada014c08d88f700024ee41f6806d0042067204bd0a905064b2204ad463105e0312045c1c70a4e1d3c400824104de1d3c29388010482141c3a781bb038e149c01d8021276201f410e403180a6071c497808b0a4e1d3c0dd856d024e4ec4010821d125e025432b858d04da01f413d8581038200c495882a10a81022e045809180de15b2045c2d90ad901b60d381c702ee082418c8d2880a7071c0bb872d0122014c2b6811b0042000405593b90a060b0403b808b0af200a40f3843b014d014e2b6821d0122071c0bb872d023602ac02980010582140c2f993b90bea20d479d806c8123071c2b6801700de14ba03ec275179214240a2825504661de4962406d827a05aa035cec5037e0a64834403d800a1c5400a4023887e034a00ec03d003e07f40ea801109f2007401180f100b209d2013c1fd0e9617dc04d402383aa010427a8857003e004427c88a909a61562008c1fd03aa007400880970122007c01380d9004601f421f84f510ae0482011c1fd03aa007400880970122009c06c807d01063a4c27a86b30a0e05cc331802d0a8620a404f81030d6e17a400f802326de0cc426982b2804701ac0368022813f006c067876f06a244a4035407d841a15e42b6854301bd01b63bc855280d7495c92a8775004500fe1338779256d009e008802703fa075400e803f0076025c0fe81d5003a10fc0f1874b0bea00b402bc09b0ad900fe04b81fd00ae196432b803f0c8e075433e85f303ae525410a82b280af072c0fe81d50e6900fe0ea81fd0af209e40e58702804f07540088275003e07f400e803d004e03c201ec1d503fa007401dc3d50045004601d801101a60754034900700da))) (q (ReplayFast.packedGroup 6 0x20438a864a801f421408b811121ba447402194468013013c2cd400580ca0014004801109f207540fe81bd001e15e44af82ab03960132004c01d000b0014004843f052500160048065086a10fc21d8001000a1c5403d400b826a01640784009805a07540fe81e903ce063c00f800f091a234400481730136098c2fa800b125e11840a4401f803e07540f381e900ca1d4c099816d00960114497401f803e07540f381e90266000401681fd004e057c012402782da012c024892f292a0adc14b400b83aa07a40f3818f11a205742468191005a00ac005802700a100ae0f681fd125e17d42fd81a70ab20cb4066401f83aa079c0c881e9001624bc2fd8559065a17d40c78001005a01940fe81bd02c20834046815f0b161a040f6809d0cc2083c058801f019a123c0158cad02623bc2015c20d03aa079c0c7858b032207a4005892f0bf6156401681fd037a07b42fa801f0002023404e8661041e44ac05b806502c21a04a5a8f0920da01c401e401f83aa079c0c7858b03fa00b4005892f0bea06f40f68661016e02c410680010bf6156404681e902c20644032845726224f64183906d106203ba005c1d503ce06440f48001005a01940fe84e5009615643a585f7003e07b40de816100ea16ec04e820f016222a489290e7021a002c03c802b095e2dca015d35b1149007e02588a909ed00367948001002600040819037020a003c00f805924c2446c12e800c803f000400f843b000200149ab849908c2040c05281bb206e0414246800f00563bec60b83bd028208b4017912722961fa48a0402f814a06ec075881112ca09cc33a85d702a601ca015c43b020a4b943f5929e80531f4493092410fc649c200fc1050876004c3f087df251d004e027883e801f00ac00f802d0012003c27581db000205840de802905de078c009806901b205dc2a1854d0cc216e42be89190036531c40e8231020500ae00780090a963cba014c16103b607a421d881d003d009601380e8803f009421d801e804b029400f400f82c2076c0de82790c9e06cc2e287ab001e207200fc0010075003e00f816103b60bbc0f18069001e021481b81a0803f076c0b080850636078200cc6bb04be021a001c7d10f7e000c04b4013800207a40208ce4801f06f40ad81f0801b1f742ad400b80aa2cda004c0010ad9001e31d81fd0016051c00480072772028c35984ef0b7209aa005c3271055000e0d4807f2141000601a800f000206dc005800309f200bc26795110022046c0f280330f19000e005800f036e000c02086db09e600349bb8020801b00d40058003011603fc36d800f038e0bb400181b70062002a001c00f036e000c0e380190071000e0078053001a002c0db802b00050036396803e801700040948013001600344974013806a00040db802f099e0c8435e820f003d003600580290069002e006800f00161acc373802f0025002e006800f036e13cc00480070016028c30780138026071c010c04700bd004e03180130f19002e00081b709e6001c01b800b05e200d400f863b004206dc130803501160662010c1bd03f61684321400d800204a401a81b70042109c04580ff004a4f1c9bb82f1001a13cc1828007006e007c082805b030621240b181c70b660cbc0494025804200944974035836e00d4277800f007e006408d800d005e014e0d7877900a500360db94bd001a022201fc03f00c2000c18481c70042114a030c00f0ef6018401081ae80c3071c0108274807f003c01f80470eea1dec0e3924f04ce1e3201fc00f00be071c05083090f1a00fc063405fa5e21de49364035801e4ddc01a80470d66017c3bc926d041200bc0d7405f801e4ddc01a80470d664bc4104802f00a74afc42292d6808f1dd41b540358d66003c0db81c7003200bc01a803981421dec13a40358106018c09a403384da03fa018c04126ee13ca015c11b2761008600080e4802706a403f907e801f004c007802f006600040db80210116075427784f10d6e1ad400585850055004e00780bf036e00bc00981c708a6029c01c402f800202e2007c0bf0002003c01784cf03aa142407f402f801e05fc35981b7023600d40e386bf01e6000405f81fb005e114c0188039843a02641584031838e02fc0db8181006202440e092ba806b003c0ed8032805300040f284cf004b071c2294013836e0084019400f80260c340078032803f07f40de85790c85003e0db811b0d6602fc0008021002e133c2808129003e003c0128227020e13cc059812f266601840144013817e00cc54081b70d7a000400b8129041e00842678501006e003c0fe86b301f2234413085f50582083427780128067029c07f402b83f605fc015402f8d7a1acc27784f30b4200ae0048007005a14c482e4029817e06dc0c08ca91ca236d46b6813f1a390006000817703f600a2000c00102fe069c014c047024e004e03381a913b64ad2000c1b70002093c05886bd0052071c0158505033e028c28182250026001c12b80ff024e059c10d402b800200a40e38127008e114a014c127008e24bc12786bd036e55ec09380ab0162011c09180a3292a140c03b833704c20c24097802b005e087400f8035004a00a2017c127007100ae0938047025e52540f385ed20da03fc0e18777017e0c92000c02f038e00ac07f80330002196c32c8047024e014c11f805f061d) (q (ReplayFast.packedGroup 4 0x161ea828a8007000c0e390c100020a5a001c003000a005c0784005800a000c00b8023014a0c5c5f78007001200b4a7d800b001a12bc79484bf08b63b54007805900220994aa9934b022a03f2008c0050006005c0118bef014a0c5c0038009005a53ec005800d1e5212bc25f845b1daa003c02c805d289e3c72007c17304ea214c2a195530cc20acc13287d1011e04ec056400d800a000c00b8023014a0c5c082804f0206003412981152281003612992608017000c0118005002e123ca8d82f7020a016400980288013000c011801a800f000c00b856c80070034003825f003200440028003117a106c00781b704ee153400582dd0f8a5474004831d00f5003e0008003117a001400c8011001a106c3e8800704be005402c8ec5010207fc007921322ea42149318c47187a312448f8111089100563e8821900d60052001c0070032000a006c43b0019001e003800b800200640054007803200143e886550ca600440008177000e1f14a8e854b0026008432592fa803705dc0524019886a02940bb8011086a07a481b804b03ce04cc0b685a9031a006c17b845f0002015a001c0050002541c0018018802324bc0029507002210d4a66850b00b9004649780050f8a00143e8892f2a0e22f40008105002204bc02c883f216a4b9407b92bc8023) (ReplayFast.packedGroup 1 0x10012000c1ea8ca88007001c0018004800f0844003400983fe001a000c001096a00ea003c00101e1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37671 : (runProg 6 (evenMask 217) (s37671,get4 s37671 0) p37671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h52 h60 h63 h64 h78 h79 h80 h88 h100 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37671 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3195,(R Z6600 u64 64),(R u1 Z3 1)⟩,⟨(R u16 (R u14 Z780 14) 16),(R Z4226 u79 79),Z7549,(R u16 (R u14 Z780 14) 16)⟩,⟨Z1409,Z4991,Z1409,Z1409⟩,⟨Z2238,(R Z5634 u120 120),Z2238,Z2238⟩⟩,⟨⟨Z162,Z3495,(R Z6822 u88 88),Z162⟩,⟨Z990,(R Z4405 u120 120),Z7693,Z990⟩,⟨(R u29 Z1505 29),(R Z5240 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),(R (R Z5792 u103 103) u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z349 u103 103),Z3715,Z7019,(R Z349 u103 103)⟩,⟨(R Z1142 u88 88),(R Z4693 u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1811,Z5347,Z1811,Z1811⟩,⟨(R u49 Z2591 49),Z6102,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z531,Z3996,Z7248,Z531⟩,⟨(R u93 Z1293 93),Z4840,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z5475,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2916 u61 61),Z6410,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3314 u120 120) u127 127),Z6692,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4256,Z7588,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u60 Z1428 60),(R Z5031 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2259 60),(R Z5676 u120 120),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R Z191 u100 100),Z3546,Z6854,(R Z191 u100 100)⟩,⟨Z1006,Z4462,(R Z7729 u64 64),Z1006⟩,⟨(R u29 Z1564 29),(R (R Z5260 u79 79) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u104 Z2472 104),Z5960,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z380,Z3763,Z7118,Z380⟩,⟨Z1167,(R Z4770 u79 79),Z1167,Z1167⟩,⟨Z1871,(R (R Z5374 u100 100) u103 103),Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z6162,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4054 u79 79),Z7330,(R Z564 u79 79)⟩,⟨Z1335,(R Z4866 u100 100),Z1335,Z1335⟩,⟨Z2164,(R Z5522 u100 100),Z2164,Z2164⟩,⟨Z2965,(R Z6456 u88 88),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,Z6753,(R u65 Z65 65)⟩,⟨Z924,Z4306,(R Z7639 u88 88),Z924⟩,⟨(R Z1461 u124 124),(R Z5201 u79 79),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2306 45),(R Z5717 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u14 Z261 14),Z3591,Z6910,(R u14 Z261 14)⟩,⟨(R u29 Z1050 29),(R Z4524 u103 103),(R Z7767 u64 64),(R u29 Z1050 29)⟩,⟨(R Z1654 u88 88),(R Z5283 u79 79),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2513 113),Z6010,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z459,Z3827,Z7154,Z459⟩,⟨Z1203,(R Z4789 u100 100),Z1203,Z1203⟩,⟨(R Z1950 u40 40),Z5418,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2777,Z6228,Z2777,Z2777⟩⟩,⟨⟨Z580,(R Z4090 u103 103),Z7379,Z580⟩,⟨Z1357,(R Z4922 u79 79),Z1357,Z1357⟩,⟨Z2184,(R Z5549 u100 100),Z2184,Z2184⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6500,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3452,Z6799,(R u1 Z102 1)⟩,⟨Z960,Z4346,(R Z7669 u88 88),Z960⟩,⟨(R u93 Z1489 93),(R Z5220 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z5741,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3649,Z6983,(R Z298 u78 78)⟩,⟨Z1107,(R Z4591 u103 103),(R Z7826 u64 64),Z1107⟩,⟨Z1730,Z5314,Z1730,Z1730⟩,⟨(R u49 Z2531 49),(R Z6054 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z501,Z3880,Z7205,Z501⟩,⟨Z1221,Z4814,Z1221,Z1221⟩,⟨(R Z1999 u40 40),(R Z5450 u120 120),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z2804 63),Z6352,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4200 u79 79),(R Z7507 u88 88),(R Z613 u80 80)⟩,⟨Z1385,(R Z4948 u120 120),Z1385,Z1385⟩,⟨Z2212,(R Z5598 u100 100),Z2212,Z2212⟩,⟨(R u60 (R u52 Z3061 52) 60),Z6560,(R u60 (R u52 Z3061 52) 60),(R u60 (R u52 Z3061 52) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3207,Z6640,(R u65 Z20 65)⟩,⟨(R u16 Z784 16),(R Z4231 u79 79),(R Z7565 u64 64),(R u16 Z784 16)⟩,⟨Z1413,(R Z5002 u100 100),Z1413,Z1413⟩,⟨Z2242,(R Z5648 u120 120),Z2242,Z2242⟩⟩,⟨⟨Z166,Z3501,Z6829,Z166⟩,⟨Z994,Z4414,Z7700,Z994⟩,⟨(R u29 Z1509 29),(R Z5245 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z5807 u120 120),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z353,Z3722,Z7034,Z353⟩,⟨Z1146,Z4702,Z1146,Z1146⟩,⟨(R Z1815 u100 100),(R Z5355 u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2615 113),(R Z6122 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z541,Z4007,Z7258,Z541⟩,⟨Z1310,(R Z4845 u120 120),Z1310,Z1310⟩,⟨Z2144,(R (R Z5484 u103 103) u120 120),Z2144,Z2144⟩,⟨(R u113 Z2933 113),Z6424,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3319,(R Z6700 u64 64),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4265,Z7598,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u60 Z1433 60),(R Z5043 u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2272,(R Z5689 u120 120),Z2272,Z2272⟩⟩,⟨⟨(R u1 Z195 1),Z3563,Z6867,(R u1 Z195 1)⟩,⟨Z1017,Z4486,Z7736,Z1017⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5264 u79 79) u120 120),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2484 u80 80),Z5974,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3793,Z7125,(R (R Z400 u80 80) u88 88)⟩,⟨Z1173,(R (R Z4774 u79 79) u100 100),Z1173,Z1173⟩,⟨Z1894,(R Z5380 u100 100),Z1894,Z1894⟩,⟨(R u113 Z2726 113),Z6178,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z568,Z4062,(R Z7336 u88 88),Z568⟩,⟨Z1343,(R (R Z4879 u103 103) u120 120),Z1343,Z1343⟩,⟨Z2171,(R Z5528 u120 120),Z2171,Z2171⟩,⟨Z2990,(R Z6468 u88 88),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3357,(R Z6763 u64 64),(R u65 Z69 65)⟩,⟨Z932,Z4316,(R Z7643 u88 88),Z932⟩,⟨(R u29 Z1468 29),(R Z5206 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),(R Z5721 u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z270,Z3614,Z6949,Z270⟩,⟨Z1065,Z4536,Z7780,Z1065⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z5288 u79 79) u103 103) u120 120),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),Z6018,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u14 Z471 14),Z3854,Z7165,(R u14 Z471 14)⟩,⟨Z1207,Z4797,Z1207,Z1207⟩,⟨(R u104 Z1961 104),Z5426,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z2781 u120 120),(R Z6246 u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z585,Z4102,(R Z7489 u88 88),Z585⟩,⟨Z1362,(R (R Z4929 u79 79) u103 103),Z1362,Z1362⟩,⟨Z2188,(R Z5561 u103 103),Z2188,Z2188⟩,⟨Z3041,Z6518,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3458,Z6804,(R u65 Z116 65)⟩,⟨Z969,Z4362,(R Z7679 u88 88),Z969⟩,⟨(R u93 Z1493 93),(R (R Z5225 u79 79) u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z5757 u100 100) u120 120),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z309,Z3672,Z6990,Z309⟩,⟨Z1114,(R Z4626 u103 103),Z7830,Z1114⟩,⟨Z1755,(R Z5319 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2555 113),Z6066,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3884,(R Z7214 u64 64),(R Z508 u78 78)⟩,⟨Z1225,Z4819,Z1225,Z1225⟩,⟨(R u104 Z2071 104),Z5458,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6362,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4207 u79 79),(R (R Z7511 u64 64) u88 88),(R Z617 u80 80)⟩,⟨Z1392,Z4957,Z1392,Z1392⟩,⟨Z2220,Z5606,Z2220,Z2220⟩,⟨(R u60 Z3068 60),(R Z6568 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6674,(R u65 Z24 65)⟩,⟨(R u16 (R u14 Z788 14) 16),(R (R Z4237 u79 79) u120 120),(R Z7575 u88 88),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u60 Z1417 60),Z5010,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2248 60),Z5656,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z175,Z3525,Z6835,Z175⟩,⟨(R u52 Z998 52),Z4434,Z7715,(R u52 Z998 52)⟩,⟨(R u93 Z1530 93),(R (R Z5250 u79 79) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z5828 u103 103) u120 120),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R u16 Z358 16),Z3735,Z7086,(R u16 Z358 16)⟩,⟨Z1153,Z4736,Z1153,Z1153⟩,⟨Z1822,(R Z5363 u100 100),Z1822,Z1822⟩,⟨(R u60 (R u52 Z2639 52) 60),Z6134,(R u60 (R u52 Z2639 52) 60),(R u60 (R u52 Z2639 52) 60)⟩⟩,⟨⟨Z548,(R Z4019 u103 103),Z7276,Z548⟩,⟨Z1321,Z4853,Z1321,Z1321⟩,⟨Z2151,(R Z5495 u120 120),Z2151,Z2151⟩,⟨Z2946,Z6438,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3327,(R Z6708 u64 64),(R u1 Z41 1)⟩,⟨Z904,(R Z4274 u100 100),(R Z7626 u64 64),Z904⟩,⟨Z1442,(R Z5193 u79 79),Z1442,Z1442⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5703 u120 120),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3570,(R Z6877 u64 64),(R u65 Z227 65)⟩,⟨(R Z1036 u88 88),(R Z4499 u120 120),Z7750,(R Z1036 u88 88)⟩,⟨(R u93 Z1590 93),(R (R Z5270 u79 79) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),(R Z5984 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3803,Z7132,(R u1 Z421 1)⟩,⟨Z1193,(R Z4778 u79 79),Z1193,Z1193⟩,⟨(R Z1920 u103 103),(R (R Z5393 u103 103) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2749,Z6196,Z2749,Z2749⟩⟩,⟨⟨(R u16 Z572 16),Z4070,Z7346,(R u16 Z572 16)⟩,⟨Z1348,(R Z4885 u120 120),Z1348,Z1348⟩,⟨Z2175,Z5535,Z2175,Z2175⟩,⟨(R Z2994 u124 124),(R Z6484 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3378,Z6772,Z88⟩,⟨Z941,Z4328,(R (R Z7651 u64 64) u88 88),Z941⟩,⟨(R u29 Z1474 29),(R Z5211 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),(R (R Z5728 u103 103) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z285,Z3633,Z6956,Z285⟩,⟨(R u93 Z1082 93),Z4546,Z7789,(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5296 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,(R Z6026 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u14 Z477 14),Z3868,Z7177,(R u14 Z477 14)⟩,⟨Z1211,Z4802,Z1211,Z1211⟩,⟨Z1969,(R Z5435 u103 103),Z1969,Z1969⟩,⟨Z2785,Z6258,Z2785,Z2785⟩⟩,⟨⟨Z599,Z4114,Z7496,Z599⟩,⟨Z1370,(R (R Z4933 u79 79) u120 120),Z1370,Z1370⟩,⟨Z2198,(R Z5573 u120 120),Z2198,Z2198⟩,⟨(R (R Z3048 u124 124) u127 127),Z6534,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3464,Z6808,(R u65 Z126 65)⟩,⟨Z979,(R Z4384 u100 100),(R Z7683 u88 88),Z979⟩,⟨(R u93 Z1497 93),(R Z5230 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),(R (R Z5766 u100 100) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z317,Z3679,Z6997,Z317⟩,⟨Z1119,(R (R Z4635 u103 103) u120 120),(R Z7845 u64 64),Z1119⟩,⟨(R Z1760 u100 100),Z5325,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2575,Z6082,Z2575,Z2575⟩⟩,⟨⟨Z512,Z3975,(R Z7233 u88 88),Z512⟩,⟨(R u29 Z1255 29),Z4824,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R Z5464 u100 100),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6376,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),(R Z4212 u79 79),Z7522,(R u16 (R u14 Z684 14) 16)⟩,⟨Z1396,Z4974,Z1396,Z1396⟩,⟨Z2225,(R Z5615 u100 100),Z2225,Z2225⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6584,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3306,Z6684,(R u65 Z28 65)⟩,⟨(R u16 (R u14 Z792 14) 16),(R Z4246 u79 79),Z7579,(R u16 (R u14 Z792 14) 16)⟩,⟨(R u60 Z1423 60),(R (R Z5017 u100 100) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2254 60),(R (R Z5664 u100 100) u103 103),(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z184,Z3536,Z6844,Z184⟩,⟨(R u52 Z1002 52),Z4446,Z7725,(R u52 Z1002 52)⟩,⟨Z1553,(R (R Z5254 u79 79) u120 120),Z1553,Z1553⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5858 u120 120),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z365,Z3756,(R Z7113 u88 88),Z365⟩,⟨Z1160,Z4746,Z1160,Z1160⟩,⟨(R u52 Z1832 52),Z5367,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u60 (R u52 Z2648 52) 60),Z6150,(R u60 (R u52 Z2648 52) 60),(R u60 (R u52 Z2648 52) 60)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4035 u120 120),(R Z7308 u88 88),(R Z560 u79 79)⟩,⟨Z1329,(R Z4861 u100 100),Z1329,Z1329⟩,⟨Z2158,Z5512,Z2158,Z2158⟩,⟨(R u60 Z2958 60),(R Z6446 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3335,Z6727,(R u1 Z45 1)⟩,⟨Z920,Z4286,(R Z7633 u88 88),Z920⟩,⟨Z1450,(R Z5197 u79 79),Z1450,Z1450⟩,⟨(R u45 Z2298 45),(R Z5711 u100 100),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z244,Z3578,(R Z6882 u64 64),Z244⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z4516 u100 100),Z7761,(R (R Z1040 u88 88) u116 116)⟩,⟨(R Z1628 u64 64),(R (R Z5275 u79 79) u100 100),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2509 113),Z5994,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3817,Z7140,(R u65 Z446 65)⟩,⟨(R Z1198 u88 88),Z4784,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1945 u40 40),(R Z5404 u120 120),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2757,Z6208,Z2757,Z2757⟩⟩,⟨⟨(R u16 Z576 16),Z4080,Z7357,(R u16 Z576 16)⟩,⟨Z1353,(R Z4894 u120 120),Z1353,Z1353⟩,⟨Z2179,(R Z5544 u100 100),Z2179,Z2179⟩,⟨(R Z2998 u124 124),(R (R Z6492 u64 64) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3417,Z6793,(R u1 Z92 1)⟩,⟨Z954,Z4336,(R Z7657 u88 88),Z954⟩,⟨(R u93 Z1485 93),(R Z5215 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),(R Z5734 u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3642,(R Z6977 u88 88),(R Z294 u78 78)⟩,⟨Z1095,(R Z4572 u100 100),(R Z7795 u64 64),Z1095⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5303 u79 79) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u52 (R u49 Z2526 49) 52),Z6038,(R u52 (R u49 Z2526 49) 52),(R u52 (R u49 Z2526 49) 52)⟩⟩,⟨⟨Z489,Z3876,(R Z7187 u64 64),Z489⟩,⟨Z1216,Z4806,Z1216,Z1216⟩,⟨Z1994,Z5443,Z1994,Z1994⟩,⟨(R u63 Z2796 63),Z6278,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z606,(R Z4194 u79 79),(R Z7500 u64 64),Z606⟩,⟨Z1381,Z4941,Z1381,Z1381⟩,⟨Z2207,Z5587,Z2207,Z2207⟩,⟨(R u60 (R u52 Z3054 52) 60),Z6550,(R u60 (R u52 Z3054 52) 60),(R u60 (R u52 Z3054 52) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3488,(R Z6817 u64 64),(R u65 Z130 65)⟩,⟨Z985,(R Z4392 u103 103),(R (R Z7687 u64 64) u88 88),Z985⟩,⟨(R u29 Z1501 29),(R Z5236 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),(R Z5777 u100 100),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z329,Z3688,Z7004,Z329⟩,⟨Z1138,(R Z4659 u120 120),Z7849,Z1138⟩,⟨Z1765,(R Z5332 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z6092,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z524,Z3986,Z7238,Z524⟩,⟨(R u93 Z1281 93),Z4832,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),(R (R Z5469 u100 100) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u52 Z2847 52),(R Z6400 u64 64),(R u52 Z2847 52),(R u52 Z2847 52)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4219 u79 79),Z7532,(R u16 Z729 16)⟩,⟨Z1404,(R Z4981 u100 100),Z1404,Z1404⟩,⟨Z2232,(R (R Z5628 u103 103) u120 120),Z2232,Z2232⟩,⟨(R (R Z3180 u61 61) u64 64),Z6592,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3197,Z6634,(R u1 Z12 1)⟩,⟨(R u16 (R u14 Z781 14) 16),(R Z4227 u79 79),Z7550,(R u16 (R u14 Z781 14) 16)⟩,⟨Z1410,(R Z4992 u100 100),Z1410,Z1410⟩,⟨Z2239,(R Z5639 u120 120),Z2239,Z2239⟩⟩,⟨⟨Z163,Z3496,(R Z6826 u88 88),Z163⟩,⟨Z991,(R Z4406 u120 120),Z7695,Z991⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5241 u79 79),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2384 45),(R Z5794 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3716,Z7020,(R (R Z350 u79 79) u103 103)⟩,⟨(R Z1143 u88 88),(R Z4694 u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5348 u120 120),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2612 113),Z6106,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z533,Z3998,Z7250,Z533⟩,⟨Z1304,(R Z4841 u103 103),Z1304,Z1304⟩,⟨(R u109 Z2128 109),Z5476,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),Z6412,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z3315 u120 120) u124 124) u127 127),Z6694,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4258,Z7590,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u60 Z1429 60),(R (R Z5032 u103 103) u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2262 60),(R Z5682 u103 103),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R Z192 u100 100),Z3547,(R Z6855 u64 64),(R Z192 u100 100)⟩,⟨(R u52 Z1007 52),Z4470,Z7730,(R u52 Z1007 52)⟩,⟨(R u29 Z1565 29),(R Z5261 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2473,Z5962,Z2473,Z2473⟩⟩,⟨⟨(R u104 Z383 104),Z3767,Z7119,(R u104 Z383 104)⟩,⟨Z1170,(R Z4771 u79 79),Z1170,Z1170⟩,⟨(R u45 Z1873 45),(R Z5376 u100 100),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2713 113),(R Z6168 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z565,(R Z4055 u79 79),(R Z7332 u88 88),Z565⟩,⟨Z1336,(R Z4868 u103 103),Z1336,Z1336⟩,⟨Z2165,(R Z5524 u103 103),Z2165,Z2165⟩,⟨Z2978,(R Z6458 u88 88),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3352,Z6757,(R u65 Z66 65)⟩,⟨Z926,Z4313,(R Z7640 u88 88),Z926⟩,⟨(R Z1463 u124 124),(R Z5202 u79 79),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5718,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩⟩,⟨⟨(R u14 Z262 14),Z3595,Z6912,(R u14 Z262 14)⟩,⟨(R u29 Z1051 29),Z4528,Z7777,(R u29 Z1051 29)⟩,⟨(R Z1655 u80 80),(R (R Z5285 u79 79) u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2514 113),Z6012,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u14 Z460 14),Z3829,Z7155,(R u14 Z460 14)⟩,⟨Z1204,Z4793,Z1204,Z1204⟩,⟨(R u104 Z1951 104),Z5420,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2778,(R Z6232 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u16 Z582 16),Z4094,Z7381,(R u16 Z582 16)⟩,⟨Z1358,(R Z4923 u79 79),Z1358,Z1358⟩,⟨Z2185,(R Z5555 u120 120),Z2185,Z2185⟩,⟨(R u60 Z3009 60),Z6508,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3454,Z6801,(R u1 Z103 1)⟩,⟨Z962,Z4350,(R Z7671 u88 88),Z962⟩,⟨(R u93 Z1490 93),(R Z5222 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,(R Z5743 u120 120),Z2329,Z2329⟩⟩,⟨⟨(R Z299 u78 78),Z3651,Z6985,(R Z299 u78 78)⟩,⟨Z1108,Z4595,Z7827,Z1108⟩,⟨Z1735,Z5316,Z1735,Z1735⟩,⟨(R u49 Z2532 49),Z6058,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z505,Z3881,Z7208,Z505⟩,⟨Z1222,Z4815,Z1222,Z1222⟩,⟨(R Z2001 u40 40),Z5452,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2805 63),(R Z6354 u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4202 u79 79),(R Z7508 u88 88),(R Z614 u80 80)⟩,⟨Z1388,Z4952,Z1388,Z1388⟩,⟨Z2214,Z5601,Z2214,Z2214⟩,⟨(R u60 Z3062 60),Z6562,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3208,Z6644,(R u65 Z21 65)⟩,⟨(R u16 Z785 16),(R Z4234 u79 79),(R Z7567 u88 88),(R u16 Z785 16)⟩,⟨Z1414,(R Z5004 u103 103),Z1414,Z1414⟩,⟨Z2244,(R Z5653 u100 100),Z2244,Z2244⟩⟩,⟨⟨Z167,Z3503,Z6830,Z167⟩,⟨Z995,Z4422,(R Z7704 u64 64),Z995⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5247 u79 79),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2395 45),(R Z5812 u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z354,Z3724,(R Z7035 u64 64),Z354⟩,⟨(R Z1147 u88 88),(R Z4714 u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1817 u103 103),Z5357,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2616 113),Z6126,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z542,Z4008,Z7273,Z542⟩,⟨Z1311,(R Z4849 u100 100),Z1311,Z1311⟩,⟨Z2145,(R Z5486 u103 103),Z2145,Z2145⟩,⟨(R u113 Z2934 113),Z6430,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3320,Z6702,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4266,Z7600,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1434,(R Z5047 u120 120),Z1434,Z1434⟩,⟨Z2275,(R Z5694 u120 120),Z2275,Z2275⟩⟩,⟨⟨(R Z218 u13 13),Z3564,(R Z6868 u64 64),(R Z218 u13 13)⟩,⟨Z1018,Z4490,Z7737,Z1018⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5266 u79 79),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2490 49),Z5978,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z406,Z3794,Z7126,Z406⟩,⟨Z1174,(R Z4775 u79 79),Z1174,Z1174⟩,⟨(R u109 Z1905 109),(R Z5386 u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,Z6182,Z2731,Z2731⟩⟩,⟨⟨Z569,Z4064,(R Z7339 u88 88),Z569⟩,⟨Z1344,(R Z4881 u103 103),Z1344,Z1344⟩,⟨Z2172,(R Z5532 u100 100),Z2172,Z2172⟩,⟨Z2991,(R Z6474 u88 88),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3359,Z6768,(R u65 Z70 65)⟩,⟨Z933,Z4318,(R Z7645 u88 88),Z933⟩,⟨(R u29 Z1469 29),(R Z5208 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2316 109),Z5723,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z276,Z3615,Z6950,Z276⟩,⟨(R u93 Z1070 93),(R Z4538 u120 120),(R Z7781 u64 64),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5290 u79 79) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),Z6020,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u14 Z472 14),Z3860,Z7167,(R u14 Z472 14)⟩,⟨Z1208,Z4799,Z1208,Z1208⟩,⟨(R u104 Z1962 104),(R Z5427 u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2782 u120 120),Z6250,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z593,Z4104,Z7490,Z593⟩,⟨Z1363,(R Z4930 u79 79),Z1363,Z1363⟩,⟨Z2189,(R (R Z5562 u103 103) u120 120),Z2189,Z2189⟩,⟨Z3045,Z6524,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3460,(R Z6805 u64 64),(R u65 Z117 65)⟩,⟨Z970,Z4370,(R Z7680 u88 88),Z970⟩,⟨(R u93 Z1494 93),(R (R Z5227 u79 79) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),(R Z5759 u100 100),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z310,Z3674,Z6992,Z310⟩,⟨Z1116,(R Z4627 u103 103),(R Z7831 u64 64),Z1116⟩,⟨Z1756,Z5320,Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z6068,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z509,Z3885,(R Z7215 u88 88),Z509⟩,⟨Z1226,Z4820,Z1226,Z1226⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),Z5459,(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6366,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4208 u79 79),Z7513,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1393,Z4961,Z1393,Z1393⟩,⟨Z2222,(R Z5608 u100 100),Z2222,Z2222⟩,⟨(R u60 (R u52 Z3072 52) 60),Z6574,(R u60 (R u52 Z3072 52) 60),(R u60 (R u52 Z3072 52) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6676,(R u65 Z25 65)⟩,⟨(R u16 (R u14 Z789 14) 16),(R (R Z4238 u79 79) u120 120),(R Z7576 u88 88),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1418,(R Z5012 u100 100),Z1418,Z1418⟩,⟨(R u60 Z2250 60),Z5657,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z178,Z3527,Z6839,Z178⟩,⟨(R u52 Z999 52),(R Z4438 u103 103),Z7716,(R u52 Z999 52)⟩,⟨(R u93 Z1531 93),(R Z5251 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R (R Z5833 u103 103) u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z359,Z3737,Z7093,Z359⟩,⟨Z1154,Z4737,Z1154,Z1154⟩,⟨(R u52 Z1826 52),Z5364,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u60 (R u52 Z2645 52) 60),Z6136,(R u60 (R u52 Z2645 52) 60),(R u60 (R u52 Z2645 52) 60)⟩⟩,⟨⟨Z554,Z4030,Z7284,Z554⟩,⟨Z1322,Z4854,Z1322,Z1322⟩,⟨Z2154,(R Z5499 u120 120),Z2154,Z2154⟩,⟨(R u60 Z2947 60),Z6440,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3328,(R Z6710 u64 64),(R u1 Z42 1)⟩,⟨Z905,(R Z4276 u100 100),(R Z7629 u64 64),Z905⟩,⟨Z1444,(R Z5194 u79 79),Z1444,Z1444⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z5708 u100 100),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3572,Z6878,(R u65 Z232 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4506,Z7752,(R (R Z1037 u88 88) u116 116)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5271 u79 79) u100 100),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u113 Z2506 113),Z5986,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3811,Z7133,(R u65 Z434 65)⟩,⟨(R Z1195 u88 88),(R Z4779 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1924,(R Z5395 u103 103),Z1924,Z1924⟩,⟨Z2750,Z6198,Z2750,Z2750⟩⟩,⟨⟨Z573,Z4074,Z7349,Z573⟩,⟨Z1349,Z4889,Z1349,Z1349⟩,⟨Z2176,Z5537,Z2176,Z2176⟩,⟨(R Z2995 u124 124),(R Z6486 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3382,Z6774,(R u1 Z89 1)⟩,⟨Z944,(R Z4330 u100 100),(R Z7653 u88 88),Z944⟩,⟨(R u29 Z1477 29),(R (R Z5212 u79 79) u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),(R Z5730 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z286,Z3635,(R Z6971 u88 88),Z286⟩,⟨(R u93 Z1083 93),(R Z4556 u100 100),(R Z7790 u64 64),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5298 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u52 (R u49 Z2523 49) 52),(R Z6028 u64 64),(R u52 (R u49 Z2523 49) 52),(R u52 (R u49 Z2523 49) 52)⟩⟩,⟨⟨(R u14 Z478 14),Z3873,Z7179,(R u14 Z478 14)⟩,⟨Z1212,(R Z4803 u100 100),Z1212,Z1212⟩,⟨Z1975,Z5436,Z1975,Z1975⟩,⟨(R Z2786 u120 120),Z6260,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z600,Z4115,Z7497,Z600⟩,⟨Z1374,Z4937,Z1374,Z1374⟩,⟨Z2199,(R Z5577 u120 120),Z2199,Z2199⟩,⟨(R Z3049 u124 124),Z6536,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,Z6811,(R u65 Z127 65)⟩,⟨Z980,Z4385,(R (R Z7684 u64 64) u88 88),Z980⟩,⟨(R u93 Z1498 93),(R (R Z5231 u79 79) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5770 u100 100) u120 120),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z320,Z3680,Z6998,Z320⟩,⟨Z1121,(R (R Z4636 u103 103) u120 120),Z7846,Z1121⟩,⟨(R Z1761 u100 100),Z5328,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u52 (R u49 Z2576 49) 52),Z6086,(R u52 (R u49 Z2576 49) 52),(R u52 (R u49 Z2576 49) 52)⟩⟩,⟨⟨Z518,(R Z3982 u79 79),(R Z7235 u88 88),Z518⟩,⟨(R u29 Z1260 29),(R Z4828 u100 100),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2083,(R (R Z5465 u100 100) u103 103),Z2083,Z2083⟩,⟨(R (R Z2839 u103 103) u127 127),Z6382,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R (R Z4213 u79 79) u100 100),Z7524,(R u16 (R u14 Z685 14) 16)⟩,⟨Z1400,(R Z4975 u120 120),Z1400,Z1400⟩,⟨Z2229,(R Z5621 u120 120),Z2229,Z2229⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6586,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z6686 u64 64),(R u65 Z29 65)⟩,⟨(R u16 (R u14 Z793 14) 16),(R Z4247 u79 79),Z7581,(R u16 (R u14 Z793 14) 16)⟩,⟨Z1424,(R Z5019 u100 100),Z1424,Z1424⟩,⟨(R u60 Z2256 60),(R Z5667 u100 100),(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z188,Z3540,(R Z6847 u64 64),Z188⟩,⟨Z1003,Z4450,(R Z7726 u64 64),Z1003⟩,⟨(R u29 Z1554 29),(R Z5256 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u104 Z2466 104),(R Z5864 u120 120),(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨(R u16 Z367 16),Z3758,(R Z7114 u88 88),(R u16 Z367 16)⟩,⟨Z1161,(R Z4747 u120 120),Z1161,Z1161⟩,⟨Z1833,Z5368,Z1833,Z1833⟩,⟨(R u52 Z2651 52),Z6154,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4036 u120 120),Z7311,(R Z561 u79 79)⟩,⟨Z1330,(R Z4862 u100 100),Z1330,Z1330⟩,⟨Z2159,Z5516,Z2159,Z2159⟩,⟨(R u60 Z2959 60),(R Z6448 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3337,Z6744,(R u65 Z62 65)⟩,⟨Z921,Z4290,(R Z7634 u88 88),Z921⟩,⟨Z1451,(R (R Z5198 u79 79) u100 100),Z1451,Z1451⟩,⟨(R u45 Z2299 45),(R Z5712 u100 100),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z247,Z3579,Z6891,Z247⟩,⟨(R (R Z1041 u88 88) u116 116),Z4518,(R Z7762 u64 64),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1639,(R Z5278 u79 79),Z1639,Z1639⟩,⟨(R u113 Z2510 113),Z5996,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3821,Z7142,(R u65 Z447 65)⟩,⟨(R Z1199 u88 88),Z4785,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1946 u40 40),(R Z5408 u120 120),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2768,Z6214,Z2768,Z2768⟩⟩,⟨⟨(R u16 Z577 16),(R Z4083 u100 100),Z7363,(R u16 Z577 16)⟩,⟨Z1354,Z4896,Z1354,Z1354⟩,⟨Z2180,(R Z5545 u100 100),Z2180,Z2180⟩,⟨Z2999,Z6494,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3422,(R Z6794 u88 88),(R u1 Z99 1)⟩,⟨Z957,(R Z4338 u103 103),(R Z7658 u88 88),Z957⟩,⟨(R u93 Z1486 93),(R Z5216 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z5736,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3644,(R Z6979 u88 88),(R Z295 u78 78)⟩,⟨Z1096,(R (R Z4576 u100 100) u120 120),Z7823,Z1096⟩,⟨Z1712,(R Z5305 u79 79),Z1712,Z1712⟩,⟨(R u49 Z2528 49),Z6046,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z495,Z3877,Z7202,Z495⟩,⟨Z1217,Z4808,Z1217,Z1217⟩,⟨Z1995,(R Z5444 u100 100),Z1995,Z1995⟩,⟨Z2797,Z6284,Z2797,Z2797⟩⟩,⟨⟨Z607,(R Z4196 u79 79),(R Z7501 u88 88),Z607⟩,⟨Z1382,(R Z4942 u100 100),Z1382,Z1382⟩,⟨Z2209,(R Z5588 u100 100),Z2209,Z2209⟩,⟨(R u60 Z3055 60),Z6552,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨Z139,Z3489,(R Z6818 u88 88),Z139⟩,⟨Z986,Z4394,Z7688,Z986⟩,⟨(R u29 Z1502 29),(R (R Z5237 u79 79) u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),(R (R Z5779 u100 100) u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z332,Z3707,(R Z7008 u64 64),Z332⟩,⟨Z1139,Z4666,(R Z7851 u64 64),Z1139⟩,⟨Z1770,(R Z5336 u120 120),Z1770,Z1770⟩,⟨(R u49 Z2588 49),Z6094,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z525,Z3990,Z7239,Z525⟩,⟨(R u93 Z1286 93),Z4833,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),(R Z5471 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u52 Z2853 52),(R Z6402 u88 88),(R u52 Z2853 52),(R u52 Z2853 52)⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z4222 u79 79) u103 103),Z7534,(R Z750 u13 13)⟩,⟨Z1406,Z4986,Z1406,Z1406⟩,⟨Z2235,(R Z5630 u103 103),Z2235,Z2235⟩,⟨(R (R Z3181 u61 61) u64 64),Z6594,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3198,Z6636,(R u1 Z18 1)⟩,⟨(R u16 Z782 16),(R Z4228 u79 79),Z7559,(R u16 Z782 16)⟩,⟨Z1411,Z4997,Z1411,Z1411⟩,⟨Z2240,(R Z5643 u120 120),Z2240,Z2240⟩⟩,⟨⟨Z164,Z3498,(R Z6827 u88 88),Z164⟩,⟨Z992,(R Z4407 u120 120),(R Z7696 u64 64),Z992⟩,⟨(R u29 Z1507 29),(R Z5242 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z5798 u120 120),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3718,Z7028,(R (R Z351 u79 79) u103 103)⟩,⟨(R Z1144 u88 88),(R Z4695 u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5350,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2613 113),Z6114,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z534,Z4002,Z7252,Z534⟩,⟨Z1307,Z4843,Z1307,Z1307⟩,⟨Z2133,(R Z5477 u120 120),Z2133,Z2133⟩,⟨(R u113 Z2927 113),Z6414,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3316 u120 120) u124 124),Z6696,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),Z4260,Z7592,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u60 Z1431 60),Z5037,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2264,(R (R Z5683 u103 103) u120 120),Z2264,Z2264⟩⟩,⟨⟨(R Z193 u100 100),Z3550,Z6864,(R Z193 u100 100)⟩,⟨(R u52 Z1008 52),(R Z4474 u100 100),(R Z7732 u64 64),(R u52 Z1008 52)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5262 u79 79),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u104 Z2475 104),Z5966,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R u104 Z386 104),Z3773,Z7121,(R u104 Z386 104)⟩,⟨Z1171,(R Z4772 u79 79),Z1171,Z1171⟩,⟨(R u45 Z1879 45),(R Z5377 u100 100),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2714 113),Z6170,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4056 u79 79),(R Z7333 u88 88),(R u16 Z566 16)⟩,⟨Z1337,Z4869,Z1337,Z1337⟩,⟨Z2166,Z5526,Z2166,Z2166⟩,⟨Z2979,(R Z6460 u88 88),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3353,Z6759,(R u65 Z67 65)⟩,⟨Z930,Z4314,(R Z7641 u88 88),Z930⟩,⟨(R Z1464 u124 124),(R Z5203 u79 79),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2313 109),Z5719,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u14 Z264 14),Z3596,Z6914,(R u14 Z264 14)⟩,⟨(R u29 Z1056 29),Z4532,Z7778,(R u29 Z1056 29)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5286 u79 79) u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6014,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u14 Z465 14),Z3830,Z7156,(R u14 Z465 14)⟩,⟨Z1205,Z4794,Z1205,Z1205⟩,⟨(R u104 Z1954 104),(R Z5421 u100 100),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2779,Z6238,Z2779,Z2779⟩⟩,⟨⟨(R u16 Z583 16),Z4095,Z7390,(R u16 Z583 16)⟩,⟨Z1359,(R Z4926 u79 79),Z1359,Z1359⟩,⟨Z2186,(R Z5559 u103 103),Z2186,Z2186⟩,⟨(R u63 Z3011 63),Z6514,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3455,Z6802,(R u1 Z104 1)⟩,⟨Z967,(R Z4354 u120 120),(R (R Z7672 u64 64) u88 88),Z967⟩,⟨(R u93 Z1491 93),(R Z5223 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),Z5745,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z300,Z3665,Z6987,Z300⟩,⟨Z1109,(R Z4607 u120 120),Z7828,Z1109⟩,⟨Z1736,(R Z5317 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2553 113),Z6062,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3882,Z7210,(R Z506 u78 78)⟩,⟨Z1223,(R Z4816 u100 100),Z1223,Z1223⟩,⟨(R Z2002 u40 40),(R Z5454 u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2807 63),(R Z6356 u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z615,(R Z4203 u79 79),(R Z7509 u88 88),Z615⟩,⟨Z1390,Z4953,Z1390,Z1390⟩,⟨Z2217,Z5603,Z2217,Z2217⟩,⟨(R u60 (R u52 Z3066 52) 60),Z6564,(R u60 (R u52 Z3066 52) 60),(R u60 (R u52 Z3066 52) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3209,Z6648,(R u65 Z22 65)⟩,⟨(R u16 Z786 16),(R Z4235 u79 79),(R Z7568 u88 88),(R u16 Z786 16)⟩,⟨Z1415,Z5007,Z1415,Z1415⟩,⟨(R u60 Z2245 60),Z5654,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨Z172,Z3505,Z6832,Z172⟩,⟨(R u52 Z996 52),Z4426,Z7713,(R u52 Z996 52)⟩,⟨(R u93 Z1527 93),(R (R Z5248 u79 79) u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z5819 u103 103) u120 120),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩⟩,⟨⟨(R u16 Z355 16),Z3726,(R Z7056 u88 88),(R u16 Z355 16)⟩,⟨Z1148,(R Z4734 u79 79),Z1148,Z1148⟩,⟨Z1820,Z5358,Z1820,Z1820⟩,⟨(R u113 Z2617 113),Z6130,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z546,(R Z4012 u100 100),Z7274,Z546⟩,⟨Z1315,Z4850,Z1315,Z1315⟩,⟨Z2146,(R Z5490 u120 120),Z2146,Z2146⟩,⟨(R u113 Z2939 113),Z6432,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3321,Z6704,(R u1 Z39 1)⟩,⟨Z883,Z4270,Z7613,Z883⟩,⟨Z1440,Z5049,Z1440,Z1440⟩,⟨Z2281,(R Z5698 u120 120),Z2281,Z2281⟩⟩,⟨⟨(R u65 Z221 65),Z3566,Z6875,(R u65 Z221 65)⟩,⟨Z1023,Z4494,(R Z7740 u64 64),Z1023⟩,⟨(R u93 Z1580 93),(R (R Z5268 u79 79) u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2494 49),Z5980,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3799,Z7128,(R u1 Z408 1)⟩,⟨Z1187,(R (R Z4776 u79 79) u103 103),Z1187,Z1187⟩,⟨(R u109 Z1906 109),Z5388,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R Z6186 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z570 16),Z4065,(R Z7341 u88 88),(R u16 Z570 16)⟩,⟨Z1345,Z4883,Z1345,Z1345⟩,⟨Z2173,Z5533,Z2173,Z2173⟩,⟨Z2992,(R Z6478 u88 88),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3363,Z6769,(R u65 Z71 65)⟩,⟨Z934,Z4322,(R Z7647 u88 88),Z934⟩,⟨(R u29 Z1470 29),(R Z5209 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),(R Z5725 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z277,Z3619,Z6952,Z277⟩,⟨(R u93 Z1076 93),(R Z4539 u120 120),Z7787,(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5293 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z6022,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z475,Z3861,Z7168,Z475⟩,⟨Z1209,Z4800,Z1209,Z1209⟩,⟨(R u104 Z1963 104),(R Z5433 u100 100),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2783 u120 120),Z6254,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z594,(R Z4106 u120 120),Z7492,Z594⟩,⟨Z1368,(R Z4931 u79 79),Z1368,Z1368⟩,⟨Z2191,(R Z5564 u103 103),Z2191,Z2191⟩,⟨(R (R Z3046 u124 124) u127 127),Z6528,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3462,(R Z6806 u88 88),(R u65 Z118 65)⟩,⟨Z971,Z4374,(R (R Z7681 u64 64) u88 88),Z971⟩,⟨(R u93 Z1495 93),(R Z5228 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),(R (R Z5763 u100 100) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z314,Z3675,Z6994,Z314⟩,⟨Z1117,(R Z4631 u103 103),(R Z7832 u64 64),Z1117⟩,⟨Z1758,Z5322,Z1758,Z1758⟩,⟨(R u113 Z2557 113),Z6074,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3886,Z7217,(R Z510 u78 78)⟩,⟨Z1227,Z4821,Z1227,Z1227⟩,⟨(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R Z5460 u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6368,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4210 u79 79),Z7517,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1394,(R Z4962 u120 120),Z1394,Z1394⟩,⟨Z2223,(R Z5612 u100 100),Z2223,Z2223⟩,⟨(R (R u60 Z3075 60) u64 64),Z6576,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6680,(R u65 Z26 65)⟩,⟨(R u16 (R u14 Z790 14) 16),(R (R Z4239 u79 79) u120 120),(R (R Z7577 u64 64) u88 88),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u60 Z1420 60),(R (R Z5013 u100 100) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2251,Z5658,Z2251,Z2251⟩⟩,⟨⟨Z179,Z3528,Z6841,Z179⟩,⟨Z1000,Z4442,(R Z7717 u64 64),Z1000⟩,⟨(R u93 Z1533 93),(R Z5252 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),Z5845,(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩⟩,⟨⟨(R u16 Z361 16),Z3738,(R Z7095 u88 88),(R u16 Z361 16)⟩,⟨Z1155,(R Z4741 u100 100),Z1155,Z1155⟩,⟨Z1827,(R Z5365 u103 103),Z1827,Z1827⟩,⟨(R u60 (R u52 Z2646 52) 60),Z6142,(R u60 (R u52 Z2646 52) 60),(R u60 (R u52 Z2646 52) 60)⟩⟩,⟨⟨Z558,(R Z4033 u120 120),Z7285,Z558⟩,⟨Z1327,(R Z4855 u120 120),Z1327,Z1327⟩,⟨Z2156,(R Z5504 u120 120),Z2156,Z2156⟩,⟨(R u60 Z2949 60),Z6442,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3331,(R Z6712 u64 64),(R u1 Z43 1)⟩,⟨Z906,Z4278,Z7630,Z906⟩,⟨Z1445,(R Z5195 u79 79),Z1445,Z1445⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z5709 u100 100) u103 103),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3574,Z6879,(R u65 Z233 65)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z4514 u100 100),(R Z7753 u64 64),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1606,(R (R Z5272 u79 79) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z5990,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3813,Z7134,(R u65 Z440 65)⟩,⟨(R Z1196 u88 88),(R (R Z4780 u79 79) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1934,(R Z5399 u120 120),Z1934,Z1934⟩,⟨Z2751,Z6200,Z2751,Z2751⟩⟩,⟨⟨Z574,Z4078,Z7353,Z574⟩,⟨Z1350,(R Z4890 u120 120),Z1350,Z1350⟩,⟨Z2177,(R Z5538 u120 120),Z2177,Z2177⟩,⟨(R Z2996 u124 124),(R Z6488 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3385,Z6775,(R u1 Z90 1)⟩,⟨Z945,(R Z4332 u100 100),(R Z7655 u88 88),Z945⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5213 u79 79),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2321 109),Z5732,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z289,Z3639,(R Z6973 u88 88),Z289⟩,⟨(R u93 Z1088 93),(R (R Z4560 u100 100) u103 103),Z7792,(R u93 Z1088 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5299 u79 79) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u52 (R u49 Z2524 49) 52),Z6030,(R u52 (R u49 Z2524 49) 52),(R u52 (R u49 Z2524 49) 52)⟩⟩,⟨⟨Z483,Z3874,Z7181,Z483⟩,⟨Z1214,Z4804,Z1214,Z1214⟩,⟨Z1989,(R Z5439 u120 120),Z1989,Z1989⟩,⟨Z2787,Z6268,Z2787,Z2787⟩⟩,⟨⟨Z601,(R Z4190 u79 79),Z7498,Z601⟩,⟨Z1375,Z4938,Z1375,Z1375⟩,⟨Z2204,Z5579,Z2204,Z2204⟩,⟨(R (R Z3050 u124 124) u127 127),Z6542,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3467,Z6813,(R u65 Z128 65)⟩,⟨Z983,Z4387,(R Z7685 u88 88),Z983⟩,⟨(R u93 Z1499 93),(R Z5233 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5772 u100 100),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z321,Z3682,Z6999,Z321⟩,⟨Z1128,(R Z4643 u103 103),(R Z7847 u64 64),Z1128⟩,⟨(R Z1762 u100 100),Z5329,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u52 (R u49 Z2578 49) 52),Z6088,(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩⟩,⟨⟨Z519,(R Z3983 u79 79),(R Z7236 u88 88),Z519⟩,⟨(R u29 Z1261 29),Z4829,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2084 45),(R Z5466 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u52 Z2841 52),Z6386,(R u52 Z2841 52),(R u52 Z2841 52)⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),(R (R Z4215 u79 79) u100 100),Z7526,(R u16 (R u14 Z686 14) 16)⟩,⟨Z1401,Z4979,Z1401,Z1401⟩,⟨Z2230,Z5623,Z2230,Z2230⟩,⟨Z3158,Z6588,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z6688 u64 64),(R u65 Z30 65)⟩,⟨(R u16 Z797 16),(R Z4248 u79 79),Z7583,(R u16 Z797 16)⟩,⟨(R u60 Z1426 60),Z5024,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2257,(R (R Z5668 u100 100) u120 120),Z2257,Z2257⟩⟩,⟨⟨(R Z189 u100 100),Z3543,Z6849,(R Z189 u100 100)⟩,⟨(R u52 Z1004 52),(R Z4454 u120 120),Z7727,(R u52 Z1004 52)⟩,⟨(R u29 Z1555 29),(R (R Z5258 u79 79) u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2467,Z5954,Z2467,Z2467⟩⟩,⟨⟨(R u16 Z370 16),Z3759,(R Z7116 u88 88),(R u16 Z370 16)⟩,⟨Z1164,(R Z4768 u79 79),Z1164,Z1164⟩,⟨(R u52 Z1834 52),(R Z5369 u120 120),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u49 Z2682 49),Z6156,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z562,Z4042,Z7318,Z562⟩,⟨Z1332,(R Z4863 u100 100),Z1332,Z1332⟩,⟨Z2160,(R Z5517 u120 120),Z2160,Z2160⟩,⟨(R u60 Z2961 60),(R Z6450 u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3339,(R Z6747 u64 64),(R u65 Z63 65)⟩,⟨Z922,Z4294,(R Z7636 u88 88),Z922⟩,⟨Z1453,(R Z5199 u79 79),Z1453,Z1453⟩,⟨(R u45 Z2302 45),(R (R Z5713 u100 100) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u14 Z249 14),Z3585,Z6894,(R u14 Z249 14)⟩,⟨Z1042,Z4519,Z7764,Z1042⟩,⟨Z1645,(R Z5280 u79 79),Z1645,Z1645⟩,⟨(R u113 Z2511 113),Z6002,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3823,(R Z7144 u64 64),(R u65 Z452 65)⟩,⟨Z1200,Z4786,Z1200,Z1200⟩,⟨(R Z1947 u40 40),Z5410,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2769,Z6218,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z578 16),(R Z4084 u100 100),Z7365,(R u16 Z578 16)⟩,⟨Z1355,(R Z4899 u120 120),Z1355,Z1355⟩,⟨Z2182,(R Z5546 u100 100),Z2182,Z2182⟩,⟨(R u60 Z3003 60),Z6496,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3427,Z6795,(R u1 Z100 1)⟩,⟨Z958,(R Z4340 u103 103),(R (R Z7659 u64 64) u88 88),Z958⟩,⟨(R u93 Z1487 93),(R Z5217 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z5738,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z296,Z3645,(R Z6980 u88 88),Z296⟩,⟨Z1098,(R Z4583 u100 100),Z7824,Z1098⟩,⟨Z1723,(R (R Z5308 u79 79) u120 120),Z1723,Z1723⟩,⟨(R u49 Z2529 49),Z6050,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z499,Z3878,(R Z7203 u88 88),Z499⟩,⟨Z1219,(R Z4809 u120 120),Z1219,Z1219⟩,⟨Z1996,Z5445,Z1996,Z1996⟩,⟨(R u63 Z2801 63),(R Z6292 u64 64),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z611,(R Z4198 u79 79),(R Z7503 u88 88),Z611⟩,⟨Z1383,Z4945,Z1383,Z1383⟩,⟨Z2210,Z5593,Z2210,Z2210⟩,⟨(R u60 Z3056 60),Z6554,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨Z141,Z3491,(R Z6819 u88 88),Z141⟩,⟨Z988,Z4402,Z7690,Z988⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5238 u79 79),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2360 109),(R Z5781 u100 100),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z347 u79 79),Z3708,Z7017,(R Z347 u79 79)⟩,⟨Z1140,Z4676,(R Z7852 u64 64),Z1140⟩,⟨Z1788,(R Z5342 u100 100),Z1788,Z1788⟩,⟨(R u49 Z2589 49),Z6096,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z528,Z3992,Z7241,Z528⟩,⟨(R u93 Z1287 93),(R Z4834 u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),(R Z5473 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z6404 u88 88),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R (R Z4223 u79 79) u103 103),(R Z7538 u64 64),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1407,(R Z4987 u120 120),Z1407,Z1407⟩,⟨Z2236,Z5632,Z2236,Z2236⟩,⟨(R (R Z3182 u61 61) u64 64),Z6596,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3205,Z6638,(R u65 Z19 65)⟩,⟨(R u16 Z783 16),(R Z4230 u79 79),(R Z7560 u64 64),(R u16 Z783 16)⟩,⟨Z1412,(R Z4998 u120 120),Z1412,Z1412⟩,⟨Z2241,Z5645,Z2241,Z2241⟩⟩,⟨⟨Z165,Z3500,(R (R Z6828 u64 64) u88 88),Z165⟩,⟨(R u52 Z993 52),(R Z4408 u120 120),Z7698,(R u52 Z993 52)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5243 u79 79) u120 120),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2393 45),(R Z5803 u120 120),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3719,Z7029,(R (R Z352 u79 79) u103 103)⟩,⟨(R Z1145 u88 88),(R Z4696 u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5353 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2614 113),Z6118,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z536,Z4006,Z7255,Z536⟩,⟨Z1309,Z4844,Z1309,Z1309⟩,⟨Z2136,Z5479,Z2136,Z2136⟩,⟨(R u113 Z2928 113),Z6416,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,(R Z6698 u64 64),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4262,Z7593,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u60 Z1432 60),(R Z5038 u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2269,(R Z5685 u103 103),Z2269,Z2269⟩⟩,⟨⟨Z194,Z3551,Z6865,Z194⟩,⟨(R u52 Z1009 52),(R Z4482 u103 103),Z7734,(R u52 Z1009 52)⟩,⟨(R u29 Z1567 29),(R Z5263 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u104 Z2478 104),Z5968,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R u104 Z392 104),Z3774,Z7124,(R u104 Z392 104)⟩,⟨Z1172,(R Z4773 u79 79),Z1172,Z1172⟩,⟨(R u45 Z1886 45),(R (R Z5378 u100 100) u120 120),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2719 113),Z6172,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z567,Z4058,(R Z7334 u88 88),Z567⟩,⟨Z1342,Z4874,Z1342,Z1342⟩,⟨Z2170,Z5527,Z2170,Z2170⟩,⟨Z2989,(R Z6466 u88 88),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3355,Z6760,(R u65 Z68 65)⟩,⟨Z931,Z4315,(R (R Z7642 u64 64) u88 88),Z931⟩,⟨(R Z1465 u124 124),(R (R Z5204 u79 79) u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2314 109),Z5720,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u14 Z267 14),Z3613,Z6948,(R u14 Z267 14)⟩,⟨(R u29 Z1057 29),Z4534,Z7779,(R u29 Z1057 29)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5287 u79 79) u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6016,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u14 Z466 14),Z3840,Z7163,(R u14 Z466 14)⟩,⟨Z1206,(R Z4795 u120 120),Z1206,Z1206⟩,⟨Z1960,Z5422,Z1960,Z1960⟩,⟨Z2780,Z6242,Z2780,Z2780⟩⟩,⟨⟨(R u16 Z584 16),Z4098,Z7393,(R u16 Z584 16)⟩,⟨Z1360,(R (R Z4927 u79 79) u100 100),Z1360,Z1360⟩,⟨Z2187,(R Z5560 u103 103),Z2187,Z2187⟩,⟨(R u63 Z3018 63),Z6516,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3456,Z6803,(R u65 Z115 65)⟩,⟨Z968,(R Z4356 u120 120),(R Z7678 u88 88),Z968⟩,⟨(R u93 Z1492 93),(R Z5224 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),(R Z5748 u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z308,Z3671,Z6989,Z308⟩,⟨Z1111,Z4615,(R Z7829 u64 64),Z1111⟩,⟨Z1737,Z5318,Z1737,Z1737⟩,⟨(R u113 Z2554 113),Z6064,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3883,Z7212,(R Z507 u78 78)⟩,⟨Z1224,(R Z4818 u103 103),Z1224,Z1224⟩,⟨Z2003,Z5455,Z2003,Z2003⟩,⟨Z2810,Z6358,Z2810,Z2810⟩⟩,⟨⟨(R Z616 u80 80),(R Z4206 u79 79),(R Z7510 u88 88),(R Z616 u80 80)⟩,⟨Z1391,(R Z4956 u100 100),Z1391,Z1391⟩,⟨Z2219,(R Z5604 u120 120),Z2219,Z2219⟩,⟨(R u60 (R u52 Z3067 52) 60),(R Z6566 u64 64),(R u60 (R u52 Z3067 52) 60),(R u60 (R u52 Z3067 52) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6652 u64 64),(R u65 Z23 65)⟩,⟨(R u16 Z787 16),(R Z4236 u79 79),(R Z7571 u88 88),(R u16 Z787 16)⟩,⟨Z1416,(R Z5008 u120 120),Z1416,Z1416⟩,⟨Z2246,(R Z5655 u103 103),Z2246,Z2246⟩⟩,⟨⟨Z173,Z3506,Z6834,Z173⟩,⟨Z997,(R Z4430 u100 100),Z7714,Z997⟩,⟨(R u93 Z1528 93),(R Z5249 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2397 45),(R (R Z5824 u103 103) u120 120),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z356,Z3733,(R Z7083 u88 88),Z356⟩,⟨Z1149,Z4735,Z1149,Z1149⟩,⟨(R u52 Z1821 52),(R Z5359 u120 120),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2626 u116 116),Z6132,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z547,(R Z4018 u103 103),Z7275,Z547⟩,⟨Z1316,Z4852,Z1316,Z1316⟩,⟨Z2150,Z5492,Z2150,Z2150⟩,⟨Z2942,Z6434,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3325,(R Z6706 u64 64),(R u1 Z40 1)⟩,⟨Z894,Z4272,Z7625,Z894⟩,⟨Z1441,(R Z5052 u120 120),Z1441,Z1441⟩,⟨(R Z2291 u124 124),Z5700,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3569,Z6876,(R u65 Z226 65)⟩,⟨Z1029,(R Z4498 u120 120),Z7749,Z1029⟩,⟨(R u93 Z1581 93),(R (R (R Z5269 u79 79) u100 100) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),(R Z5982 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3800,Z7130,(R u1 Z420 1)⟩,⟨Z1192,(R Z4777 u79 79),Z1192,Z1192⟩,⟨(R u109 Z1917 109),(R Z5391 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2748,Z6194,Z2748,Z2748⟩⟩,⟨⟨(R u16 Z571 16),Z4066,Z7344,(R u16 Z571 16)⟩,⟨Z1347,Z4884,Z1347,Z1347⟩,⟨Z2174,(R Z5534 u103 103),Z2174,Z2174⟩,⟨(R Z2993 u124 124),(R Z6482 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3375,Z6770,Z87⟩,⟨Z936,Z4326,(R Z7648 u88 88),Z936⟩,⟨(R u29 Z1473 29),(R Z5210 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),(R Z5727 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z283,Z3620,Z6954,Z283⟩,⟨(R u93 Z1077 93),(R Z4540 u120 120),Z7788,(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5294 u79 79) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z6024,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u14 Z476 14),Z3866,(R Z7169 u64 64),(R u14 Z476 14)⟩,⟨Z1210,Z4801,Z1210,Z1210⟩,⟨(R u104 Z1966 104),Z5434,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2784 u120 120),Z6256,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z595,(R Z4107 u120 120),Z7494,Z595⟩,⟨Z1369,(R Z4932 u79 79),Z1369,Z1369⟩,⟨Z2197,(R Z5568 u120 120),Z2197,Z2197⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6532 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3463,Z6807,(R u65 Z125 65)⟩,⟨Z972,Z4378,(R Z7682 u88 88),Z972⟩,⟨(R u93 Z1496 93),(R Z5229 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z5764 u100 100) u103 103) u120 120),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z316,Z3677,Z6996,Z316⟩,⟨Z1118,(R (R Z4634 u103 103) u120 120),Z7844,Z1118⟩,⟨(R Z1759 u100 100),(R Z5323 u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2558 113),Z6076,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3974,Z7220,(R Z511 u78 78)⟩,⟨Z1254,(R Z4822 u120 120),Z1254,Z1254⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),Z5462,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6374,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4211 u79 79),Z7520,(R u16 (R u14 Z682 14) 16)⟩,⟨Z1395,(R Z4969 u100 100),Z1395,Z1395⟩,⟨Z2224,(R (R Z5613 u100 100) u120 120),Z2224,Z2224⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6582,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 (R Z3237 u61 61) 63),Z6682,(R u65 Z27 65)⟩,⟨(R u16 (R u14 Z791 14) 16),(R (R Z4240 u79 79) u120 120),Z7578,(R u16 (R u14 Z791 14) 16)⟩,⟨(R u60 Z1422 60),(R Z5016 u100 100),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2252 60),(R Z5659 u120 120),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z181,Z3531,Z6843,Z181⟩,⟨Z1001,Z4444,Z7724,Z1001⟩,⟨(R u93 Z1535 93),(R Z5253 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2435,(R Z5848 u120 120),Z2435,Z2435⟩⟩,⟨⟨(R u16 Z364 16),Z3739,(R Z7106 u64 64),(R u16 Z364 16)⟩,⟨Z1158,Z4745,Z1158,Z1158⟩,⟨(R u52 Z1828 52),Z5366,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2647 52),Z6144,(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4034 u120 120),(R Z7291 u64 64),(R Z559 u79 79)⟩,⟨Z1328,(R (R Z4860 u100 100) u103 103),Z1328,Z1328⟩,⟨Z2157,(R Z5511 u100 100),Z2157,Z2157⟩,⟨(R u60 Z2950 60),Z6444,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3333,Z6726,(R u1 Z44 1)⟩,⟨Z907,(R Z4282 u103 103),(R Z7631 u64 64),Z907⟩,⟨Z1447,(R Z5196 u79 79),Z1447,Z1447⟩,⟨(R u45 Z2297 45),(R Z5710 u100 100),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3575,(R Z6880 u64 64),(R u65 Z239 65)⟩,⟨(R Z1039 u116 116),(R Z4515 u100 100),Z7759,(R Z1039 u116 116)⟩,⟨(R u16 Z1623 16),(R (R (R Z5273 u79 79) u100 100) u120 120),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2508 113),Z5992,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3816,Z7138,(R u65 Z441 65)⟩,⟨(R Z1197 u88 88),(R Z4782 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1943,Z5401,Z1943,Z1943⟩,⟨Z2754,Z6206,Z2754,Z2754⟩⟩,⟨⟨Z575,Z4079,Z7355,Z575⟩,⟨Z1352,Z4892,Z1352,Z1352⟩,⟨Z2178,(R (R Z5543 u100 100) u103 103),Z2178,Z2178⟩,⟨Z2997,(R (R Z6490 u64 64) u88 88),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3392,(R Z6778 u64 64),(R u1 Z91 1)⟩,⟨Z953,Z4334,(R Z7656 u88 88),Z953⟩,⟨(R u93 Z1484 93),(R (R Z5214 u79 79) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z5733,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z292,Z3641,(R Z6975 u88 88),Z292⟩,⟨Z1091,(R Z4568 u100 100),(R Z7793 u64 64),Z1091⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5301 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u52 (R u49 Z2525 49) 52),Z6034,(R u52 (R u49 Z2525 49) 52),(R u52 (R u49 Z2525 49) 52)⟩⟩,⟨⟨Z488,Z3875,Z7183,Z488⟩,⟨Z1215,(R Z4805 u103 103),Z1215,Z1215⟩,⟨Z1990,Z5441,Z1990,Z1990⟩,⟨(R u63 Z2795 63),Z6274,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z605,(R Z4192 u79 79),Z7499,Z605⟩,⟨Z1380,Z4939,Z1380,Z1380⟩,⟨Z2205,(R Z5582 u120 120),Z2205,Z2205⟩,⟨(R Z3051 u127 127),Z6544,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3469,Z6815,(R u65 Z129 65)⟩,⟨Z984,Z4388,(R (R Z7686 u64 64) u88 88),Z984⟩,⟨Z1500,(R Z5235 u79 79),Z1500,Z1500⟩,⟨(R u109 Z2356 109),(R (R Z5775 u100 100) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z323,Z3684,Z7002,Z323⟩,⟨Z1131,Z4656,(R Z7848 u64 64),Z1131⟩,⟨Z1763,(R Z5330 u100 100),Z1763,Z1763⟩,⟨(R u52 (R u49 Z2579 49) 52),Z6090,(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩⟩,⟨⟨Z522,(R Z3984 u79 79),(R (R Z7237 u64 64) u88 88),Z522⟩,⟨(R u29 Z1267 29),Z4831,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2089 45),(R Z5468 u100 100),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2844,Z6396,Z2844,Z2844⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4218 u79 79),Z7527,(R u14 (R Z696 u13 13) 14)⟩,⟨Z1402,Z4980,Z1402,Z1402⟩,⟨Z2231,(R Z5627 u103 103),Z2231,Z2231⟩,⟨(R (R Z3179 u61 61) u64 64),Z6590,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3313 u124 124) u127 127),Z6690,(R u65 Z31 65)⟩,⟨(R u16 Z802 16),Z4254,Z7586,(R u16 Z802 16)⟩,⟨Z1427,(R Z5025 u120 120),Z1427,Z1427⟩,⟨(R u60 Z2258 60),(R Z5670 u100 100),(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R Z190 u100 100),Z3545,Z6851,(R Z190 u100 100)⟩,⟨(R u52 Z1005 52),(R Z4455 u120 120),Z7728,(R u52 Z1005 52)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5259 u79 79),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u104 Z2469 104),Z5958,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R Z376 u40 40),Z3762,(R (R Z7117 u64 64) u88 88),(R Z376 u40 40)⟩,⟨Z1165,(R Z4769 u79 79),Z1165,Z1165⟩,⟨(R u52 Z1838 52),(R Z5373 u100 100),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R Z2705 u61 61),Z6158,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R Z563 u79 79),Z4043,(R Z7320 u88 88),(R Z563 u79 79)⟩,⟨Z1333,(R (R Z4864 u100 100) u120 120),Z1333,Z1333⟩,⟨Z2162,Z5521,Z2162,Z2162⟩,⟨(R u60 Z2962 60),(R Z6454 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3341,Z6748,(R u65 Z64 65)⟩,⟨Z923,(R Z4298 u120 120),(R Z7638 u88 88),Z923⟩,⟨Z1456,(R (R Z5200 u79 79) u103 103),Z1456,Z1456⟩,⟨(R u45 Z2303 45),(R Z5715 u100 100),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u14 Z256 14),Z3589,Z6897,(R u14 Z256 14)⟩,⟨(R u29 Z1044 29),(R Z4523 u103 103),(R Z7765 u64 64),(R u29 Z1044 29)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5281 u79 79) u120 120),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),Z6004,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z455,Z3826,Z7153,Z455⟩,⟨Z1202,Z4787,Z1202,Z1202⟩,⟨(R Z1948 u40 40),(R Z5413 u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2770,Z6224,Z2770,Z2770⟩⟩,⟨⟨Z579,Z4087,(R Z7369 u64 64),Z579⟩,⟨Z1356,(R Z4921 u79 79),Z1356,Z1356⟩,⟨Z2183,(R (R Z5547 u100 100) u120 120),Z2183,Z2183⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6498,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3451,Z6797,(R u1 Z101 1)⟩,⟨Z959,Z4342,(R Z7668 u88 88),Z959⟩,⟨(R u93 Z1488 93),(R (R Z5218 u79 79) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),(R Z5739 u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3647,Z6982,(R Z297 u78 78)⟩,⟨Z1102,(R Z4584 u100 100),Z7825,Z1102⟩,⟨Z1729,Z5313,Z1729,Z1729⟩,⟨(R u49 Z2530 49),Z6052,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z500,Z3879,Z7204,Z500⟩,⟨Z1220,Z4811,Z1220,Z1220⟩,⟨(R Z1998 u40 40),Z5448,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2802 63),Z6350,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4199 u79 79),(R Z7505 u88 88),(R Z612 u80 80)⟩,⟨Z1384,Z4947,Z1384,Z1384⟩,⟨Z2211,(R Z5594 u120 120),Z2211,Z2211⟩,⟨(R u60 (R u52 Z3060 52) 60),Z6556,(R u60 (R u52 Z3060 52) 60),(R u60 (R u52 Z3060 52) 60)⟩⟩⟩,⟨⟨⟨Z161,Z3493,(R Z6820 u88 88),Z161⟩,⟨Z989,Z4404,Z7692,Z989⟩,⟨(R u29 Z1504 29),(R (R Z5239 u79 79) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),(R (R Z5784 u100 100) u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3710,Z7018,(R (R Z348 u79 79) u103 103)⟩,⟨Z1141,(R Z4679 u120 120),Z1141,Z1141⟩,⟨Z1789,Z5345,Z1789,Z1789⟩,⟨(R u49 Z2590 49),(R Z6100 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z529,Z3994,Z7243,Z529⟩,⟨(R u93 Z1292 93),(R Z4839 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z5474,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),Z6406,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R (R Z4224 u79 79) u103 103),Z7547,(R u16 (R u14 Z779 14) 16)⟩,⟨Z1408,Z4989,Z1408,Z1408⟩,⟨Z2237,Z5633,Z2237,Z2237⟩,⟨(R Z3183 u61 61),(R Z6598 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37671 ok37671)
