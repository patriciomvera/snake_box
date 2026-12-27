import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s33774 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 57349) (lf 57349)) (node (lf 59926672416781) (lf 109962840309806) (lf 59926672416781) (lf 59926672416781)) (node (lf 126457260597382) (lf 1130517867491098672) (lf 126457260597382) (lf 126457260597382)) (node (lf 7986815079) (lf 8707800048277673082928) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143932939) (lf 3482023) (lf 42333143932939) (lf 42333143932939)) (node (lf 12953460909) (lf 9371900851529957670964) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898132620) (lf 1130538760359821392) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7449976937)) (node (node (lf 117110136283283) (lf 7896026202248525037592) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 1044920335097200652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 47834326425623) (lf 1062950674377408520) (lf 47834326425623) (lf 47834326425623)) (lf 140204310192311)) (node (node (lf 221195) (lf 100067101294636) (lf 221195) (lf 221195)) (node (lf 16980091037) (lf 90170355646496) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 1153029266813255702) (lf 16980353237) (lf 16980353237)) (lf 3195139))) (node (node (node (lf 2483101701) (lf 3293509) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 109964048269376) (lf 130304007577741) (lf 130304007577741)) (node (lf 4899512329) (lf 1044936279022436408) (lf 4899512329) (lf 4899512329)) (node (lf 16577781959) (lf 8560181070686570725444) (lf 16577781959) (lf 16577781959))) (node (node (lf 13758734477) (lf 3391869) (lf 13758734477) (lf 13758734477)) (node (lf 31339638464533) (lf 85221546491912) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920488879407022094) (lf 1108015258624950299) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 7986913395)) (node (node (lf 1237015) (lf 112160655638556) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 1130504671069667342) (lf 12416639129) (lf 12416639129)) (node (lf 6510272585) (lf 1062963868517138440) (lf 6510272585) (lf 6510272585)) (lf 140753999036600)) (node (node (lf 990895282651873428) (lf 138550143057966) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1581121) (lf 138005219033120) (lf 1581121) (lf 1581121)) (node (lf 6510338081) (lf 1107986671322202144) (lf 6510338081) (lf 6510338081)) (lf 3490059))) (node (node (node (lf 1543577607) (lf 3457359) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060943) (lf 7527055302971760164908) (lf 61026184060943) (lf 61026184060943)) (node (lf 5167996939) (lf 1130531062973005892) (lf 5167996939) (lf 5167996939)) (node (lf 9224444023324234301610) (lf 8707800060372300988486) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11812323468) (lf 7379400274593406222360) (lf 11812323468) (lf 11812323468)) (node (lf 103915996881045) (lf 138001057775624) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704933395) (lf 882783596853706760) (lf 5704933395) (lf 5704933395)) (lf 16980549875)) (node (node (lf 7896026202252887867526) (lf 7895981168451274506268) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056381) (lf 828747553519894548) (lf 2056381) (lf 2056381)) (node (lf 104576584825608356753915930) (lf 1071934784021987342) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 139104664527069)) (node (node (lf 125906229502117) (lf 109964048269376) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151792) (lf 1130533259848810532) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1594336947366314084) (lf 1108013059601661984) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3490077))) (node (node (node (lf 1188963496369373188) (lf 3408225) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 131403384938639) (lf 9371810776238875213870) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 1130533262130511942) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298226494919463764140) (lf 1153051262549065832) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220629) (lf 138548666662936) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 138005219033096) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 127550328406024) (lf 117112149942421) (lf 117112149942421)) (lf 69826975031351)) (node (node (lf 1677893641) (lf 9298122869240100470812) (lf 1677893641) (lf 1677893641)) (node (lf 8389140541) (lf 140747891441684) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 7674584206371291693076) (lf 1810525) (lf 1810525)) (lf 9445881521099733975230)) (node (node (lf 126455515504774) (lf 117661971955796) (lf 126455515504774) (lf 126455515504774)) (node (lf 117111747289221) (lf 1062940781927301158) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 9002947946860493013028) (lf 7852564549) (lf 7852564549)) (lf 3440941)))) (node (node (node (node (lf 155659) (lf 3522875) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651620) (lf 139649654702126) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 4899528773) (lf 1130533260654116912) (lf 4899528773) (lf 4899528773)) (node (lf 7449927751) (lf 1153049059767681072) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887797112474035109892) (lf 3309941) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12282405043) (lf 9371864829330008408128) (lf 12282405043) (lf 12282405043)) (node (lf 7449747527) (lf 1071984265065775208) (lf 7449747527) (lf 7449747527)) (lf 7449944113)) (node (node (lf 99516071190661) (lf 8265006119719660945432) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515577) (lf 1071941932861472780) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 936856480001851400) (lf 135804653068487) (lf 135804653068487)) (lf 16577896633)) (node (node (lf 1286173) (lf 116559775957036) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 107762541953056) (lf 4362592303) (lf 4362592303)) (node (lf 16980353181) (lf 1044925280483049504) (lf 16980353181) (lf 16980353181)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (node (lf 6936768500368374268044) (lf 139650862661696) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874249) (lf 1071957876786708536) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 1153030369411907652) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 3506557) (lf 112711552966797) (lf 112711552966797)) (node (lf 93089501971846011145191444) (lf 85222083428360) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223433) (lf 140754334613612) (lf 6510223433) (lf 6510223433)) (lf 16577880275)) (node (node (lf 84023517546404981246148614) (lf 138548935098396) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953526425) (lf 1044920335231418382) (lf 12953526425) (lf 12953526425)) (node (lf 6510256153) (lf 1108015258624950280) (lf 6510256153) (lf 6510256153)) (lf 1007731)) (node (node (lf 53328528777241) (lf 109963242962996) (lf 53328528777241) (lf 53328528777241)) (node (lf 96716463925156082222497824) (lf 792723704772952100) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 12986944728738600452128) (lf 1071964470836232224) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3244301))) (node (node (node (lf 2617368583) (lf 3178841) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122169894) (lf 7896017206044386557996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772246155) (lf 1130534361507938372) (lf 15772246155) (lf 15772246155)) (node (lf 7315497005) (lf 1153049061244076102) (lf 7315497005) (lf 7315497005))) (node (node (lf 13960085644) (lf 9371648634557661675544) (lf 13960085644) (lf 13960085644)) (node (lf 9002857885867424759972) (lf 138001997414408) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 828743699054886920) (lf 16309215443) (lf 16309215443)) (lf 139104664576181)) (node (node (lf 13745439023113) (lf 7896071240443822080028) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056383) (lf 891797948303196180) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 675621310113693716) (lf 2056413) (lf 2056413)) (lf 9445872513899808129212)) (node (node (lf 125355869642884) (lf 123158187999296) (lf 125355869642884) (lf 125355869642884)) (node (lf 46734412161093) (lf 140754334023716) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 1108016358136594464) (lf 1925351) (lf 1925351)) (lf 3178789))) (node (node (node (lf 1188989885655097350) (lf 3539297) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 8781442908838841073806) (lf 9371909855430677545006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724082829) (lf 1130537660177088582) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 9076897092324469669996) (lf 8523735087) (lf 8523735087))) (node (node (lf 46732801122323) (lf 105563317338136) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802102669491) (lf 698140415009931276) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653364932) (lf 135247849324552) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 13798732086115580952630)) (node (node (lf 3825475609) (lf 1474612) (lf 3825475609) (lf 3825475609)) (node (lf 4094009373) (lf 747682760361295894) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 828744798566613014) (lf 6510321693) (lf 6510321693)) (lf 141304359002337)) (node (node (lf 11745468587) (lf 139652339056726) (lf 11745468587) (lf 11745468587)) (node (lf 1026932878649892996) (lf 1098969578946330662) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16443580645) (lf 9076861023945032040484) (lf 16443580645) (lf 16443580645)) (lf 3359023)))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 1204357) (lf 1204357)) (node (lf 130304007577771) (lf 116560312827956) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535120453641) (lf 1130537658700693552) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 1153052358302613552) (lf 6912794663) (lf 6912794663))) (node (node (lf 13758472331) (lf 3252619) (lf 13758472331) (lf 13758472331)) (node (lf 16308953267) (lf 8265105220901695832128) (lf 16308953267) (lf 16308953267)) (node (lf 7449698375) (lf 1108013062084804712) (lf 7449698375) (lf 7449698375)) (lf 7315529777)) (node (node (lf 117108525670533) (lf 9371900836136794882072) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953542169) (lf 140747891376140) (lf 35737953542169) (lf 35737953542169)) (node (lf 999917328870719638) (lf 140750642249736) (lf 999917328870719638) (lf 999917328870719638)) (lf 17248985321)) (node (node (lf 33537050976269) (lf 139649520484396) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341871) (lf 138004279394336) (lf 8523341871) (lf 8523341871)) (node (lf 8523620447) (lf 1071947978161569824) (lf 8523620447) (lf 8523620447)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 3375437) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 138551887888456) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035271) (lf 1130538758749208632) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108541542600) (lf 8781695121958818873412) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1215997189164187654) (lf 3408255) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 101716973740181) (lf 16844587016) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223437) (lf 1130538762373087342) (lf 6510223437) (lf 6510223437)) (lf 2007157)) (node (node (lf 100615582834823) (lf 98966515908636) (lf 100615582834823) (lf 100615582834823)) (node (lf 516147) (lf 1130534357884059662) (lf 516147) (lf 516147)) (node (lf 1549291054145536024) (lf 1044912086343483404) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 2056435)) (node (node (lf 1297089471455658008) (lf 138550545711156) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 11806208975238511067168) (lf 891802896575283236) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 123709958095056) (lf 1098987168514752544) (lf 123709958095056) (lf 123709958095056)) (lf 3195157))) (node (node (node (lf 4765048839) (lf 3342681) (lf 4765048839) (lf 4765048839)) (node (lf 105015240155303) (lf 9298023798844391161900) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388921869) (lf 1130538759554515012) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307900154029) (lf 1153052359779008582) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3422740499) (lf 98966247473176) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424645268) (lf 138004279394312) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933445) (lf 891795194289242120) (lf 5704933445) (lf 5704933445)) (lf 16443547861)) (node (node (lf 31338296188951) (lf 7822320292945868685340) (lf 31338296188951) (lf 31338296188951)) (node (lf 1400987) (lf 1044920335634071572) (lf 1400987) (lf 1400987)) (node (lf 2056415) (lf 828743699054985236) (lf 2056415) (lf 2056415)) (lf 14093884496544902529086)) (node (node (lf 1324087980348203014) (lf 117661166649416) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 11953940565910847266820) (lf 882796796832153638) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1876069) (lf 7674638258362913259556) (lf 1876069) (lf 1876069)) (lf 3309861))) (node (node (node (lf 2885804043) (lf 3211625) (lf 2885804043) (lf 2885804043)) (node (lf 1450033) (lf 7822284277342989189172) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 1044949473161969744) (lf 130306155323589) (lf 130306155323589)) (lf 140203773485231)) (node (node (lf 46732801187861) (lf 117657945423896) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 792718755963994124) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 1062940778772611080) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783975)) (node (node (lf 10268885140) (lf 1671244) (lf 10268885140) (lf 10268885140)) (node (lf 12953559213) (lf 1044920335768289302) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 1071939182068498454) (lf 8389369933) (lf 8389369933)) (lf 141304358772929)) (node (node (lf 15772016811) (lf 105564659515436) (lf 15772016811) (lf 15772016811)) (node (lf 5839069255) (lf 140754334040102) (lf 5839069255) (lf 5839069255)) (node (lf 15906676933) (lf 9076861025044543668262) (lf 15906676933) (lf 15906676933)) (lf 3391797)))) (node (node (node (node (lf 80273610948740) (lf 3178821) (lf 80273610948740) (lf 80273610948740)) (node (lf 97318390243469) (lf 116560447045686) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416069) (lf 1130511270958104632) (lf 5436416069) (lf 5436416069)) (node (lf 15638257831) (lf 8707800052675719594040) (lf 15638257831) (lf 15638257831))) (node (node (lf 11610988677) (lf 3449251) (lf 11610988677) (lf 11610988677)) (node (lf 64325255864371) (lf 96767426125872) (lf 64325255864371) (lf 64325255864371)) (node (lf 7449665551) (lf 1071986464089030764) (lf 7449665551) (lf 7449665551)) (lf 1657385143260282928)) (node (node (lf 7822230220957885309074) (lf 98966515908636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107974297) (lf 738675560569667598) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798001593970114710) (lf 1071965570347876360) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140753999134952)) (node (node (lf 103914386137229) (lf 109962840309806) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292335) (lf 134150821412896) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 1071953475719790624) (lf 15101321431) (lf 15101321431)) (lf 3227913))) (node (node (node (lf 13221798021) (lf 3490125) (lf 13221798021) (lf 13221798021)) (node (lf 26941189349391) (lf 138552156323916) (lf 26941189349391) (lf 26941189349391)) (node (lf 127556839325892) (lf 1130512371275055172) (lf 127556839325892) (lf 127556839325892)) (node (lf 15906726091) (lf 1153051260133146692) (lf 15906726091) (lf 15906726091))) (node (node (lf 11879440525) (lf 85772107743256) (lf 11879440525) (lf 11879440525)) (node (lf 103916265447589) (lf 137999849668616) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206733) (lf 140753864188020) (lf 15101206733) (lf 15101206733)) (lf 13724936101522781667380)) (node (node (lf 118209782145159) (lf 6641602571436743295004) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564861) (lf 738675560972320788) (lf 1564861) (lf 1564861)) (node (lf 761883) (lf 8781713105571002810380) (lf 761883) (lf 761883)) (lf 14020088513050675216444)) (node (node (lf 1315106069726666756) (lf 116560447045686) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 141300197695665) (lf 1130517866685792292) (lf 141300197695665) (lf 141300197695665)) (node (lf 140752589652176) (lf 1107999865461932064) (lf 140752589652176) (lf 140752589652176)) (lf 3375389))) (node (node (node (lf 11208417415) (lf 3490139) (lf 11208417415) (lf 11208417415)) (node (lf 131404458762415) (lf 7084360467899201519662) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132727140365) (lf 1130517868967493702) (lf 51132727140365) (lf 51132727140365)) (node (lf 1135037413930598604) (lf 9076861048134287851600) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14161191059) (lf 112160387203096) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 138004682096648) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852433429) (lf 101158828113928) (lf 7852433429) (lf 7852433429)) (lf 139104664461493)) (node (node (lf 3825410071) (lf 9298077833243826683932) (lf 3825410071) (lf 3825410071)) (node (lf 1548349) (lf 1071941933398343700) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 1062930883167911956) (lf 1728667) (lf 1728667)) (lf 141304358887615)) (node (node (lf 127005875364007) (lf 117661435084876) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 936839992360697894) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 7674737337554715590692) (lf 7047258149) (lf 7047258149)) (lf 3309863))) (node (node (node (lf 13624254603) (lf 3285391) (lf 13624254603) (lf 13624254603)) (node (lf 4362477613) (lf 7822338320538517733428) (lf 4362477613) (lf 4362477613)) (node (lf 130305886822541) (lf 1071971070926241872) (lf 130305886822541) (lf 130305886822541)) (lf 131407344877742)) (node (node (lf 99516071190675) (lf 7822194189957278826520) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642742935) (lf 891797947766325260) (lf 105015642742935) (lf 105015642742935)) (node (lf 7986667591) (lf 1044931877552914440) (lf 7986667591) (lf 7986667591)) (lf 16577781943)) (node (node (lf 12349284500) (lf 2064508) (lf 12349284500) (lf 12349284500)) (node (lf 12685058205) (lf 1098963531296833558) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 7305739397988488773654) (lf 15101305037) (lf 15101305037)) (lf 17248821441)) (node (node (lf 26941055131685) (lf 117659287601196) (lf 26941055131685) (lf 26941055131685)) (node (lf 127008023060679) (lf 1130511270421233712) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369543845) (lf 1153029268558086192) (lf 15369543845) (lf 15369543845)) (lf 3178809))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 155653) (lf 155653)) (node (lf 33538124849165) (lf 112161863598126) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035945575462789254) (lf 1044931880975925296) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7047274567) (lf 8781587024572645507120) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217674757) (lf 3178869) (lf 42334217674757) (lf 42334217674757)) (node (lf 105564995961004) (lf 7896107283534492270646) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854107422429315212) (lf 140754334384208) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449976913)) (node (node (lf 86321931657349) (lf 9297978751853001097240) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076626847213796245654) (lf 1130531059214909452) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 1071957873766367240) (lf 65426780905495) (lf 65426780905495)) (lf 9372058511608756486326)) (node (node (lf 1286299) (lf 105564659515436) (lf 1286299) (lf 1286299)) (node (lf 9298023808193998979228) (lf 91269867290656) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 14832803997) (lf 8707908120375079010326) (lf 14832803997) (lf 14832803997)) (lf 3219847))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 103915460010125) (lf 112163071557696) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259970569) (lf 1130531062167699512) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 8707755023276515573828) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049477) (lf 3416479) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864357) (lf 137998104625160) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712209) (lf 1108015261108060268) (lf 1712209) (lf 1712209)) (lf 16577896691)) (node (node (lf 47832446984211) (lf 116558702215196) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288703129) (lf 882790748645785614) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510272537) (lf 1062977062656868360) (lf 6510272537) (lf 6510272537)) (lf 140753864818872)) (node (node (lf 990895282651873420) (lf 139649654702126) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738222010401) (lf 17181138976) (lf 35738222010401) (lf 35738222010401)) (node (lf 53332689952801) (lf 891820483057057824) (lf 53332689952801) (lf 53332689952801)) (lf 3522827))) (node (node (node (lf 2617319431) (lf 3490127) (lf 2617319431) (lf 2617319431)) (node (lf 25841409253391) (lf 7379508371979579588652) (lf 25841409253391) (lf 25841409253391)) (node (lf 614411) (lf 1062957274601717828) (lf 614411) (lf 614411)) (node (lf 1941613) (lf 8707908146763358076998) (lf 1941613) (lf 1941613))) (node (node (lf 13959807116) (lf 7526974227183351070744) (lf 13959807116) (lf 13959807116)) (node (lf 134702859460773) (lf 107762541953032) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150867) (lf 675621309442588680) (lf 14430150867) (lf 14430150867)) (lf 16443662549)) (node (node (lf 963870386017198214) (lf 7379508363183486566428) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1564851) (lf 1130504671472320532) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 1107963581577822222) (lf 1827037) (lf 1827037)) (lf 9445872513900345131228)) (node (node (lf 125905692565637) (lf 112163071557696) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027620231119024) (lf 1071946881670430756) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892581) (lf 1071986461069115424) (lf 1892581) (lf 1892581)) (lf 3522845))) (node (node (node (lf 9740205143286557491204) (lf 3473761) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131404458745999) (lf 9371864819434403758126) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827885064449117683724) (lf 1071965573368102982) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413527748780) (lf 1153052362060709992) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 15944596496403) (lf 139648178307096) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407855638) (lf 17181138952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206597) (lf 129749620097032) (lf 134705007206597) (lf 134705007206597)) (lf 13798732086116386390102)) (node (node (lf 3825410069) (lf 9371909845535072895004) (lf 3825410069) (lf 3825410069)) (node (lf 4094074925) (lf 140754333892628) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 9003074038853966594068) (lf 6510321749) (lf 6510321749)) (lf 9445881521099197104318)) (node (node (lf 126456052375686) (lf 138552693194836) (lf 126456052375686) (lf 126456052375686)) (node (lf 125908377182341) (lf 1130533259983028262) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852564517) (lf 9076734923155465437220) (lf 7852564517) (lf 7852564517)) (lf 3457325)))) (node (node (node (node (lf 1161938600137375748) (lf 3350935) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 90673421238059478307651596) (lf 100067638165556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259987013) (lf 1071953478740197424) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 8781713125362212110384) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887797121270128132100) (lf 3342709) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12148170899) (lf 7896161332227578953792) (lf 12148170899) (lf 12148170899)) (node (lf 5436399631) (lf 1130534363923857512) (lf 5436399631) (lf 5436399631)) (lf 7449747505)) (node (node (lf 117108257235077) (lf 7822320290746845429784) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558581) (lf 1130534357749841932) (lf 35737953558581) (lf 35737953558581)) (node (lf 122609976533143) (lf 1044942872669356040) (lf 122609976533143) (lf 122609976533143)) (lf 17249001705)) (node (node (lf 18143888187405) (lf 117659287601196) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523358271) (lf 108862053597216) (lf 8523358271) (lf 8523358271)) (node (lf 1826911) (lf 1071946878649925664) (lf 1826911) (lf 1826911)) (lf 3416479))) (node (node (node (lf 4630683653) (lf 3260743) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486564) (lf 112163608428616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028745) (lf 1130534360702631992) (lf 7047028745) (lf 7047028745)) (node (lf 1621353597059760200) (lf 8560226106682844512324) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7527046286980775231620) (lf 3539325) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593337364) (lf 137998641561608) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 663625) (lf 1099009161364930670) (lf 663625) (lf 663625)) (lf 16577880243)) (node (node (lf 10256777044238889312262) (lf 139648446742556) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 864792845495992472) (lf 1130531059349127182) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510157849) (lf 140753326931976) (lf 6510157849) (lf 6510157849)) (lf 1007723)) (node (node (lf 53330676293661) (lf 112162266251316) (lf 53330676293661) (lf 53330676293661)) (node (lf 11806208975238779568176) (lf 828752501791981604) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345490641) (lf 1107993268392067104) (lf 141302345490641) (lf 141302345490641)) (lf 3162383))) (node (node (node (lf 4764852231) (lf 3211609) (lf 4764852231) (lf 4764852231)) (node (lf 91277957943850287122169870) (lf 9297969755648862617644) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128656552321162) (lf 1098986071620747332) (lf 128656552321162) (lf 128656552321162)) (node (lf 68726792233005) (lf 8781713137456840015942) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1204243) (lf 1245208) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 114359611817992) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 1044916484389896200) (lf 14430134419) (lf 14430134419)) (lf 16980549861)) (node (node (lf 31337759301653) (lf 9298023790048298139676) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466539) (lf 1130512368053829652) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 738671705165398036) (lf 1810587) (lf 1810587)) (lf 9335178535360133824700)) (node (node (lf 125356406513796) (lf 138551351017536) (lf 125356406513796) (lf 125356406513796)) (node (lf 55531042086981) (lf 792724804284579878) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 1108019656671526944) (lf 1990887) (lf 1990887)) (lf 3195173))) (node (node (node (lf 1188989885655097348) (lf 3162467) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 8781505959783715651726) (lf 9372080992216517935150) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886871749) (lf 1107994370387132486) (lf 130305886871749) (lf 130305886871749)) (node (lf 909359) (lf 1153056760375722092) (lf 909359) (lf 909359))) (node (node (lf 29139004497941) (lf 109961363914776) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091751) (lf 85221546655756) (lf 105015777091751) (lf 105015777091751)) (node (lf 990909030104334484) (lf 17180131336) (lf 990909030104334484) (lf 990909030104334484)) (lf 17114783987)) (node (node (lf 3825410057) (lf 1490998) (lf 3825410057) (lf 3825410057)) (node (lf 8389107757) (lf 792718756635082774) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 891795194289324054) (lf 6241820749) (lf 6241820749)) (lf 141304359002305)) (node (node (lf 11611234443) (lf 139654889193596) (lf 11611234443) (lf 11611234443)) (node (lf 1026937276696404100) (lf 1107976778201088038) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15638241477) (lf 1153051257985663012) (lf 15638241477) (lf 15638241477)) (lf 3408175)))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 1138823) (lf 1138823)) (node (lf 130303739125925) (lf 117659824472116) (lf 130303739125925) (lf 130303739125925)) (node (lf 7047028807) (lf 1107982275759226928) (lf 7047028807) (lf 7047028807)) (node (lf 16040927463) (lf 1153029269094957112) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049483) (lf 3277175) (lf 95118293049483) (lf 95118293049483)) (node (lf 1089971177462849682) (lf 7822338331533634011208) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5033746447) (lf 1130538761970434152) (lf 5033746447) (lf 5033746447)) (lf 7047094321)) (node (node (lf 117110136348821) (lf 1277980) (lf 117110136348821) (lf 117110136348821)) (node (lf 1405154423445291032) (lf 140754333827084) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1108007568553951382) (lf 936857579513495560) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17248985273)) (node (node (lf 85837127663781805736280084) (lf 98967723868206) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953575607) (lf 129752774836256) (lf 12953575607) (lf 12953575607)) (node (lf 778327) (lf 1107976775717404704) (lf 778327) (lf 778327)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 3391821) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 139651399532616) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035269) (lf 140749837656120) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 9076843027138708570180) (lf 1925227) (lf 1925227))) (node (node (lf 11745222795) (lf 3441023) (lf 11745222795) (lf 11745222795)) (node (lf 99517816152213) (lf 90170355646472) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223433) (lf 140753461534830) (lf 6510223433) (lf 6510223433)) (lf 68727329169461)) (node (node (lf 118207768879239) (lf 105563585773596) (lf 118207768879239) (lf 118207768879239)) (node (lf 516139) (lf 1107970730014720014) (lf 516139) (lf 516139)) (node (lf 1549291054011318296) (lf 1071933684510359564) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 2056427)) (node (node (lf 1297089473536073752) (lf 139650057355316) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 11806208974138999439392) (lf 1130512369127571492) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 140752589668572) (lf 1107994367903711264) (lf 140752589668572) (lf 140752589668572)) (lf 3162391))) (node (node (node (lf 10134610055) (lf 3359067) (lf 10134610055) (lf 10134610055)) (node (lf 97318524477583) (lf 7527172396562072010796) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132727140421) (lf 140750642962500) (lf 51132727140421) (lf 51132727140421)) (node (lf 139104127590605) (lf 8707908152260916215888) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 82814444134824463330082835) (lf 100065759117336) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1499191) (lf 129752774836232) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 936831191234035720) (lf 46734814781461) (lf 46734814781461)) (lf 16443547829)) (node (node (lf 2214797335) (lf 9371846795140289593372) (lf 2214797335) (lf 2214797335)) (node (lf 2056363) (lf 1130531059751780372) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 891794094777696276) (lf 1826971) (lf 1826971)) (lf 14093884496544902398014)) (node (node (lf 1324114368627269638) (lf 138551887888456) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 11953940565911115702276) (lf 1130511269750145062) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7315726437) (lf 7674674287159932289060) (lf 7315726437) (lf 7315726437)) (lf 3326245))) (node (node (node (lf 80396297311661228071944203) (lf 3260777) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 35737416622125) (lf 7896071253637961613364) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724033677) (lf 1130531063778312272) (lf 114912724033677) (lf 114912724033677)) (lf 140203773452463)) (node (node (lf 83418980840614172431630340) (lf 138548666662936) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669479) (lf 1130500272888872972) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653250196) (lf 828759092217905160) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17114783959)) (node (node (lf 101165338640532) (lf 1736788) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559197) (lf 1130531059885998102) (lf 12953559197) (lf 12953559197)) (node (lf 6241755165) (lf 1107967979624333334) (lf 6241755165) (lf 6241755165)) (lf 17249050849)) (node (node (lf 15771984011) (lf 109962706092076) (lf 15771984011) (lf 15771984011)) (node (lf 6912811079) (lf 828759098861748272) (lf 6912811079) (lf 6912811079)) (node (lf 15906676901) (lf 7305793455477668479024) (lf 15906676901) (lf 15906676901)) (lf 3424565)))) (node (node (node (node (lf 1089541) (lf 3195205) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 117659958689846) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874309) (lf 891813891691561016) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 8781587028970692018232) (lf 16577847527) (lf 16577847527))) (node (node (lf 13758472325) (lf 3187075) (lf 13758472325) (lf 13758472325)) (node (lf 29140480991253) (lf 107762542403652) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322920488879407054918) (lf 1130534364192292972) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 1657385142991847472)) (node (node (lf 7822230218758660702340) (lf 100066027552796) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639157) (lf 747682759824424974) (lf 12416639157) (lf 12416639157)) (node (lf 6510272597) (lf 1107994367903711240) (lf 6510272597) (lf 6510272597)) (lf 1153056760913526968)) (node (node (lf 121506572181645) (lf 112161863598126) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325175) (lf 135247849324571) (lf 17114325175) (lf 17114325175)) (node (lf 17114603743) (lf 1107982273275625504) (lf 17114603743) (lf 17114603743)) (lf 3260681))) (node (node (node (lf 882795696851353733) (lf 3539277) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 34637904994343) (lf 117661971955796) (lf 34637904994343) (lf 34637904994343)) (node (lf 127557309112518) (lf 936856485035114564) (lf 127557309112518) (lf 127557309112518)) (node (lf 15906726059) (lf 1153052359644790852) (lf 15906726059) (lf 15906726059))) (node (node (lf 14026924173) (lf 85772107743256) (lf 14026924173) (lf 14026924173)) (node (lf 101716973625493) (lf 96767425511432) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206729) (lf 140754334679156) (lf 15101206729) (lf 15101206729)) (lf 13724904574675183108148)) (node (node (lf 819738705199775878) (lf 7379472334386467536924) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1548467) (lf 747682760227078164) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 9076861010750892507148) (lf 778315) (lf 778315)) (lf 14020088513050138345532)) (node (node (lf 1315106070263537668) (lf 117659958689846) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 869299194305118384) (lf 1044925283906158628) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 843877) (lf 1062977062656868384) (lf 843877) (lf 843877)) (lf 3391773))) (node (node (node (lf 13355901063) (lf 3539291) (lf 13355901063) (lf 13355901063)) (node (lf 131403519221903) (lf 7896026214343152943150) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162573) (lf 1044943975603830854) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598572) (lf 1153051260938453072) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12013723795) (lf 116558433779736) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 134150821412872) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 107756703186952) (lf 64327135043605) (lf 64327135043605)) (lf 139104664330421)) (node (node (lf 18143619751945) (lf 7896161312436369653788) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362575925) (lf 1130534358286712852) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 1071938082556870676) (lf 2056395) (lf 2056395)) (lf 140203773386943)) (node (node (lf 127005875298439) (lf 123158993305676) (lf 127005875298439) (lf 127005875298439)) (node (lf 125908377215173) (lf 1130517866820010022) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 8560226089090658467876) (lf 7852630117) (lf 7852630117)) (lf 3326247))) (node (node (node (lf 13624270987) (lf 3375473) (lf 13624270987) (lf 13624270987)) (node (lf 106114751783085) (lf 9298077846437966217268) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132676) (lf 1130534362313244752) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139654017663150)) (node (node (lf 117108257235091) (lf 9297933715856727310360) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968320663) (lf 1130512367516958732) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839052823) (lf 140749299908616) (lf 5839052823) (lf 5839052823)) (lf 16577650871)) (node (node (lf 1269787) (lf 2080894) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 1107970730551590934) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 7674674279463350894614) (lf 16980386013) (lf 16980386013)) (lf 1157564759124213952)) (node (node (lf 24741897609229) (lf 138550008840236) (lf 24741897609229) (lf 24741897609229)) (node (lf 118210990497927) (lf 891809493645049904) (lf 118210990497927) (lf 118210990497927)) (node (lf 9003074085041038983332) (lf 8560181059691454447664) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211577))))) (node (node (node (node (node (lf 90119) (lf 3473723) (lf 90119) (lf 90119)) (node (lf 59926403915789) (lf 116559910174766) (lf 59926403915789) (lf 59926403915789)) (node (lf 126458200121478) (lf 1130531061630828592) (lf 126458200121478) (lf 126458200121478)) (node (lf 7047274535) (lf 8707908134668730171440) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217805837) (lf 3195253) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 7822338327135587500096) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 1062977065811017832) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7449976881)) (node (node (lf 99516339658901) (lf 7822284261949826400280) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651826838) (lf 1062934733606715404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 140749836845064) (lf 135804116164807) (lf 135804116164807)) (lf 17249001717)) (node (node (lf 1269907) (lf 109962706092076) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 96767425511456) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 9076861016248450646038) (lf 16980353229) (lf 16980353229)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 3162439) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884133) (lf 116561118134336) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047094345) (lf 1062950677531951160) (lf 7047094345) (lf 7047094345)) (node (lf 15503777959) (lf 8781541999571487998020) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093893) (lf 3441021) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864341) (lf 85221680726024) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223437) (lf 1108015258960576620) (lf 6510223437) (lf 6510223437)) (lf 16443662547)) (node (node (lf 10256632912558071889926) (lf 117658213859356) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12953526453) (lf 891797947900542990) (lf 12953526453) (lf 12953526453)) (node (lf 5839069209) (lf 1071984262045827080) (lf 5839069209) (lf 5839069209)) (lf 1024123)) (node (node (lf 8117414155484147122316) (lf 100067638165556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738221944865) (lf 17181925408) (lf 35738221944865) (lf 35738221944865)) (node (lf 53332555735073) (lf 936856480001851424) (lf 53332555735073) (lf 53332555735073)) (lf 3178765))) (node (node (node (lf 4764803079) (lf 3539279) (lf 4764803079) (lf 4764803079)) (node (lf 34637770711055) (lf 7527082324569524437036) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772262603) (lf 1130533261996294212) (lf 15772262603) (lf 15772262603)) (node (lf 8389501005) (lf 8781695123058330501190) (lf 8389501005) (lf 8389501005))) (node (node (lf 114361021612172) (lf 7822122132363240767512) (lf 114361021612172) (lf 114361021612172)) (node (lf 134702322458773) (lf 138001863180296) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309199059) (lf 81366008102920) (lf 16309199059) (lf 16309199059)) (lf 16443662517)) (node (node (lf 963870385950048390) (lf 7379562406379015110684) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564843) (lf 882790749048438804) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 7674584203072756809742) (lf 1810643) (lf 1810643)) (lf 9445872513900345131196)) (node (node (lf 98967590576260) (lf 116561118134336) (lf 98967590576260) (lf 98967590576260)) (node (lf 1153027620096901296) (lf 1098968479434702884) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925349) (lf 1108015258624950304) (lf 1925349) (lf 1925349)) (lf 3211553))) (node (node (node (lf 1188989884648439812) (lf 3490145) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7010555477762724118670) (lf 7896161322331974303790) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947084) (lf 1130534361642156102) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 9076870070726705397868) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465171) (lf 98966247473176) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107957927) (lf 17181925384) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 130849265942536) (lf 121510330671253) (lf 121510330671253)) (lf 13798732086116386258998)) (node (node (lf 31338296188937) (lf 1409068) (lf 31338296188937) (lf 31338296188937)) (node (lf 4094074909) (lf 85222217744406) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 9076861015148939018260) (lf 6510321741) (lf 6510321741)) (lf 9408965512754617893054)) (node (node (lf 1035927981531652230) (lf 139652204838996) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1026937276964864197) (lf 1071947981182058534) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6778560549) (lf 1153035864822644772) (lf 6778560549) (lf 6778560549)) (lf 3506477)))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 105565196386356) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 1130534360165761072) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 9076861030542101807152) (lf 7986798663) (lf 7986798663))) (node (node (lf 10537246859) (lf 3162487) (lf 10537246859) (lf 10537246859)) (node (lf 16308936883) (lf 8265096213702441074752) (lf 16308936883) (lf 16308936883)) (node (lf 6376005647) (lf 1099005862830047336) (lf 6376005647) (lf 6376005647)) (lf 7315726417)) (node (node (lf 117110136316053) (lf 7896107267041817853976) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772813337) (lf 1098963530625744908) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116066455) (lf 1062957271447273480) (lf 135804116066455) (lf 135804116066455)) (lf 17249001657)) (node (node (lf 33537319477261) (lf 123156845821996) (lf 33537319477261) (lf 33537319477261)) (node (lf 4228309039) (lf 138001997414432) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 1107975676205760544) (lf 6510338135) (lf 6510338135)) (lf 3482023))) (node (node (node (lf 4630814725) (lf 3293511) (lf 4630814725) (lf 4630814725)) (node (lf 8707655931444491223180) (lf 116561655005256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455614661) (lf 1130537659237564472) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257865) (lf 1153035866970128452) (lf 15638257865) (lf 15638257865))) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 85222217662472) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 794705) (lf 1130537662861443182) (lf 794705) (lf 794705)) (lf 16309182643)) (node (node (lf 100615582834835) (lf 94568469331996) (lf 100615582834835) (lf 100615582834835)) (node (lf 516157) (lf 1062934733740933134) (lf 516157) (lf 516157)) (node (lf 12691792315561036808216) (lf 140753863868424) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 2072827)) (node (node (lf 53330676293657) (lf 116560312827956) (lf 53330676293657) (lf 53330676293657)) (node (lf 11806208975238779568160) (lf 882795697320525860) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 141302345474257) (lf 1044943972181000224) (lf 141302345474257) (lf 141302345474257)) (lf 3244303))) (node (node (node (lf 2617434119) (lf 3277145) (lf 2617434119) (lf 2617434119)) (node (lf 97318524510375) (lf 7379562415175108132908) (lf 97318524510375) (lf 97318524510375)) (node (lf 1679437) (lf 1130537660042870852) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 9076861042636729712710) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1543675923) (lf 94568200896536) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 138002668584968) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1089988771796639890) (lf 82465519747080) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16980549845)) (node (node (lf 1677910037) (lf 9371810766343270563868) (lf 1677910037) (lf 1677910037)) (node (lf 1466523) (lf 936833944576983060) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 747678904554356756) (lf 1827027) (lf 1827027)) (lf 2089087)) (node (node (lf 1026919682631049348) (lf 139650862661696) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11953868503918762827780) (lf 1130500274633703462) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1990891) (lf 140753998102560) (lf 1990891) (lf 1990891)) (lf 3227941))) (node (node (node (lf 1138699) (lf 3195235) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715618958) (lf 7379562419573154644020) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886871693) (lf 1130538759688732742) (lf 130305886871693) (lf 130305886871693)) (lf 8523735143)) (node (node (lf 46731190542357) (lf 112160387203096) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091735) (lf 738675560435449868) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269653364884) (lf 936838887815544840) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16577880279)) (node (node (lf 101715094462613) (lf 1572928) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107741) (lf 882790749182656534) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 936831191234117654) (lf 8389369941) (lf 8389369941)) (lf 17249067233)) (node (node (lf 15772000427) (lf 95669054717996) (lf 15772000427) (lf 15772000427)) (node (lf 1026937276964839556) (lf 1130538757541249062) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638241445) (lf 1153029267886997542) (lf 15638241445) (lf 15638241445)) (lf 3457327)))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 130303739125901) (lf 105565330604086) (lf 130303739125901) (lf 130303739125901)) (node (lf 4899528713) (lf 140749300785200) (lf 4899528713) (lf 4899528713)) (node (lf 16577798375) (lf 8707755016679445807160) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093899) (lf 3309943) (lf 112710479093899) (lf 112710479093899)) (node (lf 1482805) (lf 9371909869724328706120) (lf 1482805) (lf 1482805)) (node (lf 7449862215) (lf 140753058881640) (lf 7449862215) (lf 7449862215)) (lf 1657385143260479568)) (node (node (lf 6641530511650192507012) (lf 94568469331996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1405158271937331224) (lf 698139315632504846) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1108003719927611542) (lf 1044943972181000200) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16443580601)) (node (node (lf 85837127663781805736280076) (lf 100067235512366) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953575599) (lf 130852286480416) (lf 12953575599) (lf 12953575599)) (node (lf 8523604055) (lf 936845484885409824) (lf 8523604055) (lf 8523604055)) (lf 3178761))) (node (node (node (lf 11074183301) (lf 3440973) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 116561923440716) (lf 1433647) (lf 1433647)) (node (lf 114362699792580) (lf 140754334187576) (lf 114362699792580) (lf 114362699792580)) (node (lf 7449976939) (lf 1153049061109858372) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222791) (lf 3473791) (lf 11745222791) (lf 11745222791)) (node (lf 134702322573477) (lf 137999715434504) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 140754334629998) (lf 123709085556937) (lf 123709085556937)) (lf 13724936101522781798484)) (node (node (lf 118209782161559) (lf 112160655638556) (lf 118209782161559) (lf 118209782161559)) (node (lf 417835) (lf 140754333843470) (lf 417835) (lf 417835)) (node (lf 778333) (lf 1107962482066194444) (lf 778333) (lf 778333)) (lf 2072701)) (node (node (lf 1351717) (lf 105565330604086) (lf 1351717) (lf 1351717)) (node (lf 141300197744825) (lf 936838892849070116) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942032) (lf 1044949469739221024) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3277079))) (node (node (node (lf 11208351879) (lf 3391835) (lf 11208351879) (lf 11208351879)) (node (lf 131403519221927) (lf 7822320301741961707564) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928820162629) (lf 140754334285892) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 8781695128555888640080) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10134659219) (lf 105563317338136) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 138004547862536) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852433477) (lf 1071939182068416520) (lf 7852433477) (lf 7852433477)) (lf 16443416757)) (node (node (lf 31337759301641) (lf 7822338307344378200092) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056347) (lf 1062934734143586324) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 936830091722489876) (lf 1728715) (lf 1728715)) (lf 14093884496544365527102)) (node (node (lf 1324114369164140550) (lf 139651399532616) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 117111747322053) (lf 891803996086911014) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 7674728330355460833316) (lf 7852597349) (lf 7852597349)) (lf 3162407))) (node (node (node (lf 9597722763) (lf 3309929) (lf 9597722763) (lf 9597722763)) (node (lf 3288719405) (lf 9371810779537410097204) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323533) (lf 1062963871671484496) (lf 130306155323533) (lf 130306155323533)) (lf 139654017663206)) (node (node (lf 83418980840616371656237060) (lf 139648178307096) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 135802102669463) (lf 828747552983023628) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 882802288551657480) (lf 1761367) (lf 1761367)) (lf 17114783927)) (node (node (lf 101165338640532) (lf 1753174) (lf 101165338640532) (lf 101165338640532)) (node (lf 16980123837) (lf 1062934734277804054) (lf 16980123837) (lf 16980123837)) (node (lf 8389369885) (lf 140747554947094) (lf 8389369885) (lf 8389369885)) (lf 17249050817)) (node (node (lf 1053937981860438154) (lf 112161729380396) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 4899528711) (lf 1130504673351368752) (lf 4899528711) (lf 4899528711)) (node (lf 16443547845) (lf 8560172052492199690288) (lf 16443547845) (lf 16443547845)) (lf 3408183)))) (node (node (node (node (lf 872488965) (lf 3227973) (lf 872488965) (lf 872488965)) (node (lf 103915728511117) (lf 138550679928886) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120437257) (lf 1130512370469748792) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 9076861034940148318264) (lf 16040911047) (lf 16040911047))) (node (node (lf 11611119757) (lf 3219847) (lf 11611119757) (lf 11611119757)) (node (lf 64324987412517) (lf 129752774959212) (lf 64324987412517) (lf 64324987412517)) (node (lf 12322848423588385046542) (lf 1099008061853302892) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 1657384043480219696)) (node (node (lf 7822230220957683957892) (lf 105563585773596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288719513) (lf 792718756098211854) (lf 106115288719513) (lf 106115288719513)) (node (lf 5839167561) (lf 140750776483848) (lf 5839167561) (lf 5839167561)) (lf 140753999134904)) (node (node (lf 846763051944411276) (lf 116559910174766) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114325167) (lf 135250333057056) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 1062950674377408544) (lf 17114587351) (lf 17114587351)) (lf 3293449))) (node (node (node (lf 1105927) (lf 3359055) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 138552693194836) (lf 26941189316623) (lf 26941189316623)) (node (lf 127557309112516) (lf 1130517868833275972) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040943819) (lf 1153055658179723332) (lf 16040943819) (lf 16040943819))) (node (node (lf 14027202703) (lf 6346382606463792283672) (lf 14027202703) (lf 14027202703)) (node (lf 134702591025317) (lf 138000520839176) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734856) (lf 140753998405750) (lf 123159329734856) (lf 123159329734856)) (lf 112434676543674628493180980)) (node (node (lf 963853893275631750) (lf 7527046286976412385308) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548459) (lf 1130494775867523092) (lf 1548459) (lf 1548459)) (node (lf 1007711) (lf 1153051256375050252) (lf 1007711) (lf 1007711)) (lf 114852565098911132447113276)) (node (node (lf 10773348927599370608644) (lf 138550679928886) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 9445602264933595545776) (lf 1130531060825522212) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 942181) (lf 1071984262045827104) (lf 942181) (lf 942181)) (lf 3440925))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 9371765740242601426990) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551661581) (lf 1130531063107223622) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 8781713156148537688168) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161207443) (lf 117657945423896) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508503) (lf 138005084798984) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726246480931749908) (lf 108856349032456) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9298262528114529304756)) (node (node (lf 2214797333) (lf 9298113862040845713436) (lf 2214797333) (lf 2214797333)) (node (lf 4362575917) (lf 1107970730417373204) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 1098959680723746836) (lf 1663131) (lf 1663131)) (lf 9445881521099734106334)) (node (node (lf 100067236438150) (lf 138552156323916) (lf 100067236438150) (lf 100067236438150)) (node (lf 117111478853765) (lf 1044926383417786406) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 8707800041680603316260) (lf 7315693637) (lf 7315693637)) (lf 3375405))) (node (node (node (lf 7453250302387237781643) (lf 3408241) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702701) (lf 7896161325630509187124) (lf 11879702701) (lf 11879702701)) (node (lf 8117504253868195217548) (lf 1098992668690514000) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139654017630382)) (node (node (lf 99516339626131) (lf 7379508360984463310872) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 936833944040112140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7986667543) (lf 891813885987192840) (lf 7986667543) (lf 7986667543)) (lf 140204310421719)) (node (node (lf 237595) (lf 95669054717996) (lf 237595) (lf 237595)) (node (lf 12684992669) (lf 140747891458070) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 8707691947592964833302) (lf 15101304989) (lf 15101304989)) (lf 3162371)) (node (node (lf 26941055082509) (lf 98967723868206) (lf 26941055082509) (lf 26941055082509)) (node (lf 126458200129735) (lf 1130512369932877872) (lf 126458200129735) (lf 126458200129735)) (node (lf 1892455) (lf 1153030368069730352) (lf 1892455) (lf 1892455)) (lf 3277113))))) (node (node (node (node (node (lf 155655) (lf 3506491) (lf 155655) (lf 155655)) (node (lf 90671650296583557193433100) (lf 138550143057966) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1646665) (lf 1062946279485440048) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 8781695110963702595632) (lf 7986864231) (lf 7986864231))) (node (node (lf 9887652997285959254020) (lf 3277173) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3691421747) (lf 9298077853035035983936) (lf 3691421747) (lf 3691421747)) (node (lf 6376005703) (lf 1130533264412213352) (lf 6376005703) (lf 6376005703)) (lf 7449944145)) (node (node (lf 117108525703317) (lf 7896071238244798824472) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653868811560468630) (lf 1130533258238197772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 891820483057057800) (lf 118211661586583) (lf 118211661586583)) (lf 16577896681)) (node (node (lf 1269899) (lf 112161729380396) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 101165472088096) (lf 4362592311) (lf 4362592311)) (node (lf 14832738461) (lf 936838887815544864) (lf 14832738461) (lf 14832738461)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 117660629778496) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416009) (lf 1130533261190987832) (lf 5436416009) (lf 5436416009)) (node (lf 9076870068535266164902) (lf 9076689904751377694788) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835717) (lf 3473789) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987297813) (lf 137998238859272) (lf 64324987297813) (lf 64324987297813)) (node (lf 663629) (lf 1130538762238869612) (lf 663629) (lf 663629)) (lf 16443662515)) (node (node (lf 10256777027746147745798) (lf 123155772080156) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416622745) (lf 936833944174329870) (lf 12416622745) (lf 12416622745)) (node (lf 6510256201) (lf 140753058463752) (lf 6510256201) (lf 6510256201)) (lf 1040507)) (node (node (lf 35736342732825) (lf 105565196386356) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737953509409) (lf 747687708499165220) (lf 35737953509409) (lf 35737953509409)) (node (lf 6510223393) (lf 1044942872669356064) (lf 6510223393) (lf 6510223393)) (lf 3195149))) (node (node (node (lf 1543626759) (lf 3424597) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 7822230229749414133804) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 1071964473856475204) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 9076843028238220197958) (lf 8389500973) (lf 8389500973))) (node (node (lf 13960085646) (lf 9297861658262689251352) (lf 13960085646) (lf 13960085646)) (node (lf 6936804533563976614036) (lf 108862053597192) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 792714901499052040) (lf 14295916691) (lf 14295916691)) (lf 139104664576213)) (node (node (lf 1253401) (lf 7822284264148849655836) (lf 1253401) (lf 1253401)) (node (lf 1564827) (lf 1130511268542185492) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 9076861011850404134926) (lf 1810635) (lf 1810635)) (lf 9445872513900345000124)) (node (node (lf 125356406571173) (lf 117660629778496) (lf 125356406571173) (lf 125356406571173)) (node (lf 1613893) (lf 140748495478820) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 140753326932000) (lf 1990885) (lf 1990885)) (lf 3244321))) (node (node (node (lf 9740205143286557491204) (lf 3514795) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8781505959783715651750) (lf 9371900848231422787630) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114897932) (lf 1098987171132375110) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1040495) (lf 1153052362329145452) (lf 1040495) (lf 1040495))) (node (node (lf 46731190509587) (lf 100065759117336) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107957911) (lf 698139315498287116) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 134148203479048) (lf 134704470204565) (lf 134704470204565)) (lf 13798700558169410289718)) (node (node (lf 2214797321) (lf 1425454) (lf 2214797321) (lf 2214797321)) (node (lf 8389107765) (lf 738675561106538518) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 792716001010778134) (lf 8389402717) (lf 8389402717)) (lf 17249067261)) (node (node (lf 3154485291) (lf 138552827412566) (lf 3154485291) (lf 3154485291)) (node (lf 954875284611965060) (lf 1130534359494672422) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15906709733) (lf 8707908128071660404772) (lf 15906709733) (lf 15906709733)) (lf 3522861)))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 109963242962996) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416071) (lf 1098975076504469552) (lf 5436416071) (lf 5436416071)) (node (lf 7986798631) (lf 1153051258790969392) (lf 7986798631) (lf 7986798631))) (node (node (lf 11610988683) (lf 3211639) (lf 11610988683) (lf 11610988683)) (node (lf 12282388627) (lf 9371900858127027437632) (lf 12282388627) (lf 12282388627)) (node (lf 7449747471) (lf 1130537662458789992) (lf 7449747471) (lf 7449747471)) (lf 7315726385)) (node (node (lf 99516339626117) (lf 7822338305145354944536) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558553) (lf 1107970729880502284) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553951430) (lf 1071964470836232200) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16577798329)) (node (node (lf 51129505521677) (lf 138550008840236) (lf 51129505521677) (lf 51129505521677)) (node (lf 8523341879) (lf 127553751547936) (lf 8523341879) (lf 8523341879)) (node (lf 794719) (lf 1044926379994693664) (lf 794719) (lf 794719)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 3342663) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 117661166649416) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147973) (lf 1107986673805738040) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241481) (lf 8707908145663846449220) (lf 15638241481) (lf 15638241481))) (node (node (lf 3154239499) (lf 3383707) (lf 3154239499) (lf 3154239499)) (node (lf 101716973740197) (lf 137998775795720) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448841) (lf 1108016360619688046) (lf 5436448841) (lf 5436448841)) (lf 9224480056519836713138)) (node (node (lf 118207768879251) (lf 95667980976156) (lf 118207768879251) (lf 118207768879251)) (node (lf 499763) (lf 1071941932995690510) (lf 499763) (lf 499763)) (node (lf 1549285556453179416) (lf 8559955859918876213260) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 2089211)) (node (node (lf 1297071879269613592) (lf 117659824472116) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 11806208975238779502624) (lf 1130511269615927332) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1153045214564942032) (lf 1071965570347876384) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522835))) (node (node (node (lf 4764917767) (lf 3293529) (lf 4764917767) (lf 4764917767)) (node (lf 97318524510351) (lf 7822284272944942678060) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388921925) (lf 1107993270875504708) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127639725) (lf 1153051260267364422) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5570207763) (lf 95667712540696) (lf 5570207763) (lf 5570207763)) (node (lf 9002857884217955877012) (lf 127553751547912) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 828744798566531080) (lf 1744981) (lf 1744981)) (lf 16980549813)) (node (node (lf 18143619768329) (lf 7527172387765978988572) (lf 18143619768329) (lf 18143619768329)) (node (lf 2056371) (lf 1130517865612050452) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 792714901499150356) (lf 1827019) (lf 1827019)) (lf 14093884496544902529118)) (node (node (lf 1368103) (lf 112163608428616) (lf 1368103) (lf 1368103)) (node (lf 11953940561512800755716) (lf 1130504672680280102) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 133056612319460) (lf 7674593222366639472676) (lf 133056612319460) (lf 133056612319460)) (lf 3260709))) (node (node (node (lf 1006739467) (lf 3178857) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 7527136372163099492404) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301381) (lf 140754334302278) (lf 121510062301381) (lf 121510062301381)) (lf 8523735087)) (node (node (lf 46732801155093) (lf 116558433779736) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505339063) (lf 747682759690207244) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098995421161226388) (lf 140748494503944) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16577880247)) (node (node (lf 101165338640532) (lf 1638472) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559221) (lf 891797948437413910) (lf 12953559221) (lf 12953559221)) (node (lf 6241820701) (lf 1062931982679539734) (lf 6241820701) (lf 6241820701)) (lf 17249067201)) (node (node (lf 11745452171) (lf 98967589650476) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 140748629696550) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 8707908129171172032550) (lf 16443613413) (lf 16443613413)) (lf 3506479)))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 103915728511141) (lf 109963377180726) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259986953) (lf 882806692436803640) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 8560226100085774745656) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537246853) (lf 3342711) (lf 10537246853) (lf 10537246853)) (node (lf 31339638579237) (lf 8265096220299510841420) (lf 31339638579237) (lf 31339638579237)) (node (lf 6375923727) (lf 140754334580840) (lf 6375923727) (lf 6375923727)) (lf 1657385143260479536)) (node (node (lf 7822122132367603810436) (lf 95667980976156) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1405158271937314840) (lf 698140415144149006) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1108007568553853078) (lf 1062958370958917640) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17248886969)) (node (node (lf 85837127663780156267462668) (lf 105564793733166) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114341567) (lf 138004682096672) (lf 17114341567) (lf 17114341567)) (node (lf 1040479) (lf 1044931877552914464) (lf 1040479) (lf 1040479)) (lf 3211529))) (node (node (node (lf 13221666949) (lf 3457357) (lf 13221666949) (lf 13221666949)) (node (lf 26941189349415) (lf 117661435084876) (lf 26941189349415) (lf 26941189349415)) (node (lf 1044949476249747652) (lf 891820488761327684) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040960235) (lf 9076861041537218084932) (lf 16040960235) (lf 16040960235))) (node (node (lf 95667109314694) (lf 3539327) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322573461) (lf 91269867290632) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027432137) (lf 1108019659154571380) (lf 14027432137) (lf 14027432137)) (lf 13724936101522781798452)) (node (node (lf 118209782145171) (lf 116558702215196) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178124558540946620442) (lf 698140415546802196) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761931) (lf 7674584201973245181964) (lf 761931) (lf 761931)) (lf 14020088513050675347516)) (node (node (lf 1315079681447600132) (lf 112162400469046) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 106115557171377) (lf 936838890701586468) (lf 106115557171377) (lf 106115557171377)) (node (lf 140752589668560) (lf 1071971067906097184) (lf 140752589668560) (lf 140752589668560)) (lf 3326231))) (node (node (node (lf 13355835527) (lf 3473755) (lf 13355835527) (lf 13355835527)) (node (lf 105015240155279) (lf 9372080991117006307372) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535388872717) (lf 936857584546742342) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 8781713142954398154832) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013707411) (lf 109961363914776) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930791) (lf 130852286480392) (lf 34638441930791) (lf 34638441930791)) (node (lf 5704818709) (lf 96760244731912) (lf 5704818709) (lf 5704818709)) (lf 139104664461525)) (node (node (lf 1677910025) (lf 7896125283639350624284) (lf 1677910025) (lf 1677910025)) (node (lf 9224227824150015983770) (lf 1130533258775068692) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 1044916484389994516) (lf 2056403) (lf 2056403)) (lf 141304358953199)) (node (node (lf 100617059360903) (lf 116561923440716) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840344261) (lf 1130512369261789222) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 1153029267752779812) (lf 7047258181) (lf 7047258181)) (lf 3211559))) (node (node (node (lf 11476770955) (lf 3342697) (lf 11476770955) (lf 11476770955)) (node (lf 4362477615) (lf 7822320306140008218676) (lf 4362477615) (lf 4362477615)) (node (lf 130306960629957) (lf 1130533262801600592) (lf 130306960629957) (lf 130306960629957)) (lf 1144045712696983726)) (node (node (lf 86321931657363) (lf 6641602569237720039448) (lf 86321931657363) (lf 86321931657363)) (node (lf 100617327796375) (lf 882790748511567884) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839151175) (lf 891809487940616200) (lf 5839151175) (lf 5839151175)) (lf 16577781975)) (node (node (lf 12349284502) (lf 1835104) (lf 12349284502) (lf 12349284502)) (node (lf 12685058221) (lf 1071941933532561430) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 7674584207470803320854) (lf 15101305045) (lf 15101305045)) (lf 141304224555201)) (node (node (lf 1417261) (lf 116559775957036) (lf 1417261) (lf 1417261)) (node (lf 12027736550504451858438) (lf 882802294390292528) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16443547813) (lf 8781532981377116962864) (lf 16443547813) (lf 16443547813)) (lf 3424567)))) (node (node (node (node (lf 1409359877) (lf 3260741) (lf 1409359877) (lf 1409359877)) (node (lf 130304812916909) (lf 139650191573046) (lf 130304812916909) (lf 130304812916909)) (node (lf 7047028805) (lf 1130517868027969592) (lf 7047028805) (lf 7047028805)) (node (lf 16040911015) (lf 7674737355146901635140) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758603405) (lf 3375485) (lf 13758603405) (lf 13758603405)) (node (lf 33538930286629) (lf 130852286586990) (lf 33538930286629) (lf 33538930286629)) (node (lf 12322920488879407054862) (lf 1130537662727225452) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 1990771)) (node (node (lf 7822230220957885309060) (lf 109961632350236) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526455) (lf 828747553117241358) (lf 12953526455) (lf 12953526455)) (node (lf 5839167513) (lf 1044949469739221000) (lf 5839167513) (lf 5839167513)) (lf 135256306679992)) (node (node (lf 990878240020267148) (lf 117659421818926) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1144019871287656622) (lf 135248185573408) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1843297) (lf 1071957873766367264) (lf 1843297) (lf 1843297)) (lf 3326217))) (node (node (node (lf 1006706695) (lf 3408207) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060967) (lf 139652339056726) (lf 61026184060967) (lf 61026184060967)) (node (lf 630859) (lf 1044942876092203076) (lf 630859) (lf 630859)) (node (lf 16040943787) (lf 8560226107782356140102) (lf 16040943787) (lf 16040943787))) (node (node (lf 14027202701) (lf 7084252369413516525592) (lf 14027202701) (lf 14027202701)) (node (lf 134702591025301) (lf 101165472088072) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 140754334695542) (lf 5839167571) (lf 5839167571)) (lf 13724936101521842143284)) (node (node (lf 963870386017198226) (lf 7822194192156302082076) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1548443) (lf 792718756500865044) (lf 1548443) (lf 1548443)) (node (lf 778267) (lf 1044913185855111182) (lf 778267) (lf 778267)) (lf 141304224719085)) (node (node (lf 99517413499013) (lf 139650191573046) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 1062939682415673380) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942183) (lf 1099005860212703264) (lf 942183) (lf 942183)) (lf 3473693))) (node (node (node (lf 891803995751956615) (lf 3375457) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 131404458746023) (lf 7527136368864564609070) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947140) (lf 1062958374113345606) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930401964) (lf 9076861061328427384936) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7748434236364146507923) (lf 123155503644696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 135250333057032) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 114354578259976) (lf 134704470319301) (lf 134704470319301)) (lf 2023543)) (node (node (lf 31337759285257) (lf 9371900838335818137628) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575901) (lf 1130538756333289492) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956932425629850) (lf 1107966880112705556) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445881521099734106302)) (node (node (lf 126456052433063) (lf 139651667968076) (lf 126456052433063) (lf 126456052433063)) (node (lf 125908377247941) (lf 1130531060959739942) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 8781587017975575740452) (lf 7315693605) (lf 7315693605)) (lf 3391789))) (node (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 12953460911) (lf 9298113875234985246772) (lf 12953460911) (lf 12953460911)) (node (lf 8707800064226900869260) (lf 1130537660848177232) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1144045712696983726)) (node (node (lf 117108525670547) (lf 9297969744653746339864) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 1130517865075179532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003847) (lf 936849882931986440) (lf 65426781003847) (lf 65426781003847)) (lf 140204310323415)) (node (node (lf 221203) (lf 98967589650476) (lf 221203) (lf 221203)) (node (lf 16980091053) (lf 140754333909014) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 8781478923887937257494) (lf 14832804045) (lf 14832804045)) (lf 3187075)) (node (node (lf 59926672416805) (lf 105564793733166) (lf 59926672416805) (lf 59926672416805)) (node (lf 117661167575174) (lf 936845489918836784) (lf 117661167575174) (lf 117661167575174)) (node (lf 7449944167) (lf 8560226095687728234544) (lf 7449944167) (lf 7449944167)) (lf 3309881))))))
set_option maxRecDepth 524288 in
private def p33774 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22543ec85bd0dc6074c3a68fe9846a19ea3d6c8910f593f9e008800d02753f96006813c9fc7074c7cb80669fc3181402681d49fbf21e43da4fdd80ae1002168c6f30dea04fa166c2d106760b327edc5771fb316642d84ee180ba3b827ebc1070b0613b27eac4b50cc535461b0835b06ba292a0a1c16b02c2354209fc143002a04fa7a0c6f51e813f4e01881c49fa3035408a46638aee16c232fc6630b8a197a7e7c8a70fc722043f147e7902e1f9a7e6c6030c553f2e6f287051bc13f260f3824a9f8f17e40e64fc589c2157a177c7130b6d0ba617782e906ad3f0e46a88d10616234a7e0c39905f9386e06a813c9c3317c423c86629c2f385c70d86811c313a2612587271d113ee640588768fbf3ee43ef4fbf8be23b1a7dec025040a06e27ddc1130595380e03a80189bff380470186811bfd3ee645188b09f6f188c0f24fb58ef216da233c39508cd16e62bb857907d916de2dc85430b6d3ece45b8809866e205c40447f791321fda0d1c18303453ec64138885913a2212158c2b102293ebe3ab86749f5b07ac00c4fab85b607527d4c39507753e9e02883f68d7b178c0de86bd1f4b1f3c443c879110d3e8e14483569f430cfc1a882289f3f00dc08b4f9d8c3e173a7cdc14f05c201847ccc1d51f2f19f43ca4f9580ca1f2e3e58f93913a1e5a7c8c67d10dd3e3e0328f8d904a3e2e44d87949f1307a41324847914a22644234e838e4a3a0a354c5cf0e621aa42af4f8787120eaa7c2c3610e6d3e0e3e48f81913620927bfc54b0aba11f27bec2db142d1cde39287369ef71c941b387369ef3175c20d83ce9eef1ea43e6421184220d5a7bac2a10bb200a40dd4f738bae107c3154f7186261f5444d87f89edf035408b4461887e15942304f6d8afe0f5423e4f6b8e5e167438087609e670e2479946d78dae1b1c2e74f6986d6192c39d4f678b520ebc7b2c86510ce204a3a4c72f072e166c3b887610c360dd42bd87491ec718dc08f4f5d8b363d72233c1e904f609aa231c4630a6e119a7b0c72d0b021b343a54f5f8ae219147414f5d8e5e1dc47adc3970ec50f162c28748823f1cb43a387490d4617bc2e741198232004408f43c3878a0ce41e14783806e0f9a3c0c00b0f061e027acc63d08953d4602d8f509eaf1cbc37587610a9a1aba7aac5a90eaa39fc42f4f5384f63aca7a8c50d1de53d3e1ce87649e9b17ac1f24f4b8bda18c27a4c52f1e1e1e6a7a3c5d903713d1631281e09e870bc40f14f4187361d7a3fec61903c11e1626783ea8eff1fe43fe877f0f0a22344398f3f8dce16f43154f3d85220d5a79dc57f09013ce636a871e9e6f10c430b84029e6b0a2417f4f3386c20eba798c03709ce046a161c5f50072085c16181cc9e5f3c543fd4f2d913621ba426c785109a14ba795c0d502811d9639787649e5321e43fe4f2780720062792c4c30abd3c8e267852e9e4310bc3e94f1f8be211dc1f64f1d9e3618aa768c1e90451222600380011da11ec644e87b08f0f1e1c4444b3196622cbc2af4f1b9e2a21c278cc5f900720fa278bc85d10413b460798ed10a5d3c5644e87ca9e2713d42974f1188621f4e30b84008f13035c1ab42518f121f4a03ec18700f90936128824d06ad3c3e43c884c9e1b1874785c62504cd3c260f186190c4a10e2745c0170289210674588409e0f18dc33a4f058c4a1002781c62303c53c0606d813a9dff035409d4efd896a16c277dc37d03413be608880ff00313bde07d810b003106862c181a09deb15fc2754ef38c421012778cedb0b513bbe31284049db3060c76c4eed8c4a0792775c37307813ba62bc84b508f9207640e87a991221ea2773c375078120f6457883c9da33b443d84ee58e5a1d22771c89d10353b8631281e29dbf1eec430478d8f1a210276ec8a30fbd3b6e74088609d93060c7644ed98b0e0dcc0d14ed7904221743e84ed586e23ac2769c81b1da3227442540a98b0e02a2767c7f311321ef2764c5891d911d7e397875e9d9b18ac765c81b113a21c2764c38103453b1e31b865a915b22b434c4ec58fe622644524ec38c3619d2760c1e904cd3afe2e585cd0ce93af62e185c50ce93aee3c788a8914301fc3218eb08f172284323878b10fa1a7275cc6671d6a1a6c456c8ad115e21ea43fc78d10fd3a861b48ea09d6f39fc44f4eb58e4e165c333874e9d670dc41dd4e7b864639ea197c32f05c53ac60f4822e9cf31c9c3338e789d5f1cb41bf86570e953a463928e909d5b3a5c1d64eab901e1eee45187ba9d533a5c1d547f191461fc2753c0e10d6213b2752c61d00b61002751c64704153a862ba86470e753a7e1448e9d83d23a6e1bb83569d3305f42ba81929d2f3a044074e9586f204141d94e938346067c1bc811a9d2315d439c4e8f821a05e2746c5f507d520563e4867d91361f5233dc67b0b9219f23c8c791102921ae3bf886b0b813a2674487549d17220445a4e89916a1fb644087ec8fd322bc3f44e8781aa0062742c4c309d93a0e34c873b10fa3a0645188a09cff22bc4564e7d80fe08ba3c9c8ad116a1e4c3c6889f10821cec29b849e9cf70dbc1dd4e798716165c3aa87c1875e22b4457880c8153060c054837d03451e3e3c787c09cef12b473ac58f0b5106860c1810703410ece0c181a087630ecc19683b09ce705f42b4835f0356064a738c2770cd61a6a737c44508f539b618783870761) (ReplayFast.packedGroup 6 0x7c7fbc16100cd3e2e6f087131bc93cae4868ced1ba63e2c7958d769f1705ac094842b210a373c770907105a6378c0008f8b1fed42160208129085641f63028f98a0e3188483e4f2b80b604a43448ddf1c071874202490d825233b421586291bb210ec30180451c0624346e78a2f09f2378c7958d61003e0584033879d10ba1f640e9823f1bbe186c8374f2b825210ac51784f91bc613ec6bb82f5210a04fa486c045025210ac4868d6102c2376c80b90711bc52436094842b210a24346bb805905e23caa842c0450252180c215814702da376c6bb908389f60fda701cced1bb204a4314843b0856374c0b58a2f09f613e46bb8de31c06358400f8ff11f9717547e54e0384e2035406380c900a600bc70150818c4a18746e790011bbd41fe094805d00ae373c83b8d44a0fb0174202507b808601046e78d7720f30bc477050778c0a408a83ac057080941ce2ea8fcca077188c81d50718c4641be094868f0d1237746f28ddf1f5f18dc7d7505d8c72157a82dc63720a71cfc32c4fb99f721e7a6edc129082e414c412412999da376c82d86170252101c210905c8f0f3e5c03045098a121e1a836c61720d7101c200506980b6143420150678afe13b2832c4e707d5087e021860f043d418e02e8400a0c31b9418a838b0b220e9c7aa505f8c2618c282ed0571ba9416e6ec8129082a33b282cc3a70629415e2f58630a0670b6c7b8806a8f57226c3d54801802e02da374c009024904ae4578801066d04a66ed86e9007a04a402e805b1b9e35dc67690330e1e1c546f18de102ae0b8430784fd0d421b9c44b880b0f6e04aa819c05d1b9e33b402d8d77007a374c0aa82d92066074482ac7d520a7226c3ca8000a067016c02e8dcf19da374c01e8d771f32183c6f182d90c16377c11a867b0dea25aa079c4d7005603ca094cddb0dd240cc094501982c2136429748958c7e19e210ec21d018504a66e98dd9007a33b444a816b0252373c4148d771bb21844676803d00021e7c3ce880b10ba20bc3ec83f7205213d4169813e905313ec41441299ba601646bb8dd919da04a480c50518bce01a244acdd31bb205dc02c90511b9d213e2e6867882530b7409448298c2220a4425c2d92051206e0b1881a8dd31ba4676421f80d61a84373821f0fb513ce37d830289df13bc2a284f29037135c015852f1096213c44e885d103622541e885bd0dcd414680c904380a2410a806c6fb0a2920a680683f68f5b1eb4414504f8b06067a826c5c50cf1412e44d87b2a09316ec823c2d903a940560199014a087405c806806aa06f0b6c16c90371bc540d615f81188ffb094c3fe502585c23fcc814900da01a20b280dc5e7006610bc80ac47907d11e1e282855e8dd3376c37485bb202a378c3c38dcf206a010c16d81d50faa226c3ca902500011e1e80a901b0f0e374a80dd01b20863762822c13502ed410e30c85d10c6210bc6f28dd50e2217846f0504188d6157a81fc637207b19d4818c6eb0b9d21b60229016904310bc31847878e2a37846f1861903c63d0c1698d77025237648188157008240f2094c1570c1a04a210fc80b112d084610f82108b83227443685c08d6b008c26a85170d6a1e1c410488d9136223281ec023200b145c3dacf9300c504a602284fb07ee2094415889b10f21e543da81288dd3376c3749005206a05ac0008797113a206c30b85e70c6210bc6ea80231bca0f4426a87111bc13eae021806b8c1e3eaa034c6370cb90006034800100d540ee17981e2a03b008c1e850058dd2376c6ec8045203a373c30890050c2a1c3c6e9816b00d21e7442e87d903a608d481c866b1bbd40e631b8678a05f05b4795501d9bb2376c30c901d1ba63d0c3878d7703c6378c28a81570a06407a80ecdd92037011480d4d879b0e0c52374cddb203a1ba46e790350086185c0b580690f2e1e7444e885d10361f6481c82d905b635dc6f1850d205d40e60ea860f203140de2868d768dd31ba481acdd320671c5c6f246e99bba1ba47704d3783e20d5a374c61705a61ba46bb82f705f234dc818cdd5085e100269bc16b004634dc0358f939f26206a69bc16b17722ed401183d1079e135c03584cf08ba35843ce8d3701aa217401787ff00320c4c03b829506ae06660cc811c8dd30b4c0b5804100d21e5c3ca889d1136206c3d990311bc613f409546e58dd216fc37250318c2e1bec817c707080637842178dd5205b008c28b501da03a376a815cddf09323512814c61103a9409e30c8f429b0f0e9c6c34f9982aa0b647cc8068a04b05946c35023847a074a80ed01d0e1e4012810c235016d40166ec80451bc6405c412889b0f2a401280fc32111e140766ec80451ba6406e0b580690f3e202c4179017203340546f150178c1a13e41fb50158e163792809c2550ff9404643a862a843b08741078356a01f0afc08d500d90ba1f62805c54f08f540262e9862aa00f3e04437500580d2400e0b38d86a00308fc0e945178bc213541e845158a2a153428b4f0580ba3c127ffc4c30a253ff635185f50b9d3fee26b83d09fef10ac44687b30c0213f437385bd0c5621d442e879d1fee3fe602081298252000c0334ff7829e361a7f0c2e11fc13fd6010801d1a6d3f7e1fb81271fbe20aa486c15709f624327f9c60d0a060fda7f8cfcd008a3fbe43a8fed80ce0c1642e879c86070c0c1a183049fd7)) (q (ReplayFast.packedGroup 6 0x200e42985408f5f21542a04337900e0cda3d1c805066d1e86401833681a71ebc06940738f4601ca3bec7a100e5002e3be800a9e87060c8274f2d8c3a0ff2795c051205121b620a886c9e07177c7de43c58e5a0f12776c3951ea53b4e3978f5a9d5f01647a14e9f8c323d2a06fc18501bd1abe39886ae8ebb1cbc3ae47618e5e1d823b1c72f0ec506760c1819c833f060c0cf41a583060692320c7330c811d1e39687468e8b1cb43a247438e5a1d0a3a5c72d0e953a461b68e9085f7016417d4de58c4241a26f1c059204d1ff602a87fc9bc30e6c7b54ddf80ba3bb26eec5851d5d376623983e89bab0a547e847b3883e1eca6e9c6cd0ef5374635187029b9f18143bf81d484670354807422d845a0cf41194bb58a2e3b4c29948598a820cdc5da88588f6f107c3db4d7789ea0ffa6b0c02b0f6d351630e840099db18dc32c47d58c061f547968fcc977317c480a4bb787323a7a5dac867100d243630f8674912f0a5408d47db90161f6a412c5450a1d1f563ea882503aa0fdc169885189ea0502371c5bd0dc521262ce8f4e8fff18dc2e747b380563dcc76587b68f3b16447aa478580d61dfe7c8862a85f70bec781450d85e6188c0ef412983c60784172824c824f33b4094842b000733b43ff8dcf008604a43ff8dcf0c0a1e144248ced10a235840018d770a0e142c0938dd5121a21d442e879d20060002093c12920063caa001cced0a1a1ffc6e781290c0a1dfc6e881571e563754001862b201217546ee8de11bca3fd444b8066800733b4424815709ea21bc43a889b10ba1ecc3ce80670006049a428cced1092143427a90710f3e202c42890191f15225e3ce885d0fb23f843848de28fff1e14286884909ea1ffc67647b78bae3fea3c2c84909ea33b409486291bb210ec301804507ee20b4412885d113621d43ca907320e237846b08fcd1ee617446ea803720c9143642484f50efe374467681291ba605ac3c287b7007a010c020803f1b9e35dc6a286250a1a094c6f181e505a6225c43bc80b0f3e00023dbcdd30f0a33b40b58129109221dc3db85070a1a142c6f186011e5637547e2890d806e04a45dc8bb50c5640242e885d51bba378427383ed1e3e41023dbcdd30f0a04a44248ced1aee1edc6f1890d07f601746e790370df6285a486c8490252374c3c28ced1aee1edc6f186210efe37445db890d0bfe18146ef8dcf04aa0794380867a976f33b40b58fc490ef374c3c28ced0252212427a8d6120e21e7c3ce880b10ba1f6443b850d1bc601ac44b8dcf05a63b8243bc84909ea33b46e9816b1ac241c43ca889b0f6635dc06681268f0b1e14676484999da04a44248fcb1fd6378c3008bb702da03547fc805b20f240bc6e782d3008607543ed880b10ee421a7fcc1291fd6378c3148dd90876386627c8a2e976f3fac6f18fcb109233b46b08ff91bb241e46e7804319da3fac6f18d610252180442490710f3e202c5db4de59c321cfc6f24ff9808a405c7c690709fd73f2c42482f51fd635840b6813e9fd721247e58ced02523fac6ec862100b61c247a18de11b9e17543028fb9808618ac7dc90709fd7058400f81291fe217547f54fcb9aee33b40ab88491f96373c00081290c0a1e7c3ce880b10ba21dc3ec862b1fc217546f18feb8e1237827e5cced02ae21240948629203e376421d84fb145d212667681291ba605ac4248dcf0c0a3fac7e58de29fd733b4021816b20aa01aa7e5c90d1f8b21d442e879d00013cae0118fef1ee538661108e188f6f13f43db48499092376e02e8eee89cb13947e2490d82523f2c315484999da374c3c2c16b025218a46ec843b008a3cac6bb87851bc624346e78ddb00011e1602281290c0605ac80b84f9105a209442e889b10ea1e54424862b1ee6019c29785d11baa006c3c2490d9bb21dfc4868dd09e5733b46ec816b09f63caa3dbc2dd02aa225c40587b6912f180444b4fdf8bde414a7dbc4db07a13cfe30290469e5704a43018ced008a0fdc412889b0f2a019c0018fde9bb704a4301879f0f3a202c42e88770fb2074c11a90091bba19ac6ef8d878c3640e2486c90d00b20bec7db490d84a60954815477f99da400c3bf489790ee225c79f477f99da24343bf8d871aee04a421584f51bb6376483d87ff1b9e14346f18001025218143cf879d1016217443b862b0d123fac6ef4d87825213d46ed8dd90ffe373c83d842b02ae000409486050f3a21743ec90811fc241bc6f147ff825210ac770907905a61ffc6bb880b02ae1ede3cf87b71ff12ede43b862b0baa3e2a3ffc89710ee04a416982f31bc6180479f477f99da243427a8ddb1bb204a42158bb71ba605ac3ff8d770a1a378c3bf8ee11b9e010c81b806b0fb6202c795477f825213d46ed8dd91ba61ffc6bb850d1bc618040b5842b05a61dfc6c34f2b8c021dfc42888970a5e14c4344856320c11ffe094842b00821ffc83e8dce8fff05ac27a8ddb1bb204a42158ee100020b4c0b5812909ea10ac5db879f0f3a202c42e8851112e1ffc29785310d12158c83086fb1bc5376e094842b0c0601141fb90031bb524360948ced08562434795907b210a35dc83c8dcf0c0a41fc3ed87d51016226c43b879520e235840b680d5210f3dcc3158dd50baa378415f8f30a10b41ec094842b02ae407c6e7905520ff04a4302907f2102101280fcee105e6378c27e901ea0e3) (ReplayFast.packedGroup 6 0xfc3ca87a500ca01848708d3b00de446c88ed0af1ac9446e8708d3b080e34a487e91190bd600dc88a83e91bd2113488bc1fd011543862038d29215e359401790e11c6e109c2f59116a23334a400d8021003e37a46b291158bda43fe15d81caa1cf34a484a8e0d1cca43fc69d90e7003600840118de91c6e17b40b591150f2a00042038427222f376472c51159a5219f488884991be23934889c05d1e41439e8738e64a223182c42e50f7854643da87fcd291cca0074873c48f0932439c87f8e58a21b34a4880c16b00c1439e69490951c1a00fc732849921ce39346c287d302aa01740308df10f2a182c33e885ca1cf126472690df80b61f4a86dc44d21b317941e750d78c2e437a86ac60b003a439a84ad09521ae396486c90db0bd6399424490d4a1ef178c0dd50db9cb234ec6948e3708fe107486250d79a52435c86d8e370bd6444488550db9a52425469d801d2202436c411879f21ee019a86dd0d91a52425469d801d0a2e39a42f491110c61436686c8de9221a436c72c510d880e34a484a8d3b003a440473280650f2e3b8c7e5910d1c6d3f2e2f28fcaa1b7101c88950d9a1b2436c888c6172221436e2f6863121b6396486c9113886244467268e650c1234a484a8d3b003a44040328795093219f46a387fd1be219ac0e950dba1b638dc86c8d29212a34ec00e910108ae01943cb8ee3079e1784887ce6b0e2239a286dc5ed1cca436c8858e590c62443621784891c99442e2198630a1b7399430b90daa21302f472c5107888a1902882c8230f3e0192881c6171fb93cbe7978312a20334a4021803f1be21ff46a350ff8862393286bd0d7084243b287ec4211c6d425605f9094a1f7182c0e950f99a5243de0b38dc4a1eb0c1403050f382d634a284ace591cca02e484a50f185b2285a877c3b91cd543b62f58e36a1d702e46a350e98c16010c873c24721cb01947cb81d2a1c71e5c7718ffaa1c3108469450df88623f7286ec16b1c39436e72684890932396405e8d469f6f3edc73450d98bda435e2038d29082a435672690d38c2e18c2868c0592145093615d81611ac9083669481550292387415d8d648253434409485c303960724157820d049a0d5c17581dca1a3085c15c81c4a19f10c431850cd885e0fa2865c7171cd543261068356a18f053c6e250ad9c9a12646a341f5a15a08640e48fd30b8617141578129049a004c0ef81f505d60d5a856c2b92159431622b8a2aa18700940fe81b8a08f00ac15081ba809b013482350c18bee072a842d08510e142fe2a18512a17b0ddc75850bb821a3a1285cc12f01bd42de2f681c88dd3169c6e24047808e1eac82586e9016142d62a685b0a16700b42f28ffb054242c64118251037542be0ae8dc4a15b088c0e250ab8d12397a854c6891c19429e27d840f07ed42962f281b91dae0f42851c6190bda42860f181e103962edc0e4509f82a6371284ec5f90395426e1b883bb21330d1411750979f661d4284ac48f1a8d424e2fc81c8a1231a1c72c508f84320722846d08309f62136426882aa117421c726508983ee08647a38de89e3b3dd42ec8f1c824b0b64092508789163962842cf15037541562458e4c912f04141bc87f58b0e0eca171c02d07a206ec267889685371e5c3ca8f150cfa06ec0dc81d303aa0d8c14d81e7071a1e843fa82e2890b010c838447f88fe151c24248af805641520f2c2610c3e07920a5c261115d0496066814b0249420e0279082903f1b042e746e78d42145c3738807103d420618e83ba842b085483fc63b00ed41f60f885cea0f7139c1f650778b921962839c5a70a6141be31f807780ee07d2834c6d509d141963099038903b177403780270402022c40e83cea0c31534275505589ae0f32829c2950655413e1cd8356a02b405c27c9014a09315ec3a14f3f809a3cfa820c57709d540de2eb862aa0673c3c2994ffd8c6e3ff2815c5d71b9d40a677188711ee5409e08080dea04b17543154f8b804e3e2a80fc5e107a140662f583e8a02b20ac7878530a01f161c0cf50038b760f3a7fcc4eb0aaa11f27fac54f0b6139e613c8e789d1b139c7464ff18c3218c27f5c44700f93f8e5d88bb30abd3f2e22b83ce9f8b179c3184fbd809241da7cdc60503a53e2e22b8f789ed71c8c35187209ed317c41f44f5f8c2618c43b68ebc9ebb3af482f4f5b811a00627aac77907853d4e3098f069e9f1db42db4ea385a61c0a750c57d033d3a4e2a684ec9ac30954457c61f03c1228e31284028f271c943c9489d80823e6a35ac4210d69226e0218fe29133105c7f848938e4a3d7a448c1831d251e1630287849103010c819482980a220a243cc36b1d45219e209907290cb00fc83b421f85b6087a42ec0432045216e026904890af0144812484b80a2212a158c0d7056121563928f688e931d247ae4461894a11820c9c17d03251cf6392873c832b05f40ca419782fa065a3a8c7270ea11d4e39387528e9f1c9c3a748538e4a3a8239cc7250e711cee392873a8eab1c9c3aa4817883e3582069c81701a501ce40b80728f87205c3e1477d90ce1df2421c86710c920e643388429017219c41c479f90161e7a416c85d105920de44088368fe722643f947af91461eba3d0c8a30f4120ce4518832900722bc401480790f2224a3e3c8910f8d1e9e44e87a68017226c005454190b61502402c8570a81))) (q (q (ReplayFast.packedGroup 6 0x9746538ca31b0a05547f5805d0862428c01880c49fd739346c285151fd5404e2f68ca7194644a401c842f00b2072c72685151b0a08347f5c4fb11e109760238e5f1a8e097471b85eb0922187c3188895885e10cc845425d828e34a46a3803f0046097473480610f2e3b8c210851684bb09740238e5f0e2a05da12ec4910c3e016412e81e2876f1a9c14942f99a52008401f80610f2e3c5417bd0f7221d0b06217905484bb34a40238e5f1bc6387402c81471a8e00fc6538ca305a6097417b8de92146006c16042f79a5200fc01082c180c21e6c794831284bb0bdc17c84910c3e329c65182c106ae097444a42c1825a0b4c69481f51c1a011c72f81471a8e00fc1608e37004601843cd8f291bc638740a3912085830cf414a80471cbe378c70e8059194e328c2f591291bd20a8c1508e691aca00dc273819900323fac1f640479a52351c0fa8e0d0922187c1db82c1028e00043ca879b1e52371480981e103c608d416980471b0a3abc82c8e1c833300bc0cc50878bf200e48505013876e34a4160814700021e547c0805d00b239346c28fb78c06420a798cee31a52007447487a7038e072c0fb8039010e38dc2eb83d101ce1e02474c5d10bf217dc7db8e36858334a40fa84910c3e329c65182c11aca3cc46f4901300b23abc0f081e31c3a097c12e82f702be0d5c7068dc501820e9c018822311d20dbc0e24f31876e34a46a3803f0582359400f80650f2e3c542ec8f75037638741538e690e2639aa160c3b71a5207d47068d470922187c01f8ca71946404c02c80d503c2078c12f825d05e20bdc1ab8e1d058237a401085d9210e01943cb8ee31e2a0b8c87b81bb1c6e39a414a8f30858300d416081c506fa3f421dbc4910c3e0edc69450879a5200bc01b8d3b1c6e378421187d1060a43e2831c0350bee0b140e550139b0a34a46e2814f1195399601983e68a17142c2024de18bb2430a6bbc5f900720fb210bc0791eb107d624882550c3e351c69482171cbe404c006805d00b2077c7268d851aee07d43cd8f291bc219e433d863f0736399470e83210a2a13ec0ab88f09ccb0b4c6c28d2906120554180831506760a241d081cb050608c405f90869bc341342484d779a52101c20690ed0c61085e248861f1a8e34a410b81f5076f101c20b90631c9907d6694803f21f234ec0fa8de905d7008403241f58922095430f8d29194e328c10c803103c207240fa80590bf238746c28e3702aa0b960118066842f124412a861f194e328c1728de903c2077c006867b0cf20e6c2e2863f0392072c10b8fa285cb124430f85d905d6393402e906b09220954694861f0bb200843cb8f1503760a541728e1d21ee39a41758e4d1bbe01743cd8f0f092234a420286790cf613d42e685c51bc205ac29784cf0ece1b72175c30510ea34a420b8fcc85cb1e5c78a8d2900423d1c0fb849104aa187c6538ca303be0bac1728679050618fc1db8356892312448708d2910ea0c1485444919cca43842488e5f1aee37a42ec91398bfe18aa898c01d00c9442680890f9803a42b601f8064a123035415d811a9aef34a47328d771be2010c87c87950cfa124472f866b1f3535de87c90911b0a124472f8e651a52329c65180590d121a1c7068e59227238dc01c81291c3a05ac8848d77215944262488e5f1cca1a2434391091c1943e687090eb9a5242a687c8000a123438469490951a76007402091311cca124472f90910f2a3e0433e90eb1bd234a402090e11cca124472f85ff2106055c72690a91aef44e471b842d1aed44e618288751cca124472f85ff1ee535de3cd8f0f0bf200e46bb83eaa26f0af40e54d77899e43846bb852ea26b00e41f551338f2a3e048415131a18e019a897c041003a21d41828064a1d7124472f85d91a52010487090951a76007473285ff02ae44c2870cd29092210ac72f50a98922397c732805d00ae37c48978d46a12b124472f8d290856124472f8e65215234a484a803f21d5425687c84911cbe42546f485d921c239942ff8d292263404403350ab889a0f3a808c3052021425673284911cbe42546a380bb2121425685590951c1942ae732849121554256694803f21c20194018830510ea4252897c2471f3544b60b58000a1c339942488e5f21c2393469480231c6e00846f485f9212244ae2168494a1c3399424c84891a8e02ec72c50959cca124472f85ff043207242e8862a93e717947fd47a58bd610cc24a44919a52438472684151cca438472686091a52011484a8e0d092238dc2f587a51be208fc24481d31cb21f642198305092a019400e8d3a8f4b124471b8e6521c239343d29095194e328c02a912913e6122472c51298072428a4f9c5eb0866125469d8e0d1bd208b40fe89f2a24700dc746449580663762248ce6521c239343048d29008a1e9484a8e0d1942329401180650922125424487970f2a1e6c7718f150cfa3e04794900107ee37c48918de90bca430c893c3d1079e15ac25f912588ca20dc4025123a246420c6c251238c3201540f182d3194e328c85180351aca34a46f18e1d02be448682c8dc4a23f178c861511b9e4238da88cc4271a51439e7e58e36a19b17ac86650018c164002870d0951c1a39943d290d70d1639623d2d0951c1a39946948d470f4a19f48888df1091e126472c8e4d00ba3c423d2d0e71c3a446469490951c1a) (ReplayFast.packedGroup 6 0x359400f80091cbe17b42488613008e052c6f88611041a010c6538ca30022072c15782bd05720be46c283a3829244cc03342f9802e037435785cf0c7e0d5c13180b6856b34a41268d65003e1244023814b1be218441068e1d02be226c11a88010922011c0a58df10c2234a4021824d1aca007c70e815f00ce1e547c083f709ea19f479582d3056a08340bc814085ef136c80f424d8012397c248820d1a52011c0a58df1008600d488a8e1d056a0354126879521e60be4033424d81aa1244023814b1be2184469480430cfa3e0479583f705a613d40a240099a5209341d180091aca00d483182bb1cd2072c2ea82f680130e8c1268491008e052c6f886111a52010c00f80670f2e1e547c083f700120af473482c38baa2262004c5931a52007c77188e90922011c0a58df1008602b43328ca1194a072c01c80311c6e34ec2eb83d11f163cc425f800905850e8e1268491008e052c6f88611041a34a402182b50746359400f806711361e5411a867d1f023cac1fb82d309ea3a2c05b8046874708340238d2920c6035473485d511320be6011801d1c6e34ec03a8f26849b34a486e8d29049a051c84f8d85223a08346948491008e052c6f88043006a03540e585d10fa90836694804700a63614863820c85ef17e471b802311310836694804700ae39341068e5f082e12440a58df10c22014c6c2913300010b0e77180430046175c3c083d1079e110c2b5849f0f1a201215ac491008e052c6f88d8510523872106c491008e052c6f880571c9a014c6c2800d0bda072c14a820d056a387442582d91ee10ad600685ed008e014c6c281cb041a011c0298057064e3faa0a5c0550295033e302862a808f011c6f880cf1c6e0ad46948d47007e008c032830510ea0b0c72f87971dc6145c88742c38c0a3dca15acd29019e43f20c8c5d90042181401f87970f2a3c5433e8f47037621947cd81d5050e0d8c1218245024b04ac3ee820a819f049469d81911cbe1e9472c9119019d0646694842b019f43ac0238df11a52351c01f8795060a19f443a80cf1cbe1814215819103aa404c15a8e1c819f1e6c78781251a76033c01b8d47092234a430985eb0f4a396488c848b1c9a10bc1f584cf0fa60ff402d84f51b0a055c2974191860a21d40238df11a521814215862a824b033c01b80471be2351c69481251cbe18140c88e8d1cd2175421591088323011c6f88d29024a397c3028d47080e43e43ca867d007e07541828875056a064470e42c18b96213a15ac0471be21814067803705b2361431580d50ba217642ea8de91cd20b1427381cd1aee02a408e4191808e37c46948d47024a397c30290f9060a21d482a41259a8e22542f5905f0921033e0238df11a52351c01f8d65003e0be470e815f00c21e5c0928ee31b0a033c2dd86110c0a393472f805b223603d600f84211ff5033e6a38d29007e011c6f88d65003e0be470e815f00c21e5433e87970f623b8c81181d303aa3834121824505aa0ad472f81911c6e03d472c841d21663fec4578de90ba2115c0678d3b054b00c40e440f59a52057c00f80bf1b8a34ec0c5910f09b60a9407a4191808e37c469482f91c3a359400f8d47007e057c03087950cfa408c70682b51cbe07543cb8f1503220bdc6f441918bd6124430981910c620b0472c42b5808e37c417c8e1d1a52351c01f8d65003e057c03087950cfa075416a81d3048a090c8118e0d0f363ca43cb8f151eea37a422c8e37007217e40c88e59056a0c5c14a80cf03990ad66948d471aca0be470e80471be200fc00f815f00c21e5433e81d5204638343cb8f151eea37a422c8e370322396421485f900720b540e98245048608d41828875092219946508ca71946329431585d51cd6033c73481cd05860ad4228807f20de37141ab83a30eb21e8c09587a10fc6227c45882070e6e1d443678a5688a3351c6b282f91c3a011c6f88d29007e007c0af80610f2a19f40ea90231c1a1e5c78a8f751bd2116471b80c3032317e401c8d29003e00fc0af80610f363ca43cb87b10f4e02fc6e28d3b031601bc043808903ee11340c883ed0616114222ccd2905f238746b2801f1a8e00fc0af8061060a21d422c41258f2a412c0924459884640da0c8c03903223f1a228c4cf01e9064614a8316819f34a46b2801f05f238746a3803f02be01843cb87a7194232940fb82191a7601bc04580870f02114422c8191019e20242468540836f0a840db48218bd6208217ccd652196397c17c8e0d1cd60ee482c80471be234a46a3803f1aca432c72f842b090a1e5433e8f9b046a1e5c78a82f91c1a007c0619089050541666948d65003e432c72f82f91c1a011c6f8842b090a1e5c6a3803f0f2a19f47cd82350f4e371482c80bf1a7601bc0c5808703ee0a0a82cd0cb1cbe0be48778e0ca0ab18ac809c5d10bb217546f48e69007244da18ac5f922690be60238df11a52007c6a3803f1f7a1f64182816100c10b8e2f182a700c209763e581ba81cb00d488a4047808e397c0728e1d1bc6361469490c704ba232a072cd2902d603920fac5e505c503960728de91a8e011c17c8e5e81cb34a40fa8e0d04ba011c72f8d470922187c01f8ca719463a7c8098e37004644343cb879b0f4e3ca482a805921a2078c018803505a634ec6b2806f02be0c54189878104f203940435055808e397c74f8d2903ea)) (q (ReplayFast.packedGroup 6 0xd74139919ca34717dc0e651838b12460a8d0c39d04db1bcc2ce876084d309b41a28268a33f041c7a1516d86f245b28cec1e70415466e0cb807f0185466625f8802a32f041c27551258ad644928cac4d11005464e3238279227d46460998176a31f09e4324913ea31b09e4324918b894e44fa8c4c59b0eda461e1ce8762a30b15f474a5183820a0eca8c0c09f1d9145fe3b985b687670e041d9517d813e067a8b4c57b22d145ee19491798eea0efa18ec3750eee0c728aac32922a945de1ba8ee4a2eb09d40f3864922e702141055171872e1dac1df47938cce1e4a8b7c39504fe0eea8b6c105033945ae25888aca0b317cc0e44e7b81c24162694c3951cf51cf61b48d290d661f0c455873ca2d31ddc77251678ae21cea092c1e70249459617880591dfd458e13a9004a2c31aac19b515f82561f74104515d864a0efa0eec05903b9456e37a8760a2b315dc69d5157871e42ba8aac373077d3b6604f8ed8a2a7159432484b1228d39ee13f8e7aa2a3079c13a820a8e7b192c2b8873ca29f0e04772514d8b361db42d948558ae221523f0c38103410cd61ae8335101e0eac199833104160aac3f987e0866b3b743f88334a29704148a4c32702f1451e21f8464a28b166c2d9433584160cd415551438ee637c28a0c5ef00d144fe1c586670b2e22b289dd13b113d44f61d5880d227739fc8574fc183ae3f02857c597215d42061c990809eab0ca47aa513586ce1acc39c51338cd2224a890c6f307de143a88ec4b90af216c288cc0992231446e85a84eca233023c00c511585120b2a887c6cd21d5443625c80a10cae412a884c47d21fb17c41f54e69850e39a2879c3ab21df3a5c39d50ed8cce22b2875c37f0ee615ec3a34ca19942117a873c43f08bd39a63598e68a1c3043427647698b361da42d94e6986ce39a439c50dd8bea0fa2865c05504d542a61be90a8a18f166c2d840df898e037a857c6670ea942a62be8894a14302740ce822f0452040c84fc5f30395422e1cb876f06e20ca41df508986da15d4839c6430e7536161b8827b1b0941be04e8ec8a0b31ac416550558af634ea24fc43f093d412e7fa8480a03f0434165501380aa0062802c669115920162e388049fef0ca41e147938f261d527f5c0a1045d3e2e02d8efe915b22b43aa4f7187260c7c1dd4f499f9e0822798c393063e0efa6e2c3751b893b1631083fc9d1b165c21f88409d0f19bc3aa4e6b81d6064a734cec5055521063aa8841093d397e1678e59869608aa726c4c309d138de1a2822a9c3b01fc0cb453b8a761192706c113076537c63678746994b02146524de98d9a1d1a6e2c27f1b0b0e541e047538dc21d4a6b2c779194d351e2a684e89a7716642d94ca5879234a465284629a530d8c2b5808501e2065a653c5770b65329641b87be9943202c4544a578896157a474c8a7106e119244ac09d0345213e11481ed0cb1211627684e9105300dc7b448058b9a19620e2c0350389200618f8f548fd717b40e347b78afa068a3d1c05b07fd0c761c9831d077d1df602184150c22019c7c683f68eb317948614751a1ee0a8c79746e9807e018231fc15f208e16963e580008a6300b487b8ed70a2d066e017811d0306066c2af449180a63a1a221c61103a50e967ca90c2866f035c14941e580aa07920d9c44300e61df44228541066e127c2d283a50365116611a845180a620040a242f980ea02da023c5d900421e5c3ca8f150cfa3d1c0dd8f9b06c6079c023424b80423e546f0420384c202da023c60500863e6c12581d48013011c05684910cca34a46508ca5029637c402180091bd2008417c80650f2e1e5478a867d08b2383405c8d3b08a2397c30285d91e8e3e6c0ea81bb040607ec125c287071a092c3f687a288a31244023845108b2383405c8d3b05f234a40a58df1008600246f4802100ca1e5c771820d086210bc8738e5888b30be46948491008e052c6f88043001237a401080650f2e3c54228820d08b234ec8618de10bca397c2178e3688b30be46948491008e052c6f88043001237a401080650f363c3c22880570c3a101427a80bb1cb237140b3907288a339342288491008e052c6f8861105f234a40048de90042010c05686651942329403287970f2a3c5433e81b903763cac0e98363050e0e340f387a10fd609d41254451801237a42ec8e5f0bc6443a1d1c59b0ec10be602384911a52101c10684151c99083602b8d4480131244694820d0012101c6a28e4d082e397c126c6131e9500261268d6520c639a46948491008e052c6f88043001239341068d4505f2397c2ea8605006a18ac4388ee3205a38dc2fc81cb05761c7a17cc0351a5210bc88a8e371c3a0ae6011816b2009093610680091c9a124430e8047080a13d4694814b1be2010c00f824d1c6e42bc03384d71e910ad600f90711f261eda126c20d00123934248861d008e101427a8d451a52052c6f88043085a39640b090710f363c3c3748530801308342488047029637c46538ca30012397c2f6824d1aca0ad417c83a31b0a116415782bd057239a422881c91f5a0d5c1768327027512363cf8ff688a334a400f80430072114471b4459856a34a41268d65003e002472f85ed0922011c0a58df10086072c01c8e370e2a39a4228d10505ed0e8e694824d1aca007c2488047029637c4308804307450be615a8d29049a) (q (ReplayFast.packedGroup 6 0x1c2c60786af1826178428b86a10b9e181c40c863310d5207630b8a93103a2fea549c351068e061c309861904ce02da52ac167170924b65fd848917fd03ce0038351067e00e411480f2903b2ffc2458b1c8f630d441a381870c26186430b8c0b04ce2fec24c91d087eb0b6c50540f387ea03ca2d2c4f90ef90fd62f383d9086610bc5ff8bfb091201a460540f3957600dc2a5855901e611c47a683f38cbe1b3427640f397fe021e213896e800f47140038c0715e203cc5fb8abb07e6101c20a842b010d0fce55d8037167e058401c8ba90403169478140f3800e2bc460391c5003615742a58559078e177422e848301e608145d4803515762cfc275842102c203d426b890f10462a4c3cf8063008a010c0208bfb17962dac77783f9026a078a043c087180503ce2a5855d078e120c0038af1180e0cfc1a8822f23b5021e3e98bfa800f021c5698087067e0d4411791c50402310c582801b07ea2efc01a8007190a108c07983f30d1232621f9d1d304c22c7c5f040f3810e0cfc1a8822f238a0804621801b160a0fd45df8035000e32142118b55165a00fc15a40079886001c203840d0fa6317a003cc4307ea2efc2f68b5507e61e5c3ca879b1dc61ec433e8f2905ee327400380f318be20745f08619038e46f40f18295184a0b4c0af8312903b061c308885d204103ce5aa8c430306152c2ac84eb115e135c22b8c75086229540428950800f17b400380450086010462f8be116ea185c75781c7184a0a540af80f287eb1d643e88305103a32141fa8c5f008a1034032481d8eb21f44182842321f201943448b2d008632648e9826117c10fd63ac87d11e2e0c1483690f91f962cb486b8c748403006c01c8037237e2efc5698b5504020fce0b080010dd21054213842b165a317c63a90d71909080658287971e2a06e46f081b70bc6321461287151939021e19f8351045e47140438aa104020fd41f9845d23be2b0c01b881d089a152c2ac8f4d16c213b21f9c087125a471419f8351045e2a841fa8d45158e080463e83f323bd415e037808a98fb15742a583c70812120c52943f5810e2a84064855d0a9631f41e3845d09060fd263ecac3086620763478ace87eb021c19f8351045e2a84100898687e73514563896f0182474c11a826107ea0fcc55b81d3102a3c0a043c0872382021c40e8af91e22473a40ec087238a105400d804500ca1e5c7718f1518fa2bb42ef881c98fb06140c38f27006a2bdc5738a478bba03d240ed1bf03722bb2043c92d238a006c19f8351045e291c0648c7d008a021c3478b2923a608d41308bdd0c22074c8e687d7081a3c5461f8f0300722eea043c0450402006c037868f103a30fc01c803717762d4478187c90f9a1f4400587a9060a021c0718060903b103440e4c7d803631f43478c5a98fb08042ae854b030e18742008407085a120c63e9057016e09848ed8c3f163e2f4282bc68f165131f640e91c2963f010c30291cc948f080449691c500360cfc1a8822f0aba060c2a5834d20ae06d42ef90c30f921f441828b1f23ca12045238045074a01842068411187631f401b82cf169a0a9c49c8a450102038c0054a47963e006c8e48407018a083452351c98bbe430c3e883050f9a1ea410083a521f20014045845b23922c9c62b842f0419479682b85df21861f44182892d238a006c0c38f1123ca0e9487c804500862c941018bd4a3cb2c7c20a8a47867e08041a8822f18ce06d419f854b069a15642108c37006e0b3c5a484ed054e13645234b1f8bbe430c3e883050f9a1ea4100801b23ca022c002806f074a01842038715082a05ac60d820d163d479e20a842718ad47962ef801b067e0d44117845b23ca00dc8f38407086610bc1d2804518ad479e1008b61889a3d3419f87110e2a1b547b091e718660a845b051e98e22314a8f3c6451495441688283cea0af0804496833f06a208bc8f390570e222f1a82bc6130aba0cfc2a5874b13f61a44322812713ea120c25b9056a3cf08048e2833f06a208bc2ae81850a96061c79380350bda1fac24191e723d246f43a589f50c8a27ea8f4c20123b6305a8f3c201067e0d3418482cb13ea4796388845d18a5478e0c38202a3c32f1c3888bc4903b117440e51df958600e455951dd85e23f9a8ecc185028e057c0a48bab16ce0bc409d492da38a0cfc1a8822f23b21a1449651d7a3a60302496d1bf161215740c1854b125a475c5ac80370906476c62351d7a3ae2c228edc45d130d47668e2833f06a208bc2ae81850306152c0c38f27006a120c3428c4716122d6422e8201127a475e0c58b94a37f475c8df8b04a3af07f41008bbea3ab4754120823d17c947562ae85530a96156458d823f1661474e0c380b6a3a302dc58e51cf8d222bf28e6c187016e08d487251cb9f2e01928e4d1c908b6115457b51c995fa117461d51c78e221d82810c1d320422cb28e2c185030e00628e1c68f187d47063478b00a37f07fc576484d89f2213480b50878c4a017484351bd857a071a8ddc085032946e62f885ef09d13ab62b38ead0e7546de2b48e6aa36b3b2401783b2a3671644393817d0ad21eba8d1c2c523451b662b291468d931b2436c85cea36310f421a8617080946be2aa854f0a2546b62c889cca35738ac68f840d1c7d46a631c844aa34f0e043a3514f8b12453a1d9c5890765469608282cca33b) (ReplayFast.packedGroup 6 0xa8c30486bd158e0f242188a4293f3154c2ac903b1d5e2b7c556851309fa27e281ac73f15b61a843858ade99672acc0fe8ad706a20d1c55b8267047e25f23e6cab30bfa186430b8ab7158e08fc0288759102a074a3d4c5e5218617940fe80270f9a1f443d48f1720ae0f3c55290d708122b1a0f2c0070c6e079481a8cb295db008400e8aeca06b179c32d8613067e154c1a3854b0cea1d9c3a387070ec132ce00381e5166600140798b01159e30fc00e8cb317761d642f287d1060a40d41d290f900862ca48f18bdca06b101c2068d4518b532ce65985f31e3601a27bfc03523453c6e25b896e92b719f442e8b2883cb001c0028351067e08a44ad81e5160218dc2f98cb3030e0614793801d1e363dfc810c43912dd3dfe30d84050b9e1bf433a4f1b8be618dc2a98347069a15646488f0b18b618746a285cf0cea1abc3b0873f096e1962785c0451f1e21b265ec4f50ffd29f6309867483cb184c00386370aa60d1c53e81e50c26001c31b86750c26001c19f8351045217cc31b8767103a196253ec0070c6e0cfc1a882290be6184c81e495b800a001c31b833f06a208a42f98cb3030e0614793854b0ab22b0c56786131e222b1c00c85cf006a06fc55484eb09ae29f455b805119722b1c0c185530ab22b7c287895a94fb2b1c0c185530ab2078c0a586ef154a2b7c287804b12b713e44268a7d01d6256a65cc70b15c532ce0c381851e4e101c6a2888d158e1024561488d8842105461b4005800e0d440c2833f030e00144468cb319723c9c1148b329973101c6a2842b158e102c5614cb3800a32cc2128aca9967001444684070852105c62b820d01892236002842b111932be3448c4698670d441a38187016e3c2c7ee4c2f89322c8a5f5c68918c52df67c787fe966717c4599488d95ae1a2407946e38d122b5a101c61b1f5d07963b08674800b03cc0c2818703ca00145508ac31e4e2acc6f086891e2a2b5c4388187030a3c9c55985d91f9a1a4c5638203159500160798007000a2bdc5be8689188e314c31b8beb0f2a3e044468c2f186e18742028faf0cea13d4627874d0c021b8c5b04c2f90da219c627870518952fae000816717112df600e8875060a0004032816b02ae01140218c1716da30dc83c8bd0800b03cc0038351030a0cfc0c181871e4e08a40028aed0bb200845be887110ea3c5418281bb00020a540a3815702c22ba45738b87806e3f425bec187030a3c9c57685d90d123f343498b0915f22bf4101c42d1a8900162f88b7d040600125bec187030a3c9c2f886890d262f0c0938b3388e201a2101c5d91bc23c6c5b04005803a07f46f0824b0d121f343e88005008a010c3d483050116113432e82030c6e318a0f2c0f303ca001a549ca930c3e186c5f54a93995e188c5f24203840618743108cae8fff01141fb41e583ca1e5c1828ee310ea1ffc7b941e599662a4c2eb8b871dc621c43448f7316c23f342fe8605185e080c57c8c6318d62f5487c82f303ca2c92101c18716fa2fac6578b0f040643e45994b7d9ea22df47d7902116ed2df68108b7c985f30a46178faf18652e1e01185d7102e0f4428b84cf197200040b38b869973000403281471972010c0c18be9206a2cea65cc183000201940a38157008a32e48b28119057e2de265ccb4920f22cda659ca9315422afc65986010c0a2b7c81d8ab69967009c2eb8185030618ac3d9887115523b8c78a83d10a2e1d642678adb15660afc01a811c9527175c0c28183152618ac3d9887110ea3b8c78a8305225a2a8455480270eb20f4428b8ab3099e2b6c01a8a99858a0472549c5fd0bfe18046598797153244b45494cb39dc61ffa54cd12d15ad1ffe30286010bfe17f42eb87ff15ae2a4e56f8faf15c51ffe011902d079e11343ff8cab196e3ebc65c47ff8bde1ffc657905b19791ffe2f786a30e0a32cc5f7829b8c6e3e72079c00715e203cc601829b17e62aec00e842b02d600043cb83051dc63c5443a8a9317ee175c28b8f7316c2303c2fe85ff182617bc35187ff18152a4e0c281871526006214dd1c51efe03cc60185530ab20a6c5e5903b18262a645b58513237e101c20988a317f546fe5c291bf16c12a660c285530ab20bc40a290790a1d0a6e5c2801b028e0c2454c817b0c0a47045b5816d15762cfc215804300020ad41828bf710ea00e45b0829b17513dfe0798c03030a3dfc09d82d305e22f2c8e291c3170a373c0218aba9eff3dfc8e251c797ee2ffc3d8c5f10f613dfe5b580f318063dfc5e591c1a382470e2158abaa38318145c2862b237f21d41828abb2043055c0004f7f9efe2fec31285530ab240ec28984049eff006c5b58c030c06104c841804f105e1e7c55d815700c531f62e4865c970b175c2ec8bf700722ea25b0c6010c552c7e0df8228952700e401b8ba91eea2cfa3d8c47107d103ce0c3818501e6006234fc045091b05ac03340f3800e179c1a8833f003603cc5fb8abb08421a7c3d88a930b92186430b86150cba2f2c5fd8c130452010c4368035105e123459f4a9395762fdc21085e70c6210c452acbfb008a2a4c52a8062952710843cb87951dc63e04816886d181e1c1c60947b18bce1ec440ec4b70c611ad637591c70d5d1a7e0798bf71576108400d80070bce3dfc40e8a930c6e173c32c869f0e6a1b0460785e10d692a4e5fb85e7069a15646058c150e22))))) (q (q (q (ReplayFast.packedGroup 6 0x10c00e91bf165a01943ca867d1f0225bc8e8c42f18be184479590a707ee074c1698b7509ea116201dcad3003a46fc596841d00763f2c60388230ffa1e7c5f091cf808601928e4c18b16a9470e2458c5ea38344dc0e582bb09d946fe05691bd80fe128c06151a38f5602c2867c05723a541ae00680b6a0b7061c02a80b6a0af2ffc63c900117b140f6631903596ee32545f24ff18aea0db439d4f999806105c5fd4f8f9e1232da7bbc05d1e893d963f188109e13123c65cc48b18c532de2ae85530a9615645938b3109122c92550cbe116ea317c6128c750c2210447cc4a5b800a00346558aa500aa32dc19f835114b608bc5698aa100ae2b1c55b8053155a42dc5598f030f9219f44258f2b157e0b843878ade94b732dc0028cab154a015c02a8ab700a62aec1a883471e122b5c133823f1972296a784ccb7000a32ac7848aa49e273ebc08f4f098c6e184c05a8678996f00146558aa500aa2adc55d8f09047e2b5c11a8acf00a62ab402b8cb70d1e2b4a65bcac7196e18dc42b86790c362b7a784caa500aa2adc5678057158e18440298aad007a074c3ec882d210632de2098ac694b72ab455b8ac70aa60d1c1a6855915be0c1c28c850305c2296a659c61d207132ae05680c0992b055c27d877c98cf2f0c24c8b1898a71dd41e04c298d122c2257bcb0103fa2eea532ca6515ed2f1e30c8fc497330c845c7c13517171bec1804b79965208f45ee4b6d974e08f458c4b65974e3ef45dd4b1b8ece1d1a26dc351068e136a532c1fd175928162458b2293fb2b8c39f8ada879b2f0c61480e516b1039e771878101ce0f3249cc6c10e8d00ee20e803b0eb1207636086ae903710842138c3a8f9b05ac5a0478782be0a8447e46e78d162b5a1f9c5e7069a156431b85cf0e2a1c3c3574005800a03220f2c0651f2e4002079c0430f0e4002071c161000100ee76b8fca8017185c4104005800a03cc0f2803b16023224567800b01c60fcc5ee804320021f5c78a91c5006e00d461f875917750fce0c281870c4a006401b8035187e2eec3ac87d1060a0fcc5948c33080e00040b38b8e87e741ac87c40e38016001401d8acf03ca038c61980c081c72d442a58559085a13ac203842d187e135c0b080010f363c3c2038c8901e6038c8e98b2904822812071c351068e099c3128f130809002e002803b159e03cc580801d000e0d440c2833f030e316c0718f2708e200641148037001610547858c910e0a3252071cc5b159e30fc206902080172d445dd81fd008a007419f8183069a323416785e3054e0b8c8618a451272038c3e48081001500ee0f280f3000e0d4419f85e7007608a41f98aa10f9a433c5638ad70c12061c0c28f271586009c1a8834709322a948e9826703c60b4c3738cb915bd1b9e318840709f21b9c56d871520c62afc40d8aa88f9b2b5c0c381851e4e0d441a386190c2e18548e28ab704ce00d411f8aa915be2b1c56185530a96156428784eb09ae13e453243f381e60fcc1a881e5068e09ac0c38185067e00ec1148f270f5215742a9854b0ab21f342fe86190c2e18548ea8b0d0eca2074504866716611f363e680f307e60d440f2834704d6061c0c2833f007608a479387a9000e179c0c1854b0ab2433c0f091d5003206fc01a84eb161a010c49789fd00ca28143ca80f10cfa2d648888b14961b2f945ea8a4389322c6a4fccf651ced1f360c38185067e0d4401d82291e4e001c2f3840721a622321f9c33f06a200ec11481e5068e0fcc2038e9f09b7099c8e943f3a1ae061c0c2833f06a200ec1148f270f5207941a383f323a6099c30c87cd09b601140208c3718ce2dbc8168eaf1046306c3cf912c89b7136c3ca8f8113f2311c61b8609202e420c62782fb16d927e626d87951f021e5c771902d18ce40b480b8cab196e182417d908316f11f3630c81e3030a154c1a3834d0ab21c5438390630602143c0bc813c8f5300740118af689b7059c03143f3a1ae061c0c2833f06a200ec1148f2703ca2e245c58023008a0fcc7c78b9521ae2e2c30481850ffe13d409e84fb16c90fce86b8b8b008a061c0c28f271712008c1a88347028e018c3cb8ee3016e099c74f8f09064240b40bc9063173100ee0f28007007612dc2f38351068e475c7f882668077001c19f854b0cbe1ea43a387170f521f34003854b067e1ea40c381850032006c1f984db01e6060c1a6855900760b244fc84e90232051c2038a43175a2f140008f93205927e600383f309b627e40604a43886232cc89687971e2a43dc625875916191ea60c38185000e006400d865f07e6136c0f280f306a20d1c39f8a43080e10c406091d304ce1ea438a8cb3080e44b45e38b110f2e3c543ac8c5299672bd460d8c17175601142f283a49487001c2f3865d0b9218c24fcd0d7111a25ba40ec03f10ba1f641828f11111a01921f9c5e70a961564238843310520fcc1f2463389323c4456344db81e6079400385e71542136c32f865b0b922072045cf77011513c613581e089b72b0c56b85e706a20d1c2a585590c661ea455b8267047e27e48de80e515b62aa427884db140927e6571873f0f9b0cfc1a687eb238a00d416547a9867e0d3430c87eb238a078c36780350d7b0c6c165463395ae32cc2f38ab30f9a1ea4226865d0c6617940fe8735004e0cfc1a687590f9227e455f8ae30e7e40d456d82c910d6) (ReplayFast.packedGroup 6 0x32dc784849918f1062e2f390d281a30cfc2a5865f0cba17bc3a340718c3619e201dc21b20b1001e569818b1886034420380710f2e3b8c3ca8f81000e317c01d843880e3001c62f80450316310c1228bbf005a03442038818807740b44368070800f062c6218245177e00b40688407000e00ec40cc06702ce2e4a01dc81916aa09145df803b18ea03442188c850316310c2f2802d080e060c3cb83051dc63c5443a902d07a206ec5b08c9d099e0a5465181191ea21c240bb400790322d5401d8c75007a010c01f8be1165a03a401780bd000d20661228bbf01a2062c62185e5005a101c3dac1611ff621dc41142458316310c0688407007631d4122800d003600c401a800715a62d543da8c5f086232140b0881710461e7c242806317c200fc7a2825316591ed61228ad3008a00d45aa801b01a2101c0b08063048a03441f7818b0872310c01a8b5509ae2b4c0b080450036101c3cb8ee305ee206464e42458f6a418c0688407048a321401d8c750862317c56980450f6a2d540b0818b1886135c40cc707109a00223dac03b18ea03441228c8515a610c462f818b188617b4203833f069a327481688191f0221b465187b503961c3c16547b581a200ec63a843118be2b4c203818b1886327481688230f3e011401180e5091a3092122cad30316310c2eb80d1080e06140c181870046091462f8019007a016c15a8b7516aa055c03387971dc60f4481684cf15323272122c18b0c5203441f78438836317dc89b418d846a20820c5c0d1080e00ec63a8351030a0cfc0c18187086610b46428c5f15a6180c0c58b0508e600cc05580bb017e2cb45c98c070456059c79380010f2a19f47c08fbd21062f8402c8b74831700ec63a80d115a606345aa816103162efc2fc8039030e0614793801d085a317c0228433190a180c20380670f2a0c1433e8f8110ea1ffc841886709ea2dd464e805917c23cac169913702f204fa0c6c18b177e00e401d8c7501a22b4c00e842d18be01142198c85080e06140c1818d00ce0c1443a8867193a063e2738a98831b00e456981850306051c0b58115057630920c5cad3003a062c5aa8037007631d40688ad3003a062c5aa8433190a17642168c5f080e060c0c68c9d10ce21c489788991e2a2dd40a38dd5037506360c58b55007631d40688ad3086632142ec842d18be06140c184e7022e051c44c418b807631d40688ad3086632142ec842d18be056e0b0889881a306c44b780d1165a015c0ad40d192de06c40688b7500b6056a068c7b5188606c4006803b18ea03445698021003a2efc58285f91bb103465698c99113a2f843da8c43036200f401d8c75153a05ec19f81830a9602fc5c98b05029e01bc03089130f2e1e540c6818b031e1e048d18b5501a20914121912302561d2c44f873b12f13266056889d17c20d441a391c8913b25bc0d8805d02b7056c62f48218cfa074a40ad0f900de1f768d187948f6b25bc2108ad28b47183c44e44d3847a055416c86e91f2e07420d8c1b1190a2b4c229c42b12dd113e40a81b8836300ec63a8f1118be25bc0adc41515a501c664e8707194500ee569842700e200ec5828033036203a45f08ad302b62cb401f87b5177e008454e817b00ca43a40c88c99190a187441041b182b6470a074c185030e017400c40718f6a2efc62185e5005a128c2a5855d08f6056c596803b160a2a740bd8183030e2b4c20e803f00ca3e543cb879903ee3b8c78a87c7015643641e881bb005e114c227836316aa134c07780f101d21e0403880c7172609c410587dd0362168c4014f958bca00b449acf950371056e01d8b0520b61ed401d8b05094615741a8833f0306152c0c3827104562b4c49a815b015611ec213896f085e474a0adc7b5177e00ec5828ad3172600cc0178c4316aa10742f2815b154300043cb8ee301e924d63da8bbf00762c142518ad3004206140c38c5f082225bc49a804500ca2f843ca80551f020064019802f188610dc5aa85e50c7e30946f18b75029640ec7f99094926b00ec58284a306a21ed419f827104562b4c208896f177e00842ae81830a96061c0288611239a01940068795015619f47c091d108f51ed601d8b05030a061c0188019237e317c3da8aa116e91ed68df8c5f126a00ec58287b520b702e460347b595a6475c82d87b512dd416e000814f17251ed682d8be123ae1ed401e87950cfa3e048e8d1d123a71a4c64247b5a3a61ed45ba51d3a37e317c550c05312691ed601d8b050062128c62191bf007a475c82d812115a62a844b784370bda1ed40e551bf80ae2cb482d8be100762c142518351068e46fc10c91c9980e099411e8966a0b7416c02a805d2387470c59647b58046039415e8b55193a05243da82f6a37f00c42ae81830a96061c055909308f5416e01d8b050062471249ac48b165900ee03f91bf165a475c01d905b17c100ee01d8ad3237e2cb4251855d0a9601fc24081850306061c8e98f271886115c49a8019006a47245c951d3803a010c03287951f0219f43cb855d0a9601fc240818300ae014c62f8b750c223cac1fb812312e2244c040878080772b4c00e91bf153a05ec5df803b190a10a48e98be100861a1c032824b008d474e8df8b2d00fe416e02a800704a6416a01dd1bf165a01fc01d8be10ffa0154002403b977e00ec62191d323af109c56951d395a6)) (q (ReplayFast.packedGroup 6 0x3440c880e9006632bc5fb4191831a1ca440a80d1000e06444328c790d122ffa0c8cbf717a21f34021819100c921962f8912a83232fdc8ea89ec81c7001c614807f02f6060c0c3800d007a017402b80ab10ca089c57b8bad00ca2a6c5e881911645034640a8729031a001c1a88183068e061c06880e3001a00f402b826510ca11d465980ab03ee089c0328f9517522db44f6486597fe21945ec40e381a22054394818d000e038c580cb1517b2010c5804b1586a20d1c65980bb04c92c063028b0090cb2c9c8e588649603001c1a883471966473413240e381a220540c680e31796010c8e2802f056a2cfa071c7cd23aa038c01f806513db1e5433e8f9b17c11f3605680e38d1227b2068c18d0e5203a4018802f0c4a01742eb8815000e1f340718b3f16722d34344847516b218dc8f18b15007e2d847ca8b5d03ee3ebc06840e381c61e5c771881695df3d1c2f781f700d127b62ae85530a96156459880bb18f11f36006887110ea3b8c78a830507a201940008041028e27b459b91dd0f9927b68ec80ef0375205640a818d0066128c415c43d12dd20560c6881510561ca40748aef13da0192577c0070f2e3b8c3498bea93db010c577482b902a06340c28183030e02ac0fb882b1e8e1f441828065007a0062415c007030e060c05582270d262ea240ac18d000e1a4c574472b90322eb2394c18d000e20545bd87290036008c010801f13da1cac251882b08f22d22415c183030e02ac1138bad08762ee2395c0070306061c6148b010156089c5d68b390be20fb4273882b178a2d947c888668e531a4c395807f000e060c0c38b6f008a01943cb8ee31e2a301c0558b8503ee3d1c3948b00980f11345c98c28970b011403287950cfa1e5c78a8ee3000e18dc03f81830a9615640c380ab03ee089c7a3872916ca2eb430f85f107da196441586d709d92dbe0038183030e315c23a80bb01562c940fb8227007e2ec403287cb1e8d2d2621b896e8e57001c31b8099013600c4017803300fe1cac3cb8065000201140218041028e30dc5a48bb117aa2dbc2eb863f23ba306a395c0071e2a1cac5a28bad0bb206ec32e82a70bde312a395cee30e52205c5a447298bae05ec022860300ca1e547c083f718861ca4395886a96f7001c0c1818717f6011457480650f2e0c147718f1510ea2dec5f580ab170a3f325f5c44d08ea11e45ff8f7917ed2dee00381f7044e3d1c5d44ae98306061c5744815831a20546038beb00fe001c0bd8183030e011430180650f2e1e547718f151f020fdc3448a9f18be310c6238b7b08f23d1c0fb80aa9887164c2eb869318860f3a62fca9f0b2601fc0bd80330062311c5e185d721b21a4c621c43f224d2c066148183030e2c0405580bb044e049a614c47508f230ea603c0070036008c010868916f527b62ae81830aa6152c2ac81871fc627b461b4b7b8306061c62389ed17852c060c18187164627b458c4815902a0632574c01b15d120565fd8c0b0932205458e4ae9804600845fb8ba913db11e4496c2270155205605d892c83cb010c006801b2399063600280c100aa06340f28be11795079600280c100aa0634003881513da0794574801d18522bc2574c005007a01943ca867d1f3619ac002805500a640f20f2c005007a300c5808bdd191200740f2418d902a001c0c689ed93da10546038c5a831b03040038637000a014c02a8815007a06345748af917aa2dbc00e80650f2a19f47cd8fe1046a01c46354ae9800a00f440a80c100aa014c0038637031a2dec574861b16233ebc5884b7b800e18dc00e80650f2a19f47c08fb716d23e6c11a80711e162dea0c6cc5b16022f745b8801d0c22215c0328c910f2a06340384aef8d262f2a574cb0115d22bbc587841710ad309660a8b2f023d30562a98347069a1564357873f0ec1301e2148c57080e108c5aa8c369727175c1e74b758c222172597c6370eae19da532cffd191927b67d08f99082a316c214842318ae30dc5998bea902b001402b80c5000a017440a834700ae0d44132803d001a001c6598af713da2f745d38bcb15de29945e84af7885a1ec24f6c005007a27b46058c8917862c246238a658846092a4f6caed1f42001401e889d0fb20c140328b75048e27b45978a6508462bda597cc0308462fda44ec60b2002074c1238b1c902b0d1c002805706a20174132805b007a001c40a8cb3177e22746058bf717962c746018af10846435244ecb93113a2cbc3448b28913b22743ca867d17c221948888c8897c32f743448be4977f10b45aa4b93800e101c5aa842b16f3108461f4b759652108c5914815800a2dd440a842b084e31c240ac05700ba00f45c98b0116522de440a4b93807a017402d80570d261f765938afd17b22274037823d0fb9227600090f911392dd61a3800500ae0d4402e826500b6001c5e58b1d18062bc45b58bff003a10a487490f918161e5431b861d0cfa3f8460986770eae30525b3cef10e752d562388f18965b0c6c193813e903300c440c4b058e2e3052575c351068e1434865903a807700d401d4ad3807200ea3f5c21b0fd520ae2f8842b0aba06142a9854b0ab2061c01b80e900323f8c02c860316ce055c27d908310563c3c79190fd07da11c421d4a9d89162a9254cc61f04aa40e244ecaeb029e2ba243bc61f2071208630a903e903317cc11381c8848b) (q (ReplayFast.packedGroup 6 0x2ec05581f7044e319c7ca885c81e7000c06683ef09e2029c0798245030a061c80940f380fe01140bd895b01e602b426d805300ca1e5c3ca87990cfa3e043e387b120ae0fdc2448487153e2f945bb84431e56053c280823b046e0b7c09181b30f0103ce1f78cb71f1e03cc5ec4003819a001c06885e70c6e184c1e686590cb611d40fb82270006001c23c84750c2618dc0228679046a20841308f95140a30ea410c00708f201140328f950f2a2f4433e84428007011400180650f2a19f42458679163208d41308443174d0f360688613000e18dc066804507de179c1a8834703ca01943cb87951e2a19f433c823508860f347ce8264879b001c05380bb04c20f340fb8227174e06e45f785e30e7e2fa21e6c96f0306061c05584790869079630981e481eb18dc19f854b01e9033600380d1014e03341a6c5e70c2618dc2e7834d0ab20f3435786c50d82072c7d0865a879b179c41040cd808a01943cd8f290f2a19f43cb800509e2029c00380d10bce15741a88553068e152c2ac89ed04d6227430c805913e616ec3048b0916622ddc1d2806f18ce1e040e580cd03be0a541e682d302aa0c4a4f9c04500ca1e547c083f713e613ec5bb49f3893213ec58b49ed808a01943ca8f810cfa001402a805312b60fdc4f6900109f62da24f6c00500aa014c81a495b8c1218445f2489d87de2c348ea84428f632e548008b828d6b179c31b86130b9e19d42a98347069a156435a44f1800e13c43d846a3879e3b5c0dc44f1913a2ffc00380a709e22fec35180d10bce10d44ad8af1003a12247858c0b1042304a4adc007014e13c45fd86a3008a03440c1818715d211e405581f7044e2ea40328f0b0f2e304c78a81b90bc61c1c607489d800e029c2788bfb0d4603443948bf7004629523d8c0a709e22fec351896e8e5310cc3d846a3880e103420891c689e3029c00384f1084e10845ff8af717ed13c62788057163a0d1c05380e906a209945e5804301a2185c003872915e24354351472989e2016c5b58157068e029c074835100ae09945e5804301a2185c0038ae900ce1e5433e889d0d4740e460544f1a38a029e00680050066029c5fb8421001a001401780a7167e00c45d4803317ee034458290b317e5038e30b800d000a179c31b86a2814f00340688351068e1ca430c80a701c613c242ecc2f188d1ed6395815f1fda1f42071c00d000a00cc07187b50176206e21a896e8f9b06ac45c47b5801a0014019888c814f03443948619001a001400385e70c6e029c7ce47298f6a038c0068005000e03442f38729001a2f545f284db14851ed6071800d000a00cc0688007039e010c44687b509b647543e687950cfa40040e9861118c51f3600d80648f6b003400285e70e5318dc30986a38b9e029e05381e58c6e0cfc2a5867501eb3c4c60a40f38086073c03287950cfa400465c905681c7003400280d1000e038c0c680430c2e00c401780330036003400385e7103603cc07a8b3900ca3e543cb879503ee3b8c33e90d9200211348288b5881eb00cc40d804320e21e5c3ca8ee30cfa400407a8031000e16ec2f281d3178608d42f3833f0a9618dc2e78677184a029e32c80a70cb503ce40d8043000e2d145d6816120e203cc1718795188e312c33e86370b9e1a8c627860f10ba473459140e381a2003478880d1001a001401880e303ca00cc00d872907e6058400087971dc63c543da8c1713e62eaa3dac00d000a00cc018801b0f6a2eb417b91e08f6b1cac87b91e9189518fe2f2863e8e57179482343f38ab2003430b80070aa60fca394c0d1001a001407181e5000e00bc30b85530ab21ca45a083f39bc60fcc57585131ddd1ca60068005006200bc59c8033168a17945a6801b01a2001c0b580010f2e3b8c78a90d9037211340fb9051001a0014017868b16b10796071800d000a00c4017803300362f4459d8ba70bca1ed20c6c61708623f12071c00d20da0346068842b01a20634003840717722de2068c18d01a2300c0718c3f00461cac5ee87cd18b61ca4308804300ca07944ad87948e5303443958bdd0086063460180070e5220645dd47cd81a21cac5ee8043031a300c0718c3f0046001c0c181870f9a003402b8729165201945dd87970f2a089c771867d0156408c40ac44d20051f36068818d030a061c3e68bbb006200623e6c18d0e5603445ee8c030086038c61f802300ca1e5c77185e50e5200bc7fd8b508e5703440c68c0301c630fc3e680e9005e00c45a88bbb0bca18fc3958c2100822dc48ee814715411cae068818d1806038c61f87cd01d200c45dd85e5005e1cac5a847cd81c6001c0c1818718b61f345dd8227006202ac23a8b488f9b01140718c3f0e5200bc5a885e5008a1cae01190e300c91ca60718c3f032317940118183030e01947ca879703ee3b8c85580aa81c7001c0c28183030e00cc23c8bb9015607dc1138bbb0042038c5ee80e90032316c01e805500b201945948b710f2e1e5478a8f81037212647f985e3191232445498a6481c7008402180650f2e1e5478a867d037216ec42e81d3165208d405d90cf087503460c680070306061c394881501a2006c011802118521cac0558865044e000a068c8150e52063400380d101c6064458080e3000e30a407491e3006600bc0188b23168a2eb401f806502c21e5c1718f1515de312a0c8c18d0e52) (ReplayFast.packedGroup 6 0xfb256bce8115970d845564ac78ce6173a561c1ed220d2afe3c883ac956f00c4847485d86f22172559c55508f52ab63229166955304342774aa587aa13ba405c5cf1016076417f4aa1869608c2159c2b30461202e37786f90b9d1f9640587e4953f0e448b142e380520b8a3cec7270f3908de205823689a7010c2694a9d817a30ca54dc3611d591236021848c8d3f105434f4a93882a3c2a15ac41f056929962bd910c94b7107c81546bd8daa1af252ac3911d0d290e2ea8b6081d3178c0744a0586ea45ea4fec4c3232d1b6625286d893e706a48db49ed86ca39aa242c42b090906de01481b692b717ac8854181804a3f2a0bfc02b1ff50126024902281a705fc0694073830201ca496c3690f3118ce1c7863288d70dec23543cd86da0f32451c02d21b1110e0288442913b15b489a489586ea45c2446c42120590bde01582f68a171874285487782da4592432c37d112921762c18e0c8ed315ec3b442b79d523dea0d0c373034107362f981cc83670adc0d9417b8bea05ea410c039212520561ba91688fbb16248d347c780ba228a3d8c0391f8d1eae2b287a9896216a23ccc57323751d4e2c884ad21d91b9e78c8bb904511b8e08881a48d7b0a2408986bc8d6b0db42ba87bb1d02064c73d8e908d470dec08686db059518ce2ca87528abb1b542764501813a45b2278c09f233d136e1c5866904ee22b2243c43f0ad6150223bc6d521c111ae367874487e70ddc72c82c8879b15d40ca43b78de61c721a6c58703450b7e32b83c4848b1bc481841cd8062089c0e6424188d611dc2af423b8bde0a6a11bc02303eb175c44c86030bae3f34011887110de3b8c7c083d10a3e1ffa0f2c0210bb222620d9c0d7076d06460218f9a831b3b8c78a81f482f700dc83d4123805a17941e840f58c6e03ce30e867481d30a9c0dd40e3848e09bc4ca40d185b2373a00dc4710cb1001e02980b68007001c1a8834700060344552801b1596038c0798ac70c2e03a4132848f20722b5a074c00300362b2c0718a5b000e03cc563901b158610640748819005e2acc55490b307e62afa079c00300362b2c0688a9c81c7000c00d8acb159e1a4c55d401b81a2000c52d800706a20d1c07180f304ca09ac07a8acf02462b1c07488651a8a006c5614123800603d456780e314b60fbc20991c50066408207ac00701a20d441a380f304d618dc071800314b611d41aa855d030a154c2ac85e710321e9478890510cb22acc5618ac703ee00b420490a5099e135426b8adb15521b3c0cd40f381c60344001800701e603d430c9039154a18cc56b40f580062aec56786e301e621dc00340f3800603445528abb000e2adc11e804901e62b1c22187d9105a03d456784130932405c56b8d8715bd03d6001800701a22a940798ac70932419456b40f394b62aec58a8ad70d12063456740e38006296c003847501a22aec1a88183068e061c006803d015607dc1138ab301c6101c5dc8ac30812107c0538ac7159e1f24074867d156e0994800817b15ad038e0018007001a03445528abb06a20d1c07180f3158e03a4132896681e7000c06883510aa60d1c2ac83ef01e6099402c8aad0a2213ec4ba40f3800e000c55d80d1154a038c01e80f300b22adc24c844315ae1f6431b882d00e2405c56f40f387de154c2ac8aad0a2213ec4cf40e3846a090411e8ad710ee2ada068c00314b602ec00180d100ae2b1c0298aad00aa2adc308803d000e2b2c2078489214e215c56b882f15be1f6c30d8443046a2cbc57140d18006296c00380bb15960344561841912de10d421e8185030e006455d80e30dcd03460c2818700660062066c5e5005a1a8a00dc00314b6175c0038475080e006c017803101322aa4559865f13fa0bdc15390b0814f00b42f281b88007001c0538003019a0344446872923cd03360018407000e062c068400381a203cc001843112dd000e00380d1014e03cc0668729000613c42f38c370246001401e80650f2e1e54771867d032201545ea900118c618dc30986750b9e19e407a82350cb220540e941918006001c06880a701e61ca461b812315f213c40668005007a01943ca87ab164a0d340378c63048202c2091c0070306061c23a80bb01562c94113803f03222ec2079c00309e2048c62b80f30d16318a079c1230006001c06880f303ca18642f3863703660f1c40d41e581e6001c40c812300062f5402184f101e6029c00380d10bce2ec401080650f2a19f48008c630c6e184c0c881b3986e11e432c81e50b9d048e0538185030e006407980d1000e406c05380e909e20d441a3803d00ae09940bd8819024505ee30b90388247048c3458c3b20ae008c8e541238306061c5e18c4700423e5403281f70f2e02ac77190da81e7029c2788003000a03cc01e8c5701d2016c02b87dc81e700140798057018903ce002803d000613c4068800715f21ad400e80650f2a19f401e8c6320022f5402a8f8e8007029c0688007008a000c00e801f019a03cc5768ae715fa039457a816b00021e547c09017161e18542448b11161103ce00380d1014e000c06680210046179c0798127175a11e41f684cf1702059c2d3800120661e6a079c00701a2029c00180cd07de060c0c38227015611e440d40cd8042008c0c181870e521ea45d684751259000e02280a701a2001c0c18187019a000c079872908ea)))) (q (q (ReplayFast.packedGroup 6 0x14c70d4b678ace2d9a809c51b13ad0a2e1ee828b0031403646581a9122529761c58389070e2972801c36b0e713ff609a900c9ff716444bd4ff38e061c7a528c36914a12cee1938b3a9fdb004c00680aa9de303e47784fe38b2216344f44ebb8bea0fb273ecebb10a91ad635a83cd069639f27e5c8610b51100e02d84029f8f18942e74fc193ce3eee28d89e29f6f271c28d89c495b711e456d42fb85f6143a0f9c1f30c8128ee51d8a2d0a3628ba51dc5270a4228ea550caa107cd3ebe1af8f669f5315542a384ec9f430da40c94f9b86f61d2a7ccc34306720b227c8c59107163d9a7c7c5890e953dee1c5879c9ef30dbc7d44a5186da2942145c4c705153d160b588ea832b0d7c0ca4ba786c22e9a792c5f30cc13bc62658ef0859b3c641f287830bea0b32791c5e90bda0b22789c5eb07d52de61bd8b789e170d744c74a8b92be14a44644907920e24142918a8a920f14a428d8906954300e455046c986f61b243a54f09930624b448e4ef59316279c32589d88137026c00c428b8516409a778c28b21713bbe4b681ab122525762b385690ac625723b2c3390ec93b3e3dd892c9d5b270c0d589209cbf0ddc72f47cd8f9a23540d4891c8f9b06b43e64eab8be20f9256dc5f115b5294e22e8a529d531cbc144904e9d3305c415d817695430ddc019803715412da6029805516d13a1e2b3856513b90d3604f834c95370c3c54d4e7b92ce09cc4b24e6b8b062192609c015001a0472361c6c3182539664968eab17551f7e8a887df14a91efe2c087be8f33021432487989c5b1f748a0914e9c1b08bc01a909e98d73bdc0bc4b0f86da1eec74083cd161e01fc6354df194aa37a675b8aac99231ac464843038262075c1814dd98bce17bc38d49fd8b0627f23dac0230f691f2e03387cb0371068e2c181a29bab195436587448d571aac1494dd18c86136a6c3c39f06ad34de2f786dc98970f2471640a58b0e040c052473786c20c2c44e8e971f0d1b8e36a901e8147160c1be80a30dc507ee1b181fb05460a5c39b439386ea0e4c6254c15850e305265cc375188d0aae1ad82aa814b02940cf4cb7901a32be73f8c0699470d8439d4c9d99f2104c67b46a98c421aa264cc1e706c61e82648c0e10555323618682aa853b3b743d0829d04110b7e1bf82de92730dfc49c4c8986fe0d5a642c5f30cb130561b28c15184131d63798ffe98e31bd43b24c6b8c8608b2633c7011ffd1ab635684cb05252afe1c58abe98c71c846e887228da313ac27686d107d1317e3668ddc98b70d9c5564c5798423aec44e4c4f86222dec4f64c4b8eea0c7c1de4c478b0237a260ac0f11829310e1478300987f1054308889a967f161432986cb0e85207e1cd8b3e878b16141e287470c9a194c40f48098c2e173a3dfc6cd0e851e668a887bf0f311cde40488ab0e6d30ee0eb8264986f0a3c1ab4c338bda072a617c6fb026a13cc7bb8514985317b41164c258da21b0c5634c2186ca15bc078819298370e1c1d648a186da15d43dd8e81079a228439d4c178072427260acecf0555304e36885ce97ef0a243678bf6981f153c23e4c0b86f637c25c0c031005e0b1a1dfc37b17020efa35fc3950d730dec19291788b7b1afc2de86b8940b0e545024c07871642ba5ffc35d04112b1e3388ac684170d741054bfb801a045a5fbc37b15de1d2a5f9c2cb006a0b225f7c37b0db616043a542a586f20414152916c95d7186c575801897d7130c1ea8ef497d317bc32d4abf957e1d525f2cfcf0e6d2f862f9865a97bb1ccc69b4bd9898615fc1ea84e897ab172432d4bd183c601641324bcb8afe3a1256fc73115bd078e13582650c3e078a5e2c58516370dec3678b1a978715fc7924b8197021f725ddc6cf0ece1f725d8c4cb0abd2eae1ae83ae82271b542c18112854b2eac15282c6975b0e6c8ad4bab858e17dc165411382263a12577c2c90be62bba5d4c7bf04152e165c2873a974f0e2c1d7420783ce081a5d1c45511452e562bf847a970b14d43aa4b838aae15242754b81857e0eca5bdceab07592dc62b78b7096f316241d982bf0e9521062cb884096ef15bc1af8b7181da064a5b7c1311f812db61f68d77006608a2578c61f0ced1b161b68e988993132437686c515e12dae2058d12962f0db458b4b6985120bf25aec07f16b92d9611f8dc884870b541c682db0486425a5aec78f07992d6602c8d6096a3101c3154b4d89b21ce2405c28903822edc398880a96930e1c18783ac968b3e9435d4b4186c21ce259fc7010ec916562ca8a5490170a245db83990e66202a59dc6d5021a0b3259cc61b0e052cde828872296630d141184b2f8b2e3a1a594c03309d52afe55f88b6964f04cc1fd8514964b15142aa848296472e8c5d28bb6963b3a048394b199d760f3258bce810f7615d41e6873b00fe190c85e4b158e6607b41ab41c186ee070436982c89623130c7eb4b0f8aea1cea586c18505163a72584c57506da2c240c941bf837e04241664b099d763a42582d19d0f7f1f8c3df4b0186f23eea57ec07f23392be62e1904c95ef01640f04af586960cf41644af1851a1aba576c62f15d92bbe16482cb006a0722424c6f310912bb6369871e956715fc1ea8ab309d12b8e1338ae304d52bae0f7826e95d300cc21e4ae7806242da571c05503c52b7e146835695432a8416742af86ee0abc8644adb8066) (ReplayFast.packedGroup 6 0x2cf47ce866716b50aee11b85f720c615744808b4707de10e4562804520e21e547c0914310da314211bc8890c0624041f7855d0e621524396872f0aae13a47d38237189a18ac43788731f023ca48a884d9168e10e4562914110da1ffc14a82bb18a213d428f8c1922860c4c2e18ea2a2a3155c2a484e922a108de444823722b6135456e515b8aae1524274890107de45462ae9150911324041f7855d0a92155c620888909d2323c26a9151887228b2444c9010aba1cc439685f720c62e0c36e8295057a2222883c5f720c60af45c186dc911331045a98c2309ae441c0b184f911122132846c1592119450e33e87330e621cbc51985cf0c46186c5e98c490cde110a8a0ca31145a1acc5074f7d85fe3df289bc0510f092bc6399872f04aa2bc287fc03521fd240648091358c5a1cc439985ed0b9d429e656906316b52ac65198669140124062ae896e90d71ccc39686588abb429c89a90950c2a186460b8295080e0c54435855106920d3c2ab855d01ca043417f850f171a240420a8ae0920310545588ac1157213e40b482db12012e365648c6d171a2f5c60e8167110144d6435892688f7156c2a4847d103211ea2aec5490aae1572853d0a710d642ce568841518b9429e435842b08262b22441c4811e3121ae8599135225e101c399855b06aa15442a4842b188217e460b8f191f8e1aa45ef8c93110e2b4c2408c8710d6176c4418c8e910f44bc85388208903156c2a48ad3110e1202435c42b225e44d462090950c3a322c2a885490e66156c1aa85f90d52324c7e38bdf0bfa101c18a8c17177e321c31a888310d6323a441c29520c60af45a98c2302c22202435c4cf052a1a8435d886b110542ce89a8ac5212a187456c8407225e2b443438acd212a187456c88210bf244bc568835306822efc24a90b3045d44d620f912f08422b42897c5ed101144ae399872f0d0219d460651278d1e31da888c62500ba10f4200510d82ca2e32885c69317f93f1e39987311f8d441e6498705192d43b6399872d2012438c876868918f6006c64d50ed8e661cb4604801b1801438e34986871819073616281cca12300d484850e18e661cb4349868f159a006c56a50db884a2b3286cc5d708464072765cecb019d429e84a8c050c3a322c86c8b03044e429a86cd0950c3a322c6028353068201fc1178bbf0d1631ca793c4991656014c06a8f27028201d40a38b03003a19ac61f50d582ca2e42404c7330e622022869c5d311311f5602987d4831f00e40c74be3a1662b62583d0950bf21ccc2ad83550aa21524354861d160e32c43408008960f425430e8b0719362f9c2e9804308561e12583c5f9078e1a043438be318ee3eac89587d9160e0c1400e842b09192c86021872f10de19f40e982350cf630ac24c80bd1641433e3408c2aa19711741e74be397b62f4c5eb8bbf17c54326021878497c31ccc3968be0a1731ccc39780f2a1671ccc396868115aa2f8610d8be085cb108c17250a1884231024e4cc55081a2b92493c927158a105461c49278812108456448df8f9a237c4e481a7124d2fe68508bf8a1631a2463d50ab8826107c61c50a78d0a321a852cbdb00a2316233fc61b0cfd425639987310bf2173a81bc7330e6242542e785fd0c3a40dc850c6891891425e3448c9aa12b17cc2fb90950c0a1a3c5f150958d1e409464f50938c0618145eb507b98ba31042068ad09f4f175c2ea8c4c8eef0dd43bb4e9d83fe06e271ec0130895384e7ac855e9bdb12c43228b669baf0dcc0ce4d8189aa178435d4d058cd21e72677c36b0c8e2d9a58ac37b0af6450a3fdc0230bba0f423e5c1ff0f9519e61bb8e9d162a19e23fcccef1a0a34722dfc2d906261fe42df867d10b516fe3fd87f9110a19f42df4d2d880e1c1e1e987069a0b10847144cef881210546884ae78dda173a22cc2d308b1221e10c88208a5f055c27d852e8f9f010403147c984322b9a383c6150c611ade3088fa68b7f1aec2df804c8b7b08d422143d3a0f617ac2f385ed0c5e174438787070e160f4c35b87c91a5a33bc682802d09aa0a8c2de90f68f931c2c383870f0ba218bc2f685eb20f6179c1e98d110d6f10542108dd71c7a384c0b58021054606ec3a887c90f9e0b4c33e88870d6e16fc7148de51dc237b40268d8087a70f4c69584211c710f4e1e984150842384c0b58e291c7a375c6f280211b021d4416982d91dc237b21e9c6470c8a33bc6968d1109aa029c01683d2999f054c66741bd805a06f2847ce5b017e383a83dc62f12dd41ce4588e811fe141b614481c0a0bb1eec82dc8611ced3ae62518eb8a0b315e48a6505799ea102467b504f86e6068a826c5550a8e13a276bc7c70df63b825dac4d517692fee00a8bfa87a73b5c1e94fa58aee41324fdc64913f516f67d285bca09b13a42a685b2856f0d6c13c8647056d1dde3bb8746a08f15dc7424c6b801e0034635503fa3721964399905ca07b0dd43bb83c0a07709e45d5503586c209e432390ef175540ce3ba91769f371b3c7cd503184f20eaa816c30b075532e63ba8cb8a0570e743af50278c2e0ff2811c64d220d3ece39381e71f66295254ec20d15391a7e010869e94a30d7c5284dd586fe3752597c391165d1af61bc86bc81d300a407449f386ca27ca285c05b0a1540861a880030c860cfc117501f8042049a3eac0510fa9406e1be90a09c37)) (q (ReplayFast.packedGroup 6 0x2f7c8468b730df21bdc79345bd804e11ec219890c88f7009c60b8341069e0b2c08690950aba2d542de847b0bb63ce42ae8f45004e425430d882116aa0d4c1a085f9092a2f8c11745db88f6309c79c861b219d16f60138c1706820d3c165810d10422d541a985f9092a08bc84a85fd052a157489786130c2a16f45608c1d184e30ac618863510da209c61685db0d4217022dec34f0692185430c82ff0e5e16f44448a1711d62ac4187827b144116f62a885570a1e2ae45708ac905b613e4541447b86820d3c165810d18463d14568431386363ce215dc5b10ef5094e63284f9196108de35090171f621aea079c47b004e17e4079823721fe0c4c15d8253225e221c5698c8684a7009c84a85fd0aba318462e8b4b15a6184c30c801f17fa31941298bd68577009c079847b05763184569910a857708dc25180270576120433b8d768627009c079847b212a2b545648ad3225e18748718ad0846f08dc0798027212a0c4c4438c5d17fa184c3458c64862708dc079910b0577009c84a861d21c508de079847b004e17e45698c6115aa309c8978fc7160e321a079c47b0946009c84a83ef01e6220c56983130c2610ea079c733004e1cc42fc80f31f3a425430c90e3046d03ce01390950bf203cc55e90e10d162b443098ad881e711ec013909501e61a4c34585bd1916326c30a8819057632c400e8a928b7b009c84a85fd0aba1cbc3098c8717be2064581801d113503ce022847b004e42542ae872f18122f3440c8af3003a03cc60290e300ca1e5433e85bd0cf503ce30980f291373fa440b447b88f6226c013847b212a44bc3098ac909122b62486cf39182d11ee01390950d1a11ec3488683180a184c606447b8946009c60b8295212a220c2408d770cee1a0c444843b0c3a11ea444c6130c2a18646588c2b17ce22060b588808cef009c2fc80390a92155c8e0447b8d1a1a0c645443798ba08de2448c8a81e712246064027804e128c11b912f222210dc11b912f01e6009c2ae847b18822f7c01185dd08aa17de021910488f7243421bcaff046d094e11f8816846f009c251847b046e157461c8253086e17dc6308819218a2bea2fbc2371872094c01384a3086e11ec2ae84551455094e11b825281e708dc079912f0bee2ff401384a308f61a444448c608bef03cc11b912f004e128c23d87330e5e2d1c630868314f903ce013823701e6317433b868d18c103ce2fb80f315a119de01384a308f622222fbc027094611ec39987310a92155c33b890d1882322c22a861d0b9e17dc64784e909aa128c2a88549172216c42d38a96921b1a34013489b8d1a2b4233bc683004f08dc33b802715a244bc56440278cee08dc0138c5d04a7094c38b8c6e84a708dc89a82528f0b1ccc39885ce84a715747a581c9983a0d241a786150c3231b47be8bd6804f1e1433b912f18820724013855d04a624346478c410a921cb4397855709d213545168a3d192e0ee43bd8645096a28d2129c0230bba44bc2ae8c2304a62f7c021848d05721e5c6478ee30bee418c51f817f156e34ba129d12f184615747bb8fc704a617dc5958c8f007e0ae23c2d12f0cee42e464581c9004e1a146024677846e2c2c33b8c392172312233bcb0b0cee1e1411b8ac88f0b42e456c46779616072411b8b3d18ca008c01385d3046e1574399872f0d1e2ff45788bd72126010c5ab8c1d0f0a31b430d8677046a443444d4b57846e1574486851718d12cf60118b0b0392009c2ae872d0e5e2cf448690b9195a1a3c65a8c0d07722e5c3bd81670b3e2ed259ecb0b0392009c2e9855d0e661cc42a48557167a42e46158b570b9e17dc274855d185605ac01187310e66174c5ab85cf0bee32b45da859f09aa1cb43978cb50a2e28f4302864717ce1dec4fb827b1eed2d5e312862117ce43246584b3d961607240138b3d0bfa1a3c8954b3d804e157459e8ee310e2402259ec0270d1e1ccc3988c0d0c3a22342e785f718212c2e0e48681004d2436398872d220d21ae11f8190804f08dc57f8c3918c22b2440c8afb004e21ac62e8be117fa1574399872f0d123194444890d089a2f5c5c98f93239d21ae5f08bfd0be615744358ac916162f5c25b8e9e96171ccc3978043239e1e5433e900114fb29f46324aff8aba1ccc398912f01e6310464388190be62f845818fc70b9e30140138bdf0bfa1874645823f15a2205e02190e481e71ccc39780f3102e2f846228c9b0bfe2b540118c450aba145c64f90630f662d5a28bd0290a2d205e5fc855d102e2bfc84b85f31f8e40da57fc5d70aba44e460648178aba21c4771881718122064579802717261134444481790e23b8c2ae8689193620645858027102e145c85341c98e661cb423d8b3d046e31648978c7316b608dc62c912f18e6072461e85d70aba1ccc397861d0d1e19dc600821904aa2bfc5ed8ecb147d072661e847b0e5a072457f8b5f18ee117451cca390c8e27d25afc7330e5a3c920e4c031039217dc40c8c7708f631fc61e85490e5a155c27484d5146a27dc3258a3c96b71a0463d4b478e661cb42f9821b0cc12d0e61e869318812cf66428c76947f009c86548898e661cb464243138912326a15dc489161508de2ae87310e5a222430182370bee418c5c186dd057a0aec2eb87b316860c4c5af870516c50c4e1f787330e62154439785570dbe13e489b850f147e) (q (ReplayFast.packedGroup 6 0x17ac2e740e392de038c64b86210e661cc42e78ae50bd6108462a40e395ca37945bf8157004e2f24010842b0082019c18288750bb2033c7828bf081a3009c5e48c3515ca0b7464b85d901c6076c6378de516fe10ac02080d11dae2fc20edc0270cfe2f22071c02717920b7464b85d903b6038c61a8ae5197e18042d28f0518de105c0f28fcd028e05540af886f16fe2d8c7c080d510a21ffa2d2c2dd197e1c6c64b8c35004e2f245728bf11f56294c3eb84231e2a31547ba912316c50b7616e871d05ba32fc5728c3502d6009c5e480210e661cc42f485cf1012186463785a517e10b7639987310c2a0f4c2e741db8d52076c16e8c6f0f8e0d241a78b8b1bca1c82354c1db05ba31bc7e38c35004e2f2457280210bd217ac65d8c5521ee1f4478b888c85bb076c39987310d52325c30c82dd0b9d1aa60138bc915ca30d433fc1e502ca2e920edc2d3186a009c5e48ae506920d3c5f882ff05fa379433f40e3986a009c5e48ae506920d3c07182d303b62fc417e805b0cff31bc795886d0fb1076e0718ae50e661cc402e81db18de173c16e8c970a07105c4b742dd986a009c5e48341069e17a42f58f23197627241518a0e81c730d457285510aae038c02e805918de2dfc0aa867f197e146416e8503143519fe02e8c6f15ca009c5e487330e62188c2e783d303ca325a071c03d186a1ccc2ad83550aa215245f880e3197e19fc637805b0d522dfc1e987230bea0b6464b8a5b18a919fe0718cbf17e230d4399872f0c222e043ec8443009a08d45bf8053166a091c33f8cb4970330d40138bc915ca21b6182869e81c730d45f8803d00d61f6441682db10da038c637486d90da2b92071cbf106a60d2402b8b352172038c65a4b138c361cc4397870309ea0fdc2098d2d192d294e1a4834f0dbe3df2241cc551952009c5e483530ab60d042a48b130462120c1028a5296d30e640f48289176e2c340c39021170200645b48c3a981300e441090bd21392426604898c8137024404d4677812e3d6a2edc6770bb5241e4838908981b17cc14d4a9180223f92546c17905ce05c2484ca8d1522147c48449db9d5a276a604c9150356260a5fec915035223325fcc6cf23492fd645488431ced2f9e73f8b2e97c707a413e826a97c30d6c18883ac97b7166c3ae47d586be1f525ebc7751fed2f3e2c88a54979b0e446824bb59b2637241238d42972f02741144b8381c2064a5b8c76b1da52dae1b48b7096bf1dd42354b5b82fa0da45abc3911f652d563238a9e969f0e5c3af4b4b9cae394c3448e009693192454f4b0b86a62c2a5a3c0a108f92cf64308e7496430e3c3ce4b198ed63b9a585c02704552c1e855907a8f330da43cc490d84f6243257fc7751e612bee1b983ba95e30e5c5784af3882e3422578c76f22a92ac603f86d895533b3c43048e9894e10fc4744aa78daa2aa254bc4a7228d29f61c081a4947f161c8be42cb86f60b2a51ec32902f128d61b08b48945b204c42184ad0b5128ae13d8ed4926b12ec4b749318dba1c8a486c3951f1124062be85b291eb177c74e41ff83fe029a476c41508561084710489b8812104c6854889883e3452443c42316d5221673e892c910709dc79948818aea32847f844d98f763a0436284d91d2121361b783c08fab0e2c1d647cb8d620384584477780fe2c647f846f98bbe1f2a35dc5c318f919de07780eb126d176e508893101da23922dec03f08520192299c0410a6515760228021126914ce010815500cd13ee1b586470ace1cea271c1a71195137e2ee8a3e890312046b584fd1b65120627d84f91ae511ee2458d42862f3bbc4bb42bd88e217bc1f284e309be1cfc81f85ab097908de01683d081e715ec3bb40278e621ccc2ae80270bf2305c84a829501e611ec15e8c1f046e133c6bb84811802240463983171f3a42c218bc7330ab60d542a8854917b60c5c3548acd1102320218bcbdb18b2410c3448c810c3631ea11bc47b01e60af460f8027212a157411b8c73225e185430c8c5919024294426816b159908de23d80f3057a307c01390950aba08dc8318b4f02c60c5c63d861d0c3e186c62c90a5109a320218bc0f308f60af460f823720c62d3c0b18027212a17f460b82950bf21574396872f0cca16f487688731e523c3c18b85330742167c3bd8c828b7b03cc23d802715a61a0463b423788f603cc01390950bfa157463f902501e611ec2ae8027212a305c14a8c7f0baa08dc63d862910e2221435d86a1190218843448c010876220a15ec0f308f6009c60b8295212a17e42ae85490aae0af487f8c7f09da2d3c6bb84d9090230042de8c730baa42c411bc61d0c3e186c62c90a5046e32022dec027182e0af42fc90ff0a92155c27683150c5a425223dc5db004e305c23d86d50b79176e23d8027182e1b5418a447b804e11ec2fc90ff0a92155c27685da88f7009c23d85db862a16f625b8d7688f7009c84a85fd182e0a542ae84cf08f610cc21685bd1582308c6168c1d0baa011411b8c310c36188c6158bcf10ce1a245908bf48b7b009c23d83d5085a10cc1a08c17069e0b2c080810d1602133c84a85fd0aba16f430d86230bb619dc56e8ac915b22ae42ea908d09322abc3ea8aa68cef1cb4397816b11da23d445d88f30df21bdc1b688e711e237a431945db804e4254311861b0682305c1a782cb0bfa15745688c5d1916) (ReplayFast.packedGroup 6 0x94618d8f34830300d4851406b879e44941e8404f80421f3a00dc96f00d6006c21584131e0a2b2200dc06b0036013c013835306aa0d041a7896f05e60944129818108562ad456e841f158a17d489182bd092a0b1c5558ad5154608c4150820513dd094e2158ac084a310ac55c4181804e0d3c1a086b105920d242158ab50546104c0c08ac91bca0bf455782d9141508fe2388828846f164444f88a91cfe210c3aa86870b510726454878f13e506361858c1a8283050432386451489050653d8649149501ae035804f0036009c1a085490e5a0d3c2ab814115822ad4383871115c20b2456e82a3030218645e3863115aa17ac2748ac509aa063453f418195c22b041a4834f15720bfc1fa414180d6013c00d8027028225bc2108415175e002c5d941418e221c1c01081410bd6002c82f86310c3206040e484151839072620a8c6905462e320c0c34f0692186417f85570aa2143c3978a33039228bc50b86e104a630c45f6823702d630fa0a0c5570e2215242748027069e0d04164870702820604626821f884225ba0c0c02106921cb41a782a321ee450450887d1124e3c5c0b5888d0a3a23946288a13043e2e3c7708bd28283155c2a484e90e5a30b48a08c1908422b02035c01b009e05040358c23180a0d041a490b317220eec1d38a2080d72b441a4834f00d63c1411f82fe80d72b44770823f17be324c5688043004e2ef4611806b0fb20c1401091008283009c5de801b1846013c399873106921cbc1a78ad1004205045ef8043030242cc11f8c9305fe0b6c0358a1f0fae3c5487b8c8f04a2173c30e8667191509463968a1d004e2ef401085d10bde06e43238c86847f2f7c0138bbd0042308c6f28b7302aa0b643828751191d0606027801b02822f7c6118349069e294c64981811bca2dcc17e90f08303006c611804f02822f7c5298c930e5e28cc1388eb90e661cbc7618250828325bc5688141216642847e38c2316e605540208027177a00842fa8c8f21ee43d43e8414195a205046f28fc712de108462085f50e3d05060138bbd15a200846118c5d008a42cc0a0814700ce1e5c3ca8f151f0243dc6478705202e324a0a0d0b315a205040138bbd18460d041a7818122460b2464782a321aa23f20c0c027177a308c1a0834f058e1e1c5a94141960e25ba071c1811f2644c200dc04f01c6050400d8ad1004e2ef4396872f004208fc60283b90ef61c342cf8b911926059c27e8c5d2172322c30382dd17be010c03087950cfa074c12380bd16550b762a8855705b913f60228415202908fe11f870d19263c1462e8027177a0084549423f97be1c4c3868c8f19261a8430784fd004e2ef42f18bdf008609c41a9834904ce322c11f900114021f5c2108f150b82310488f863516062ee464344fda172317421bc41512dd0bae5fe898c803705044b7842b0e661cb4209841f15922b1485c8ad90d022b542f8801a8577010c175414192de013c0718141086e0aec6024437809e050415d8436890732644074437884a3002179c42b21b50aee2a885490e5a1cbc15d42dda0f20b7215dc3b905750b8638984ec85bb144c3e34251886e31ca0a0c0e30282094416e8c730d22321a16ec2510d26449a128c27103b61ccc39685f10cb5076e0138353068208a45dc8b0a8283038c0a08c4118e606f620c896e828305040278693187a009c09387330e5a2b3421181bd03ee197c5f4844d18fe228c771887114861c3464041bd8846009c093802d0e661cb40668f47089a1f4432c8f170bde223463f414181c62d0c071804f02821a3c3488c72828331dc643841b0e26321c01387330e6217ec64f81410bfa173a0a0c027178200b428b40e38e2e013a068c0210b45013e0718c6f009e1054572404f8282325c0718c6f01a2013c38784f9197d013e0a08c9701c631bc0688a2f037a32d4304804f105e1f6c0ed8bf100a2074c11bc72f0cde28ca0edc5510aae378c288404f8d6e0fdc5f8804f1bc62dfa0deca2f0282325c0718c6f01a2009c5e487330e62154439685570c2628c438a85cf197617442f58c55037a209c35b8bf11bc60f4c28c41bd805a3b8c78a82370d6606ea0a0c0e318de15443978557082606f465a8141197e143c27c8667152905060de8cb501c631bc06884130c06009c5e485d90e1218ac65d887110de3c547c080e9210612645b18b7f166a05b406a82f500a6050427a87ff15c906f60718c6f0826180c06887310e5e06f45f8861f03b60bcc384870315ca32ec27a87ff200e219a0edc0e318de104c2a88557197e143c70c41bd8826009c5e485d900a206f465f8b61200e405a0dec051004e2f2420986030bb2033c6e7886f05a63e04589418d8d42178c6c0888b04a2191c0de40e381c632fc2a88349069e155c0ed8c55031a2dfc28984fd0f8e2fc418382e115061084572418d83b6038c65f818d21be325a0c6c027179231542f2802d01a21cc43968601083e145c3d98f7319762d8c43882bf01aa05b4771818d046e00bc2678d370905076e0ed8617192e0b7407181db0c4a185c5f8861515c9076e0718cbf004e2f242a8855703b6325c2ec85a516c221bc33e867f16fe144c7f087c717e119fe07181db0b4a034457286151d5e2fc230ac027179232fc64b85d916c2008443a83050086019c0b38ba48b4b076c64b82dd88562b920edc7330e62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ac0c8843320be002c6e484991b6506466a18db9091606420dbc0611a8606dc6b9805b1b66062e0c585eb0866417c11ec4991b9106de6af816100c204840b881b700be185c21788eb12b611d20dbcd430c3201744ad8db30317122c6dc40619abe0184029805700aa35cc6748db31b26052400f8b2b0ef901867908db300c236346748b9d15b2364c6af8161003e010c64a877d082a35cc27a80670f2a19f422184591e5501866af818b1b261ff46cd823d1b721e9486b8d351b6633a40fe802902c2011417180611b961e5c78a81b70e2a368211ecd5f0316364c25187fd1b36186401485eb047a101c2178ce9019236cc0b0804509121be41718dc90012372c31b8adb08f21b5c32c423d8ffa366c67484a30052109c0b080c900022ee43cb80091e2a23d20c5c23d1b6610bc10690d71b9236e4341818b001108f60248d9b03f202f46dc41f98092366c674841101720aec2448d350f2e372478a825b20ca3c0c00441919e4236ca023c0ad00922e6c5cf8ce908521a1c0234049809233a2065c6891b9101260658dab084206446e080cb1b5617940108043009236cc0128d3503f2350c86b8db9168217bc7ca8dc9089a11540fb9051001106460658dab009236cc34781910d12002411a8cb31b91032e02180491b6608f46e080cb20023ef46e48d43041a150621684418d2636e2065c0210fae19f478a80cb1bc223d42038d351772002211ec021008601246d9842f088215046a1823d215a1e5c3ca8f150cfa23d40e980090b762ee48618d348a8301246d9820d16823722220c0491b6611046a190d708eb109c6dc444184e202b42138db90f4a03020fcc23d0bca07e447a80a7001207dc220819108ea37020c8c0430846064433e80ca88eb41446e484211681110622684750bde36e20fcc7d1060a1084856404980921054674404999d211043088051004207e46dc80491a6a009440b85df168208d400490651b9107e601084410c2201442448dc90576184c3cb87951e2a19f447a81d3001208d481c4049804201243ca90ad03f10126308867d009207e2220c0511b8217642a08ce90d2600942208db88a83104c6e044419a6a014467480cb0cfa2dd40fcc0bb1a85032e010879500c901ce0108d4300ea01fc5cd8b9f00aa006477c85c10196036456d8d731b56010420e85e500ca3e54244879703f236cc7718781203a228c2208073101215ac289858b09a215025a0c2bb1f2e2b0a59ac68d00111ed607187b51a6a17046af4b2b80a6015c2404b1382c2055c6af85c11ae512d625a8b9496170e047c74b078bd2179c3a142b988420ae2581c18522324082440c3c9110123a64bc89710ae21914474873a89c7244c271896c8e1f0e640f4826503ae1cb41bf870f2232061461b470f86fe1cb41cc81e920423cf43874aeb8b3a1bcc3b3839d0ec12b762ce8adc95cb140480d4213804e084a44dc027210d06060138180910f105444d441b8836221a570c04322612b7609a8c6695b3009c8944ad5804e4342566c02721452b0e021900089e70c8427948e58b022392550c1a716ed2a762bb8e4c8ca305b4848446d80ae2a7216ec46d05b90a763288ac2848f0d8c14e41fb840a07ea121c2470485188e3118aea81cf00ac07347938b2e1e4a405ceab15410abe01382ae874b0c6c4054025804a0e92094c02702511b8e19386e28dfb167437e87608a331dac28c8b7095931d9c6234ac58d9a0e040838f61154a13bc5dc8a1c95830e5c3b7826c90432cec4108aa695730dfc32b8fea956b1cb46444aaf873a0d5a555c37d172d2a8e2c88dec8117009404581b883ab178c0ea42ab86160a1c1554a9586360b22456c6cf1bb919fe33f88ac95071eec53fc8610f5529f62668a5694f70c846174a5b897227221d8c9f90761294e1bb82309497159c73b4a458cc615dc6a34a438f7627ca519c56716810ea613983a894630d7c5bd8b76943f16443aa4a1d8b1229f250dc36b1bd9285e1438b56942712ec3314a118eaa1a0c2d44a0f82ba059c0b48cc8941705740b381531985280625d8fb493df229c45587e30f22082c19983aa939315e4825498d8aee4532279c13509e5249e3b9905491cb1b34742488b86ca069c627486d8b3a31d2150c2a11eea058c79748518912337224fc4a7093d209e36d90ba9013185c83a426b84d60a6c13247db9136341a3e7cd650db91ece0f890228f0f09cc7c3477f8eda18d23a8c5990dff1dcc2d945198a321d8237ec6ff0dfa173a399c36121de0eba374c1e90dd11c3e0f48be304fa1ba61328eb1181a08a2363c6431ec11aa62768b8709d119fe32190328cc31eec74086c51d4e1ce231ac57d2289185625d85b6889f107407141d58042010c22781d48427084c11283568c1f00842088b7c8c0f166c33d45fb894e224a2fbc7470a8609143b045ef804610742fb45c180ea00bc24845b5884244b22d2c37f1272375477285a38c9e173a28cc61b1ec63b9211dc23b0c6e1b1c330451180ae0ffa26acfbd1f2e1ba21fac6370c3a173a1d3c579097216d21a7c37518a50d267498ca685ff04b4098809a85fb00cc56d83ed05e717d43a542dd8c7201e422542db883a2e8a163c6050086176401082c703aa0b6c033830d210a033a16dc5d920210b1e30285d90efd0af620085c90895011e02180470575094e2ce86f30eb9) (ReplayFast.packedGroup 6 0x372424482e2803b36845ce8407003a36cc02e81811b1a002c6d58531003f372c3888dcc803b33a46d0861907de007457b8d7302aa05dc28a88dc803b33a40228407001636ac5ce801d00aa1ff40a581811b3637246c686090bca183c01280e91b7100766a1815b19d2101c6d084a302d601140058dab00462e6c5cf84990926125c6e482551b3616d415c87970f2a372c7718f151f02418c3ff8d8d0b761be4091875909a201aa005cce9007637040108d73001636cc02d8f208017007c01d8dc1001636340728da1173a00dc0108d7315aa364c06a816b082a011c6a180530b8234d400e80010efa1e5427a867d1e560b4c0a240478076062c6e04021803e00ec6e0800b1b1a03946d0816b024205dc0108515090223c2010c01f007637040058d8d01ca04840bb8da102d617ac01b842f1e42444c866912307d600546c98dcb099e16fc14a87b101520452005c03b1b8200840058db2804300ec6e08415008a00840328d93008e35cc0ab80670f2e1e5478a8f81210618246e4804f0316350a027c7fd04c2366c83288f50011011e0328d93003e00ec6e0804f089a008401b80d51bc601646d080190d3e011c03687971b961e9c89184331b7211ec3fe85c11b36445c69a4065803e00ec6e08415006e01946dc87a50e5234d400485df040a1572032c03b00ca3702027c01f007637042f58037219a0fa46d984331b72013c6c98065891607e46a1404f803e00ec6e08037219a36cc0bd8dcb008e36842f583e9086636e41f684cf080e378c6b985150902055c0278a370f363c3c252852c808f178c010869f0546097201dc01f0322101c0238d93036236cc301803b02f6372c0328d8d03ca219c0b5815710de36846b98f8100b20bc465e902e80cb007c01d8191008e364c0d88db30c06101c2fc806521fe35dc02c8da1099e42346b9403b811636e40238d93036236cc2458d4300aa00ec11d408b8322101c00f847308e234d4004808b1b1a08040a38157031e35ca045c46f08e606441eb83d5008e364c00f803700ca43fc00a805902ee224408b40478322101c00f86050252022c3cb87951e2a3e0412083d5008e10b423984711b6634d400490831e0635cc3288d8c808f064412083d70252007c02390ff1b19011e6dc8241008e1a34004847901850906045830510ea0644203801f02f6372c2ea80ce81170644203808b057636320c7c0d5006e0f54239846f11223dba045c1290116007a094c191080e36841638d8d0252101c89641298c0a0644203801f0f2a0c1433e88751e7e40946b98dcb01aa05ec7bf80a9031d019601d8d9b036236cc02286030322101c00f8b9d174217e487f8da10d1237240948d35003a1a3c0328009060a0a6c43a90251b9605ec7bf86a70d4a0904109875b04be19ea094cdb30c0606442038629003e05ac21d800108e60c140bd8875204a372a01dc1b11b66180c0c88407003e00dc5ce803b1b4204a46c682a11ae6055c8418f8d009d0a8643b801e8077007c0b581e51b1a17e455b803b1a6a002400e90d2836306442168db903620182125c5c11a6908ee3498d9a836306442168db90d26366c54c8b34832306441848629003e448c38f4191803e36840c8808b1b1906466d081b11b2633a411d801f032221dc6b9423b828e07941908ee11b6506c66748021003e448c6e585d5008606c40a3842b1fde033a0d8c0491b3633a40218021003e448c6e585d50c5210ac0678dcf10e20b4c38c8f150772414c0dd41918856055c475408b8bf243fa030c6871b91007e0458d9b00c237046af8b9d19d210ac00f8db3032236840db823b1b1a00e40d8889b1b96364c2ea8fb8847701846e0808b1b36007c6d981b719d210ac6af85d904763ee46c9423b80c23704674808b1b36007c6d981911b42357c0b0842b20f201740b88d6111d6372421686871b7106de30285ff1b26372402e8d608323007c6d980611b8233a4215808b1b36357c0c88d8d058e3c741508d930bfe0b4c6e482551bbd06460308dc119d2007c6d9842b0116366c6af8b9d1136364c3028485060a21d481290091b96002410d8bbf1b721a1c6e68dc90e7e3efa00fcd5f19d205840308dc10856007c0458d9b0c0606446d08f1d113236342e98ad3001106460308dc11abe33a40b0801f0322363401c81b10586372a0c8c16103c9056e23d8db881973c146c9408b8116350c03080cb1b6637040ad81b70321056e2208dc0819733a40308dc10882032c6af801f00c2056c6e040cb80c237040658d8d0d1237242fc85d50ba6372c00484710c6e196439f8dcc832310b47ee40cb8116350c0308411001233a46e080cb1b66105c34980451b72092c074c0bb1a69032e0248d931b82032c31282612071022e674808b080e06446c680491b2601846e08d5f005200fc856824b08521e5c69a80091e2a17c423c8adb1e8e03a40fb8dcb0476032a214c06108231a3c6e0408b832236340308dc119d200fc3478009177234d4125808b0d12105c0068dc91a8a36ca171cf051b65022e2ec806f03fa022c347844d1ed20022113c68f001106466af8191003e33a20c8c19119d106de30e80ca832301846e08d5f02c206440db85411b6506de05682710d1e126424580091b9236e459982270181064626a8d931e323c146d9868f091600242388db880c333a403081b71a86)) (q (ReplayFast.packedGroup 6 0x11c475540e586ba40c2071c59113c9034e1ae8f90819f0e5c1ba85850a31032e0f7807c8127006408a811b0126068a05cc035186502be4098843101a39fc1c585910ace284401d40a7a0de460435d914e81171db45ed408990f621f473f8e81170901ce316896e80df01bc03988c101e2242a039c0eb01de2542037c94311fa03b453b406d854e2d140dd406b8af216c42a784f1013e442452d406787223a22032c4b70191018e2be8fd880c30de41a640558c8e0122027c4ad1ecd01361c08ac8809312b42b38e82808f1b345ec4045868e154c3b14043810a2c14496404186d621543258f488077159c39940258d86160c77c8e8480473b8417d40218b0a1d2a00ec7732091002e00e8dc1001636ac20f801d0016008421e80230016007421c8020804700946cd801d1b8206dc0128d9b004602f46a14023803a37040058dab19d2008c28b8dcb0bae00ec86c84cf202233a400e8dc1001636ac01f82b51abe43e41728d35028e05ac0ab802f1b4208cc6b9403b803a37040058dab0bae3b32012c01d1b821a246e48227003a002c0108439004a364c30f805d080a36ac67480231b8218dc65980f504c2097c2ce8d430ec242b43cb8ee3111a2e4c6e5844d1fbd00960058dab003a37042eb80cf19d2002c6d5801d1b82010c43788750cfa0c147de82e515c2350c5898d348043008401d8db3001636ac6748023003a370443a8305008200946dc4041808234d402280bf1b35011643a830510de19f401d8db3001636ac6748023003a37048568d43041a3f746e4862510d6364a020c00b1b5633a40118875060a00ec6d990f91a863f7431291cf1b2500ee0058dab19d2008c00e81f51b8100ae3b3865e804b16f46a1820d00c100860058dab003a37042eb8fcd0c5636cc00e8dc10c0a032a00fc5cd0cb90076674803b003a364c0058dab0046007c01087d9060a1232010c01d1b26002c6d580230042010441140218042363400e8d930086002c6d58023004a36cc0228d7300b63c444468db91b96011c2dd85dd03a6002411a9065005637241628ac31abe366c45787c908ae34d2023c00b1b560f3c0bf845508ae357c00481cd1a6901160128db30042363400e8d930086002c6d5802305b2013442d81d10c160f3c11a8dc920ca002426f84551a6a36e43e490d71b36134c6a14025803a364c0058dab0046009441780418f3e1232012c01d1b263cac16a8443046a212c0108d8d0d6e009400490650cd63722012c043001636ac01185dd0ff60f3c0128797091900ae11a801d1b261fac8328b651b3500962c98d73001636ac5cd8b9f079605fc6af8041006a1e0403680af0922350a010c01d1b26010c0058dab00462e6c5cf85e5003e00843cb87951dc63c5433e8f811146048c05381bb21ee15ac0fb8297053e00946dc802b21ae36cc2218f2b0d6e079c16b84bf0b2610fc42c402b9b9617a40fb800b1b56228c226867d003a364c0248d9b005601a400484df017e34d2020c4c101a6121a015cd931b922ed487d4025801636ac451844d003a364c0248d9b0086008c07182db1a6a002482880b91b9243a46a14021803a364c0058dab003e008c246401f801610846d5401d804a0084674800b1b5600746af802b0c32007c3fe8d43007e01043cb879b1dc63c54787804f1b421cac6c68f4b080e10c46d984d70a5e12646b98b591b91010600580451b55007e0108ce9001636ac00e8d5f0056007c6a1803f0082208c3cf80458842018a020c01f19d200746af8619001636ac02080091f8a013c2038da10c7e363440c80c0808333a400e8d5f0016291c6d5401f804a0084674800b1b5600746af802b21ae36cc206804500c61e5c77182f7003d0096674800b1b5600746af8b9d1b7210740128da10c7e3634020804700aa2b3401880c8808f031c020c01d1abe002c6d58ce91b7210740128da10c7e3634010802b0ffa1f246a18d35007e01bc22b80630f2e1e9c0738088804b33a46f18d730082002c6d5841d004200746af802b00c61e5c77182f7008d0086674801d1abe057c0a48da11bc635ca00ecce9004a36e40058dab0046107400e8d73008200846c680e520c636846e581550bc2018c3cb8ee3079e115422b8009103234d2010c01d1ae600946dc8021007700ec6d04021801636ac2f28041083a008c299844f0f2e34d47718f1505b60f3c0dc8009089a07dc8288dc9091e002c6d580230bca06e40fb841d079e113416d800920a237240178d430ffa01d46cd80730155007600e84f50c32016401084051b6500865ce8059030236346f18da10c322bdc0058dab004a36e420e83ef008a1ed46a184350041009600e800b1b5633a401284311b6612040228de31b420ae400f402599d2002c6d5801d09ea1f1c6d9840d0c323f140048b9d0902378c02c8af71b420604012816b1b1a350c100824a809f002c6d58715111a372a023c7151b95007600e803b8e2e3732010cdb9015a031c5e3825500121a0c6e4401d8042350c00e8ce91b4218640128f7715ee077c6d98d7302aa002c6d5840d145e29ec475402585c618647e28009004a366c12a823c804b002c6d5840d004642b43cb8f1503fe12646c6824d1b91008600e8ce90c32002c6d58b9d00aa1ff40a581811b3637246c680211b72435c7e28db300121034022860903fe3e0c1fb40218296) (ReplayFast.packedGroup 6 0x445436a89e282b7056c1dc826d04160e244f5867913bd056e1dc826d04160aec4ef82770b1e1ea433582c310c60d6c1af887f136624ac34c86cf02b50ee61dc856513850ee6105826d235a16a442f8e7f165e2732136c96d04160ee44cd826d1d0e1e044ee426d91b21d9c1368339159216d629489d6877325b410585b50e020ee44d04701919e1d9c136833915921be22dac96d041616d413b8389007625e233cc2770077191401d45b592da082c308858f0aca16a42da88690f2209dc736896a8c3f07ac0f6844a8b6b16a4434879110c621fc469818d04ee19ac16188d10d320d7c32188b90b123e6a087c76704a503f60c1839b0e02167440f872f05123aa408780fd0cf23eb430f81390b691e6e48e89ed134d1e5e11c812a8f03163c1b082c28d4f0e241398baa8c0b0d7c60d44818c921e02105c605035a1f3446c88cf04161a9c470420b835a23642408ec920de238c03f88cd165e079c13988b11dba1924105478786ba1e1a3cac9830a5239ac4e246058c0a1f3446a89cb132e19ac29489c51cd6260c02ac27500a91e26597836d1bd1181624087cd235a41bc4cb89c3139a2d244c144818e5a1d9c2ce82530f9a162476483b3236a085c30284808f0309d434c41f3889207ca3bec70d0a251dde3338b2088533a0484484288d8f1594363462787f218b4313475b895a2f3237bc4b31799189e37b86268dcf3c64373822a8e9f179c614474b8a86402a39fc59d103d1c763448db68d5b07ac03e43fb87f6017a355c3570d5a1aac28945418e8a150438e4143828633140b18cd88e73170c83b47338b9618c2398cdff0e56394c3448e568e571a143478e548e5306143c4446f909e08b2233cf6b1261078e1ca837108ce24340f18ebf1d7a2f747ce41e3872a07a40f18467002a11ba387c43b086a0f4c1f646f98a522672378c56b08751bb62a285bb1f16143a2f9c22f0be608a2196c6eb1d0e0cb2375c9df13d626cc172c58f05c91ab62ab86ad06ad0cb62c8879d16420cb44db8ded137907e64d189a1132607e44cd46e986ce0d944a540eb850e03ac64646d78856107c68446c789622f3235bc581104d09761b6825c83ff3bc419381fe8d6b3f9c7b746a78cd60982352c47308d51a7e1f285f5101519b632086c88ca3130c287805b1ffd18fe1c58387137d18f62c286c88c6f2fd444e43d787ae173a315cbd90f962faa308c59d0ece2eb2307c9c5134e308448e460d8ad2158c4a3460b8ad2158c49146098a26143c0998d44862b0c541164605830a2ec2301c03702e108ee1bf86cb047517e639781e9155d17be36e871e8bcb191465145e18b860fb22efc58f093d177631783ec89bb13744e245d98d0236da2eac63d0ba701ec22545bf8b8a1d84038c0710ec504de09c8137003116f67fe8f0509e516ee2a290be85670d2c15945b585120c1a2d1c38b17c1106e8d5841b15e6387a2b5c62d0c5e173a2aecc17218213a22a0c6ed08e514e6782820d1d81132e00b84cb14ad06361ad818c89ab04cc26a4533950e2a1444e8a6e8a630c2c481452f8a52278a296c529138914662b1856513ad145e38487dc89bf1acc4eb4477898615fc23b445f913e229c41b843f232a117a26ec5271381135e00c8b270e1a07fa26ac12f0031134e1fd8434898304bc07b817289333eb41ab42cb9bd22f3a0d9c3910595007e0d983371616171c00f44978cce2102249cdd50489123e122902a891b0a3c183448b8ece37542d28939158e1bc481544878d8e1a62242c6eb158d12061c08bbb1592046a23dc66b1f9111d62b282b488e719542d144718cd6127a237cebf0525116638e87070e45113e3218b2488830ca477644339f9e21e2218ceb7113910b62b385a91db62152214c7bb0d6910463988f3c87d7301c4f443d98712267a1e7c1571ae90f2e73287831d41091e740872519463e1429c824687730d8412e42fb8cda1d3c306849a85ef163c161405586d60152172c3671bd9057e0af873885c71dbc6c24291872e1dbc8ae42139d6208a4374829104250b6e89d885285b30c44119c38b04650b5e1cb8b1885ab1dbc7fb42cb8cde129474642c7871609dc3e08a54858b0e2c81a423786ba39e2057c277015e220a044c089046e1a5a161c27707123d9a15dc66f1ef50ae61b681211f221a147bd42b5895a199c7bd42a78c8e0dac151c4ad16cd0a860578ba6853f2aa43d5427b84f60c947bc426186c209dc449425f87b246c212ec58f1bd909561bf82df07ca3aac2fa8744849b1b545ec424b85222072120c6f70e3908f637b8ae6847719543a541a586fa02740d24233996e0392113c4ad1f9508161ea84b7209a11f2100c84709b907fe8c8801883f30d9c55141f5820a3bc48b68677026605c20f2c4a90b51077e09681310ced07461c0858905fa287401b817b07da17c458541238636048a0e6c7710c6906ee41d87c3125906e6255896e836f3bdc00c83e109d501ae052806a8363006c2af41a387fa0ffc2e1800d07d10646657889e831f09dc1b084a70cd6224a0c5c1a7146103be1ea80ef0d622acc82686430eee3db20c0c4a7108105fe25d8f4e82bf1ac439d86431565056e3218b0a82ab09f4387414b8afa16c20a4c5791df904a63228ff082470a24165412186da2d9a077c57f16123a4407088a916ba3fe2076c57b0e9503a607b867681cf))) (q (q (ReplayFast.packedGroup 6 0x6b42b282b512f5075e15a89be83930df40f4809d0be504ee0f48aaa822306b4088830f146a3c2c60d4111930210b44de4093804e058c0c181c902b626d4049879f02221cbc2ce88490de619c429489c50b0621b432884cb027504464e6852902d205744e281131cd6269c4c1864906c60a1c1c784b10aca10fc8ab875311621fc441982a903fa1192049c027039226d40b1815b10be218473f8e8101262bac4e584fb0f29024e8ab89cc804f0ee40138083835a1e7a013c1630392056c01383b31d92023429585291382271477c80b503ae04e41fd40278392056c0b183b90f3e009c4c184b10df60b4c0c1856509ea272c0888645114e20dc43f865f0012024c3a688490dca199444786d921ce14a434a8ee30a56020c2eb83d08127272c322859f0ef6059c69540278732060c1be81e9013a09f41d28aab042606740138035016a1ca404943b982c6159443088691d021e441dc81ad0bca25e4837861112ca40ec1c5897a87732184740883302c6060c0e4815b0222272c8378ec9130601fc8a9411190aa2ab44c18367074a269a07fc11101fe0eb605980b50031084e1cc818306fa07a404e827d04262f8a12ec3c921cd058e0e487cd02c609743cf856510c221a43dd8e810f2212c42f283ad122a24a41ae82791cda3e4448d861112550eb65508e73125a03844c488e5131d09763758f0882c707240b187cd0f3d058e0ad88611d02058c8d087670f85058e0ad827d03921f3412e81630c7e0ee448988690f2221843dd835f154239cc1d680e1061e23944dc43b990d21e4431f8be110c23a043e383b9123628d449443b990d21e4443084290faa076618789a482c709740ad827d03d207243e6839902c60dfc0aa80ad016a1f5c5818665156a1044760828f03b2070a0b1c8690f222184740859f0ef61f1c0b18ba50b460cbc48c425d90c21eec42f8e7f02b609f40e487cd0aca273412e879b0e5a0cbc1a7d15713690cbe18d83b882c71eec2b289ed032a39cc03f9021074a26cc0b187d484bb1eec4e5891d162e1e6a0f1c35d122907260ad839504fe07247758afb069e0c9438981e304ba0c7e294897284bb0dcc7b88ac10986160c82784e900fe0f1c25887b108c620c441b8e7f114e0974175d15712d5078e13f81e90e55072656081c902b6078c4f58cb90f4d078e13f839503c60d3c49441e38b2209fc1ca81a903c61dd41c9884d0f5606a42b2885f10c239fc3dd89ed22ae26920f1c1a903c61eac13d8861148626c20fcc0ad0bbd078e14f898e83932b0439a815b04fe167c0e481a9125612c432281e30cbe0bac42a889f02ce05a473f81f922ae246a0fcc31f1a01078e0018ac112560dc413d8f710f82246c0f1838f015a1e4a0e4cac1039224ac2c884b11bda33bc3e0827b122907265608735110a07244c8859109621ec409041c995821cd413d81f90b221f2c0e489b283f30dc413f88a114fd056e0ad8ac103f10156335805483f30cbc24081f91335120619789de83f307e419788d883f3056c19781f9035224845e788b11d021204256866920de261c1c882750b12164433f448193ba13ec4c38e6b0b690cbe19789a3065e233c0ad81f9065e12c40d4891709023b24837807f12fa19243c086d9106220cc73f887d22ae1a644ca8271072512060ad832f03f206a448b89a10c8a12044be84fb114e14a441b899d1562413a240c1f9065e06a448b8e6b0df10cbe19788e3065e12c45e78669116a21fc24088cd0fba056c140809d195606ca197c97b065e1f740ad906f09622f3c33488b510fe12042948cb913110cbe2c881f90fba056c2588bcf0cd222cc45a87f710fe1204294815302d20cbc4c789891be2044c1b3897e865f0e441b9828110ca02747358f710a86375c4f189b90dda37c436f832e8fbb40340fc479d925a02145d4472b86e602745558e0d1bad1c0676f8b6a83f31c040fc815b1582277a380c1f91336056c3ad851919723a1a196c4ad0f3907e625281f884bb27ac42a899083f30974196870102b62b0446781f902261be212ec32d0e020972375c58f150509764d0825d122d0cb60ad8701065a0a045608565179a27ac3748990865b056c3ee83731ee22b0438085650e560cb40898bcd0f4d0cb6196866f0dd51f760ad8ac10e02159473a856510c23a045e687c68faf217c41e85de8fa3238c29589d48f9727ac62d89b28f93217449547c186da1f023e3c92b025227aa3e1c9790252244a3e0c36712311ed67f680c08f6319144fd47a986862bba0e1d11908e608bc11681ed1f5a070c2e74701894a1c040ad872b19721ea42b28bcd0df11ea665c872b0f4f14a44f2472b8e56217c3cfc58f0f551e0633389a28e5739fc4678b2f11c51c06560815a840b15fc10246ef8d221caa0a1ca0f028503ae1b280ea89271d9c24942b386ee0aca374c58f054d12d61ea84b48b4706b42d14605864e2fe22fbc35b0dd1092e377824a85230dbc14845db8ece17da0fdc72503f5090e39382428a6b0d744f743498aee0d2223ac1470bb50ee61bb8b6885770e241c589a284db0c3c302415b895a056a105c31106b62afa0adc2bb02b609b4105899b08ea268a15dc99702b709b41dc815b1d0e0aec2b285690a6a146449086cd1ba22c2a15dc56513bd056e1dc820b0576056a214c3770f761f545508e7306120c3c0708429137a) (ReplayFast.packedGroup 6 0x194063871b8b8205da089c03b0226259a380c0e10531044e0ad8ed9201a2b040ad875f02261d6c35bc15b11c61f44294824d13c9044e446811301f91ab647081a912511a9637488e08c9f1ba473b870113c5184602a89288867079c13a843309f5179627d8978876f06ac49242459312149c4c241f5919a06fe294898881fb159c2b48928807703f44b381bf138e27641c482770aca07d412289e70c8a00ec2f281ab114e24943f1850122da2bf44c54245864e12c42b282770712460c49281ab0f32207c4c582451fc507d621488dc837f03f44b389c700c2206449240fd92ce25b407e815b037e07d41db81ab1d5a063c49443b784ee0e2438d41bf895a056c1938ef104ee0e242cf86cf0d6e0edc28c858f0c22193c40f875d12562484417918b0302242432180ad0a4e1a940df8f9b12de135c2a085470d591d7613b8389179a207c495461183ea056a07ec75d01fa11dc40b81f50c21205e13b838906f61b3c4568bc50042163c321881d13ca264425688168f93245427d8928891f22e4466885311c103f63e480fd0b1e123c2568bcd05860d844f5448f8ad2223442e848e81fb1f2418980fd0c23206424740fd911a21f41bb87f501fa12b444682770712163c2d48f6710d20d843c8861111c121f64fc887c911b159c2b189e290fb1a9c441898e8f930dec3678bc50042190c40e887d10321f2243ec9e510f314a447143138b3a1bcc436824d09860a64328850f1dfe1f4c18948778a4e3c6a3aec0611ddd0ede3b383b68e37206438d448f891e24a238dc921007624a235ec92313ca038c3ed464f9032248a2edc27704ea260a239d1571329091636787671636176c2358dd50a860d0c3278473048a1c6c309875c80e701cc38f4379856a268a146c6d5064e2c0414681130d7a0de459d8aa700722b245f78ac50d7642dc7f9487181f205e2435c36917060a62433c1a9122d11ee03088de889f09d423d43cd879a3fc403f844e90c712cc677485b896e10ea417c275105d1c867a8872090b315a43ad484f887e46cc27b849a909719bc196484786c2224a420c4ad103d20be2c886690c9245aa413c5630569208e2b4905c903f06ac7d74273896e03ba103c35d04e6081a40cc35f0356206240ec38904ee1d4a40cc5690b1e202a40bc35d0ac63d9a409c4fb1d2e1a9a405c4ad05851b5e1ae82c6891f159c4fc888285331b545e54297805e0302104c59d10921bcc612848e836f15fc0db4205825a310a0fdc3d51eda111423f8be9040904960f386470e4a082414b81fb02490826392915f05322f941044247848e203a32ac011001a051220cc4190dae195220cc419084a109c68547ff99c605846ac47fd882633723fdcd4902ae33123fbcd1f0826344a3f8c03707d11fae007906a8fbf03547cf46fd868a07b437e47dd8e5a09f40aa8bb7016a2c0a3edc35f058d1e4e75587928c3f187c2af418b8712062a3ebc131025a44623eac5c31d7a2b8a375c28117ad1ae6140908082cb3fb40b2428f8dd610020b2c0ab1dee2ca206fc28f01f6037a0a8c32506ea1ae20a7c14f02ca054466a414f9a06053c6bf47cb83ce09d403380ad153e46f43ef47c7a362016c21a47c3864241123d9c36922e9049613a81248f532bd413746b98d9e2d7c3d486b88ec3362c82f8d888ebf16140b146db8db62f623a0c31b17ed19ce25b80c28ca71d9c59f8ac90d9a1efc19d83391eae193412285cf0ebe184c38c448f97b218221e2c39d0ece2cfc24783c50676194c56387b30b9d194e3b386c11ead123e2e48673091d18f6329863c8d5f079c3538f6517fd0d2e1a5828d04d519c613e81e915c90a9618c82a48a83023c26a817683bf0c840ef817684830dfc1204173a33e041c0ef817284971d9c125439b873631c2152c28905490906120854089270c9c747448b873a1d9c24543f58a2a16ec1fa8ee481f303e408480188917122c2a191870ec219c4249424b975a1bd47a083210a9a150c33986710496173c3658dd90e851a9626486cf064e090435244738a8a193c239874109261aba3d5c0e11c39060621f86670301164e2c991988f3f1924652476b952e20dc4538ff0814f1dac053479d8aee13b237cd119045919861b6866089071be41fe43a987120c2c143848307511e6e13e8eb08f2b1a2c6de47939aee08c232ace2b0842347a076c65501d91bee7ee80c68df3144437546ed91da1f6a375c61d1e0a09a230bc43d0c2e10d233fc5e70cb217247e246798de6022a2f1c9590c8e24f2036c5e300d90efe5978a5e87530d741c483a8814f0e5c1df80a68c2339b44de453b84f225f2174c4b10a760a7a10ac3890cf1029e1b9839703061cbc3b5914f07663b246e28895014e40e410a8b4f06ae0ba48b0453b8c9214ea2edc3770ece1b3c2358dd50c9e176a041c1ef0105177e15d8be08baf264435389a28b6b39fc5e741238d9e048a2c1c37515fd12060ad84638a46271a214c5230823056c4ba43fb8a4627a21e8cd7102ae33921dcc6e913150e966cf816b19c90cbe1d28355065d0cce1c589de85530e1c4db41c9a0ba27ca0b1c7751815056e01389708223192413c835d1cb20ccc3ce4027804e232a049c66703f1020e1cc8fa2804f024c0418093004e058c0ad88690f220aa44248aeb094a19c40e4858f022107261be809d04fa3ac40e486588553)) (q (ReplayFast.packedGroup 6 0x27040208aa5138502264f189c5071240d2039c08901220c9c0394089804200ec4b38123047a0224048423d804200ec28d80912306081c09183270b1a259c2ed823d16762fbc35181b50c860a1435789cd16b6247211ec6bd1389081e09180210076259c048815105220226410851b13ca278c12082750c8e19a41c8836b0111048e010803b01222084041c51b131101ce367837b0ece2f1458d83970e46150c828876306863e645f990b6809f1a9c7b2820680430244410809122960084027827b1321013e01089890c16093404883270106260428d8527131601cc4c384b10eed0086305824d012200844918123123a0d7413c851b0a4e0c9c136892500e624ac49084b11f210086305824d01220da41368083004218fc11e82991fc60244041863f06d209e4027429981220c9c0398111046e277a11ec52701c609e42598f6680430244193824d047a1d7c0108fb6847b09341368123235a0a7c4e14123849a281404840218ebe008426e4083864e0dec39680830245008626486cf06f611fc010864d047a15ac38f407389921b3c1bd847f004219342e7823d00e509ee126826d873a02443b383270d9e2c6c1e283970a862cdc3b1424d92ba09344c4898f122a39dc430836d0f763a045a68192849b024437489e31a520c9c28d85271396279c4e9824d046e27aa126c4c90de621245768ac683eb3a44801891483df00cc86e40978cc22182041c28916de03e40c380828123232c021c091008610a404b872f073a2c341bb827d014207bc81085f883df0ddc0f4827d014201f40ff822f0be60d2c00c409788520244456804304f6167c3bd8b230a46010c048827b085222b41bb81e904fa02841178643063e133c42e80970c7e25e454d896a812f46b44e58097123a12cc09041e591ba148446b41bf91b6146c46e4097938a270412689c68123024404b84110b1a10a446c88e11436233204bc0910866025c42e81bf0dd207d20dfc097012221742974097812210cc04b858f04da02440f740978532025c35b83130dd206fa04bc299012203f40f28097123a0b1448a40978b220a6404880fd03ca025c45484fb130612b415c40978f1e210c3628701012d0a6604880fd1252263c14c86b70626193a14cc09103ca272c07e82b483cb02441488433012207947f181ef04db09b4291898a84db33bc43184a30a52148c4f0892501de27420f7c52313cd079604880fd0d6e16440f78915131e14a44c486d50afe2f642618661130a21840f241ef8b2202440f7829901c212b407e85a919de218449487bb1f4107be07e864f0dd224a2048c0430d7e02440f78bbb0852236446a88cd11c61594258827901a507be02186bf012210a446c88d5117204444664091978a1d7c04888d5119a08dc47140918ebe2f14048885d0a5a07bc4c88827131107be11b87a681231d7c5e2809108c6148c4c5823713d102462c785850e821d7c5e28091012e1b6c25685a90a5615a448f40978c1639da048c8690f2202444c0898304da2452048c8690f2221843dd8091123a025c2b4886a812318fc81d407d83de02cc223809100f9026e25b80c7019202d404d4481896e3db21a5c0b5069511fe2e185c50c7911de737867488d717944b244338d4a2332175c2eb12f50f5e37688ed110e22221cbc76708d509267869074848b376c13482651d7e3af430e907c83ff09f40f48377163d073e01d896700860924122829111c60c942ca88b11dba3a040ff88b9072e236409487b311c223343ba81ce872f22e4192875f11c2123c7f882810142190c84d4249848a07fc3e64245a01a091476c8428848b06b42cf847b0901044e2e385c30e05010e4b3803b00860914148839703fe044c12488e111c622e43638bcd11b2128c25980ef11ad0e5e65c81128493159c2b488c6848b148c01d424189f62622021c03b12ce010c29188d503fe163445c80fd11c2044c1af8883058637b4407852109462364740815f11ad010e4b3803b008607fc46a8819117107fe42e81128087010c4568428808700ec4b380430a462354466881311c1010e01d8967008607fc2c685231172238c3ed88d483ff00ec42e85230227146c46d404386f6259c5dd8bc50d9e1d9c21487450c86236446a88cd008622e204bc9c516d6247201dc975004f00ec4b38113089a009c191824506de0a041dd8397012e244c12081ff025109061b7844d004e0c8c1228281077609041cb89eb0b222f3c45a81790f1a04242a08cab08e10916120844d004e0c8c04b8ac102de0924122838d072229ec4df4249931e1e244c84245810a090e417843313d509062268241004d05be48a892b072220ba04bc10522da023404b84d502dd073e14083c2822700ec4b38113039e25c2120c3230eea1b3c1208150839f225c1918ac108ee1d7c0e782810142426c3ad864312de07743cc8ff103ff227c73f8bcf12f5077629389e2839f225c3af8611158219ac33d84770c160c8c0e7875d06da0e4450f88b10f763a047f8864303ba13ec12241dd89920c8c0bc84b701c204248228177032e07fc0ee807f03e6189c1eb847e839f05f4335858f13d6263c4f18391143e079c13a8369095a1d4c45a80670c861fb443f852704921a6c4b781cf0c5212dc2798e17048626f23c5c78b09f51e6629389228c23184448a475d80aa26423adc179096e) (q (ReplayFast.packedGroup 6 0x7c4b2403b864205da00fc08d01a6058c2b2802112d2007c0b8817701c2041c184832112f225cc734896a803f0084069801f02c602344b4812f026619dc8cf829913c62154455879100750a6600f8135004225a414c86b3054225ac1c382b68543008400f8969026a0a4214cc08d12f100ee09a803b13710a46185896a811b034c1d98ec901d2007c04687e1236a13540bb8291076603dc8da8b2709ae145a0dac4d502e1058e14c8970803f034c00f81071e8601fc0b181b5009a09e43248179061214d423541b5853200844d580d302c6007c02681071e8605cc03f89b70616277427d82790369092e07483b2803f0a640b1824b054225d400f84a50b1a10b47dd42a1a0262762125c5a700420a6414f80d302c614644d7824b13ce0a9c4558791114e21fc41b8ef513ce00844d789d90e9a0d7432f82790f161a6414285ff13761bd400486e5100e439c4398f72849727642c4838107661d9c764874701c2453c03f86b1094a10fc3218465106a20ec3f987e7055646744dd824b133d0a7e28d8972850b0e1c816401f8532034c1d98ec900fe1d9c8a786430b120e043a386cb0d6203843978183004238b432e8f410c76007c1ab839d050a146c4d689b906160cd20b1c29f01a6041c7a187e105420a642cf89710ef6197c6e3864b02c505ce1908172854f215451984df13550a8606982990b3e0a7c08387e11e861dec32f816304f2191c70780bf0b4e396a0b1c16313b90a7e14c84ad053e275c8c789e4853f12b428d89d9231e27a214cc0d3230213c414c8a3f01ee029404f8983138a272c43b80c3075a01544cb429981a60d3419c833b147e03848c084f100420a644bf898f13121acc44e88a50a361fcc4c582ab1732260214cc0d309e2460451f80f7014a027c14f80ad075a0a8406984f1014a28fc07b83ad0532149c4b780d3014a28fc07b83ad013e0a0c03242a580aa259a150c9e31342163c25683890cd6113c3f787e9107221ec29384a11ce225bc1f7862910b50a7e3398291852225ba14cc05513390a462938972851b10c4603427b8cd61e02126c75d1345090e0bb823d81aa0472096c5271389037e09680de837726cc5e78966831b146c491416f923225fc4d588851361034e0698243123a260c2b48eef02de270c0dd829082df05bc4cb8859031a27320b7c16f0b1e0a9c1e289ca82df01f44e691ad0ad212b41538e770cce2c844e5885f136a39fc0b78eb4831b163c1538653139505be36f82050d9a042a088c1870479025e73b84c3012d034e777824301a60a140c6816f053206340b781111032266a0b7c021051a0d6c15289151242245c258816f058614f429f858d0752249456e891a831b06342b4824d0e9a09ec14cc81912f909ee14c8e76849b15a413d418d922a245c353880d101e39fc7408bcf05521f22069ceef0042034c14682a5049a0a7c4c3818d05ca263a0c6ce77056a21a44c88791031a092c4c0429f82220a7c1508332853f09e44fc8baa849b0a94010824d0519034e1218eef01a50826261820881a70ae414f85691cee12b4069429f8ad201f414f8e768573008448c82b9071624ac126865301f90ae648a8279004224641ad83af101a203c73f8e810f9242bc154c65312550a962b4856512410a8637482a90496277214cc86110d23a043c884fb0d4e175c32989a081a72184740827909f6034c14c429f90d21e44430802112fe24540c682b51302264474087bb0afe194c37a898f040a19841f083cc853325ec32989788523260c4e1808505d1090e1218eef0042183482e860e84db08dc49f42438486182c7778021051a09b4010828d0c160932146c97f1356044448c42439dde090a13dc2bb0b1e2102121c2430c160934136c27b1ced093648a8e77046e09b44954243804225fc48c82430dd2206412642858bb614ea13dc8610f7630844b9426d922a21844348e810f221f240c686a71236092c48b424d93620f144b3424392fe08dc4d9420586420c0c1cc8205003108f62bf855f088e06da113c2790541042e08583e109dd081e2c6884e824706ac0c640e584f20ec2020c7bb044d00ee185838701c9008601d85690ac61594091820700c20084091859f0082237a103c4291186217448741238076158474a85630ad22084491403b8246081c0ad8429007600842cf88df10ba06fa103c0210246167c01d847a8247452c09141b58c8e14d20b1c9cb02a2192413c908e82a312c44ee4123804200ec7774105924606ac4e240898caa3fb474580aa8107272c0d5892880e70edc4e340679396191c4c1404f821205e201dc03b0083073c1b7832522dd00ee4108d290076259c02080550105010602081051bae01fc44b9183131e277469482a512ce26f41c682910485010614883231a52054441089670076263c49489eb03ba16340f3827506d20e444178a550cd225bc03389dd116205e425b80ad0f7603848cd4021812201042b08021163601ca010c0410ac615a42b08021007616344b38091009e01ce743889701f9013e0b180730112041450e8605051a01fc0da804f1389022648e86d7125501ce48a828d13110106010803b12ce048c10380730a360224010803b0a4201cc10389670246079c2c68091021a1b5459d8fa9036a176c020838906ba3d9c357804f0946190c03f845b1e7640d44ee40419396) (ReplayFast.packedGroup 6 0x26d441e81f902a901ce01c801f011a122c4e68727138610fc2c7809d0ad205f406289c500e620cc3d784bf138e1f0c4da838f030202b4060807f09a21182039c8b1107e455c03940c58072007c046848b139a0dfc4e18f610c86000c0d989b5071e455c0c088b1015a20cc55880c08073023401c80c5003e07a455c89790b1e02740d5801f0ad212b42d4886111420ddc06984d91359034e04e81ab18ae25ca062c01f03d22ae44bc809d035615a42568b3d0afe02843dd8e8111422c3c330822518120f3201cc09d011a00e4062835f035615a42c78e7710c213646f689d6818b06ac2b4905b0356007c3dd8e8111422c3c7398e910446089407086b1181213ba01cc09d06be06ac00f81e90ad2062401c80c513c60ad406989eb01c203c4397839d136204ec1978327161a05040ba40c5803e122c04e81ab0ad239dc088885f10c239fc3dd8c21036e0baa01cc979003e0dfc7b086430b0208ec366848b013a06ac0f485691cee218443487bb10661e440ca8e7300fe038411484ef09da00e41e384c7098a0eb41358155018a0d0c0eb84a30dc6048c87389aa82230ad44f2410f80fe026404781b5032d03ee27780e101f6065c1d6824c811b007c1428293011a028408780651381043e096811104290236149858f132e02744e1808d139604a4322889f114e20f441b825308e102361428293095a007c2cf837f0ece2b246ea89c50532146c4e386f3021e1bf459382c116da0fd4046812f03850a664e289c3097a270412a8c4a8527163c04e835f035615a44058966850b02742b481890b3e0a142568997139a0c5c5e64285813a15a40d5881906f1094e36c80ad049b01fc06042418dee26a210ac521138d06d607081b4836f1f744b441b383d20e640aa8ab5016602d477b8a8c835f0a04050806481271d5c30440738e6a007c04e8189035601cc4da809302a906761df8a88831b1bcc304825282df26844ee81b313d5027604e801f031a0a04280832915f60d140b7418d836e06740c68295003e027414082d5035e24a449587c1059506de0c68295033a007c04e828106520b540d78281125203f4490892b0f8202845e7909b163a22c20d7c1af122d063600f809d05020dc419483bb068606bc48c80270dc606320d7c01f088202720cec01f0dd6027600f81af1226140483780a9013a269c4e582e51385027648981af003e02741be819d01c221942b080a91df641bc3388501036e0d6c12684b105ee007c77d8284836f259c4d88215135506be120801f1dde41bc04e85010ce23bec432856106fa06740db89a701c2051c4e589c3132e06bc4e283670c8a316c25887c50d66146c45288a71e2a271c3f988370f8626d414382ad0cd6012436c875921cd06de7778241003e41bc04e85010ce23bec1be819d01c221942a18545036e0934142829305321f0c0c789e68533168413b84b1087e063c3358fc1137a05444068e7f107a301c24d912113d50a4e27a818f1f810a164ce89a1113a1acc28d88a5133e1fcc3e182ab132909364ee899b13ae146c13b873713b21f0c4db41b7935626c40c7896682231cbc2ce84c310da04bc0998111036d090600f80a91ddd0236316808c83ff282c3fd41d19cca1e4a0d0d00d12ed064e2b68e6882df0a04395415186b60a1209dc09903fd009e27a8026824b0dc435c410584fa04ea021c1470085037e0a3842881070614265406d8b2e0bea035c4b900d500a6014806c80e7167c04189db0356272c00f82df0ece06ac00f8657014216141bf879b05be37742cf8dd30cf608ec38886c1020a0a7428d85270b9e01cc4e0887707f210ea041c59f01be276c041801f01420dfc32b879b122e19ac25682df1bba1cb47b087670e221c4c36087050f3219ec4b7818d096e05e421e904502ee2c9c0928c7901aa00dc1cf849881bf007c75688ad0105007e00f8964813710d4404843c803f007c0a8809a81a703f4494905d0325026e00f80df013606840108cb906520744635817901f609040b7836312f61644069416f923205bc13989b0848309fc1d680c70946163c677897883a33fec4bc886312dd037e06f801f02a3026c65c876f1fee09fc152897882830eb45e840df82a2007c13f809b0342050407e82a106c60ca44bd891308d6227c4548e7f0f1e07444ba863312d6037c6358179075a1eac06041d18f860baa0a8c14112f616442d3897916aa259a069c97912ce191c0694141803e32e404dc09b12c9049609781350525038e38d81788137007c04d8af102a2038c1948ed9024a0dcc8b7814082a3146c00f809b1db22bc41b9832922de04940a884fb113e39fc1268bcf133e1f0c239414182820d8c071815113ae27946f8899c828300840a08a791502259c2588a9e824b007c1948ed917ae0ecc76481d101d202fc0bb813300b610d451d409b853e007c153809b13c6090444f8e7f15821f0c4f291571371026e00f829f15820a9c15087c30a4e25bc14c812f12f6244c078817d024a09fc04d89790e7a25c2092c60b06c625e44b589671cd20e3c13a8124854f244c0be829f0542007c1ba836306522b043e1916f12f63fec4b58a1712cd0a7e14f8974831b063449242a1804225a20a8c9dd13d616440a84299865205da0b1c32922dd054622689eb02a22d244d040d38cd21f2a00fc01f12d902361fc8438803f))))) (q (q (q (ReplayFast.packedGroup 6 0x3f41b380e50b220a8c32180a701fa14a406f80210c8e027c527810586fa1e6a07ec0c51395039609580af803e2732053c0a3014e0e2c0628591004e024401080af0a6e159c47f835b095a125c11b8667015a23ec55f82130a6102be05382b50145029e09581548147009c04ec01f11c5019632182a2808301044f94039808e2512010c967004e073c04680210072027405180a70ace019448c8523135e18ac12040a7814602740108591004e073c0328919136232e43ed89a680cb028c01c80210b2202bc03280a6815f028c04e80af197203f2057c0210722007c13d832c814f039448e40a38042009c0e7812b0146269c057812b004e073c05189a7013a00842c8808d13620b1c1ae8c5f12fd028e04e803900421644032812b011a148c29589c7004a270204ec0390042009c0e7809d014e028c072c9f30b6a1ee2053c5291245027601c8021004e073c04e80a38a5226b204ec12b0b2214a44e280658cde082a01cc0270042073c4688391004e00e445c8569109500e62c880270256027446a4021804e023400f88e30072279401089eb00ca24ac29189e90c561f42032c01f0072279401388e3011a148c4f48055804a1f42010c01f007227940138055125615a465c802080ab007c01c89e5004e073c4d988e302560e044e6827b0bbe09dc256881110fe121a01cc027003e21e2012c09f096e029a010c1cf003e238c4d989cd0576222a00fc039003e00842cf802708f6023200fc027003e00940d688d08073015401080390121015600f8968804b007c01089a6803f01940a3801f0042167c46f8065004a012641189f2804b244c00fc163004a06b404680a9003e009c06288e1013e0d6c32384fb04f222ac3c8815111a6013446e873f0cca0122026c027011a146c29088db028225ba012c16300aa0134046829501ca0094082813b01460ee209dc58f0ace0f645168be0820b148c02a40e5809a0154294808d0b0e219437489888147027c1be80a3020a427c3cd4055809a1cd402a813a809b0234072804d004a279c291816e81cb058c0b78311011a161c0628865111a03944c7416f804e03144704163811a058c0b780258de616740c1872f09862f0c2878445088e19440128ef90c3a1d943fa416f804214b40aa41638042271c010852302ab009c46a40cf8152037a053c481088e2fac1ea84d31df10156054808c80430154171805504fe0b5c010808d1db2009c5608155019e058c05380210dd22922053c08d004e055476c8021019e148c053416382aa00844d84155811a3b64013859f034204ec0aa856702c639dc0468ed910c23a043e441638ace07220aac08d1db205bc49440cf91a206a448c40a7804223fc37488f6803f007c466405580aa029c013808d039e033c2ce817511a1029e0b180df00aa033c2ce8155014e148c492416382aa015401380a7117105562b4816300aa32e45608027037d015602a8147039e055456081758a4626ba0aac05501be3b640aa8175158224920bac17500aa27cc3dd88610352292a0bac15500aa037c76c816f158225820b7c56902c706a40e441558a460156465908b00a9050625b81fa80ab04ec095801f00a904ae76c808c80ab2ff43568055025504ee00f8432825b3f4c0e2819e8257219c46741298caa08f2092c3db0879048e1ff811180ae0302087c43f0b2620c412e410ba302037a07dc02711e5034e050865706fe1e6a062d181011902761ad82c6811b037c032c8cb004f007c01c828106e20ca41dd8345004e02841178643035e2f5c16a8163013a01944ea899913a616448398a5480cb027400f803905020dc419483bb068a009c050822f0c862f5c16a816300ca07747f8889f1cfe0e1413d8527143e2792032c01f00720a041b8832907760d1401380a1045e190c1c2834317ae0b540b18125013a0194256858f02fa02341b68ff1113e229c73f887f037620f473f872504f6287c4d189bf00921a541438413025608e4250408d82fa27ac4de89a113621c9c2c8828714aa19a41b29005116222d43d0878d10fe08e434a84130941009e00f803905020b545eb858f013a15a40be80d3095a009c4f589e513be1c94094864508bd009e01c801f05020dc419483bb05aa2f5c0b1809d04f6034c51e80e10b1e0e142b48755011a22c406280271f81034e01c801f05020b541b88bd702c6027413d858f06520eec1c28343024a15a40be8065147a12b4070808d134627ac4df89b313be1c941b680c5050e04a4449883f113e1e5c238408d8072007c14082d506e2058c13d858f06520eec1c2809d0ad21d54458808d018b3a043dd836d1fe2065c321807f2135023600f803905020dc4256809d0ad20b542c7832907760e145eb816304f61d5445a878d11621eec4ee816f1362081c056836513ce043c060407388ce1ccc36e403992da007c01c827d052501961bb86e28073007c01c8073014201944e0812d0072007c0468073014201944e081e91572272c04e8569018a22c429089c7041216f41a789cc818b0db405087bb1d023a447f886b10c86042c1168c0901f501ce04680390b1e12b404e856902fa270c21f807313961c943228129113e229c41e8803106e1b6403f80c1015a127c24e86650cce13dc4e68849138d01ce01c801f011a270c2c784ad013a15a424589cd0cce01cc2d48b2110be) (ReplayFast.packedGroup 6 0x9844b841b3834a043401c81071fb606ca0dfc28112d906960da81a5037e02fc0bc8039142616dc2a682e0837f069413e8039097605e40b88fdb01860c84228409b8136030a0d2c1b5034a0044006803902f205c419081450377411c3899158836f0d4430f41b58aee00e20d2c03902f206942a684ed09d617d41f484b905dd069688e86d12292130c0d281b3850206be04e896c835b28a43708a148357443c01c41a9916222dc740879107562b2c14889aa8343151c7fa419f8b763f620cac579181e4472038c59b068a07a40f68071074506461fe8ec50c3a022a0c0d185119505d63b98c4682df392c3478e4482c7415c21084151be5057e64e8415085637ea0adceab06290556193887082a3437c3fc4149896a153c7ea41478b862f5209dc6470c8a2902095cf0708ed04863d88a38821f0274195410b8dde1cc434586931cb904161b090f281fb166c2dc85b0803f007c27e40fb9196069c25389c281df41d421d40eb879e33aa072c9cb034e24a206fc5990291034e255841a819f179c67640af8eda02bc06240278af6009a062c39d074502be242918881530ce484c40a3803e197c58a8976813b00e404bc097229a1db42bc85770b6e12ec054809d012e1db48a685770ed216dc25d84a312e610fc05189d30a3a279a051c645110225ba04ec097229a15dc3b685b70976249448f851d1245025e04a809d0af61dcc2db85b3094612e425d854d012e028c057896f1366277c3cf89e4815f16dc25d84b9231a02a64e789d70a3a2762051c92b014646344ab40a3a31a253c28e8954813b25ec04a891312f20e2c16d40959226025404e857b0ee616dc25c85b30a9a12ec04b80a712de02a44c5409d931602744f383eb13b22b5c458409d81420fac52d864301450256489809d0af61dcc2db85b3097212ec2a68097014e02544b78991015309543fc40958af61dcc2db84b90b66153425d80970b1602544c4851d1309029e3d183ff182605c204ac4a306fe0954772864309b6025413e8483014b1fe44b740958e4e25bc4cd8095133902764bd891306be02742bc84b90b621534052898f12fe15d460388b10f763a040fa8ff1113a1ac4321898920ce1eac4e440a58716028452d8643215e028e4588e811fe225e204ec19112e22b2c4bc40498aea03c425f8048812f1b3442287be812b05f42b9810e8123015c701408d8af22d1a032c3ad018d018632489c280ab041c588919f13fa07bc0528171201e025426a404d99ce36fc20b8db080931acc100404798b614ca021c3d7144101063d889c28073007c4bb40278ee61692012c77f13d5008619b8d86803f007c01081ab035a009c45c808d004e007c01081ad00c2234400f8021035a009c01c808d008602a402088dd119a011c46d802512de12a48c940478042010c14680408087007c0628027004206b44704041804e007c01081ad013900e60468027003e00840d683a10b3e237c062809f01520132010c027007204ac00f808d015205544c18061134e0d341ac80af004213ec44f88a51cfe1fcc29189c70a5242bc2958169138a0cc4072896e804300840138039a01a007a010c12b01f9007e00f80270121007e01c808d003e008402180410b22011c02489b10a5226b402a8121094612cc07789a880ab190c323810b12fd012600f80410042010c13f80390ad212b43338b2107262692023c027003e2342021c01f007201942b482b5134d010600f80648073007c0218918803f007c0248040803f010401c8569011a007c2bf8273012e009c0f2401f808200e462b8027003e24442c88569011a008425686e9056a048447c80cf120900e602080390ad2072407d4041807201042958529014e0d9c2b3808d0086008402a80470b22028c25686e9056a2d9c49d80cf1289011e2b3808d0086007c023895280ab029c1b38567011a010c01080550b2212b437482b516ce24fc4a380cf8c86042a020c039014e007c0218027119216441b38567011a008402080a3118212cc4318b67117a190c08582b5117d028e1b38567011a011e25b8bf502bd01062b38027008618dc46240398086008401c839506ea009c046827f0b0a1dd465c8393077a1d1c18486b1008214a449b89f30f7a1fcc0758a188083010c45d88ef182a239a01cc041007215a415a8046808300e42b480470b2201040aa4039808e010c0108027011a034c05180df0d9a00e4067852b020a2f6448f41058086023401080d3027500e601c894881bf008404680d3004e010c06f81050a5209b2082c0270086033a06fc59f0072241a051c523020900e60ad88bf0a5214ac01c8946808f011c2b481c90145011e021801f004e2a2c46480df0a4614ac4b1804712a504ee11b89408217028451541058086009c45c40cf846e22f2053c04312510156021801f12be14a401388c88087033c082810b02760154053804312fe089c4d8413b82560154053804301be04ec0958055014e010c2948a708277148c2958a73004a29b2085c10b014d041602a80a70086019600f89b280ab0194053813b003e029c06f8105028e0154053801f07f50416053810500ca04ee65b85a2820b029c00f87a680cb04ac03240e597d632445ec40cf819e029a032c0fd06ce039405387350b22037c295809f027601940a086e91499019605380df013e008403281048277)) (q (ReplayFast.packedGroup 6 0xe240f382470f0d026e2b880ee811b15d404280ee80e300a4759404f89760322026cd7b02ae33fa023c047084e10942078d14808f1fdc21584151c7d00a601c802904fa011c2bb914d04f5011e13e802904f600a4332809b215209f4140859b0736013a01fc03f0cd6245a01fc1a70cd6265a014c0ed008e00a42518f4e805300a413e803f1b52369457c84bb20be336c2298da6807f011c7a7804d097212ec13e8af9017e02f401f841f126900fe82f8ce11a6234fc210905f19c200fc0fb89cf08ba36ec10d8f950ec101366db80bf017a12e425d8ce51a663504210803f03ee273c22e8dc304363e546c540478052026c13e867b009a153c07e808d01da011c0388db709760f441d280eb139d01c6014804d008e03f413e867b0b3203b467281f7094610740668d8b0432086c0618dc300e236f4404881a819b1074066404781da03f413e867b008e36dc22a84571b8608846994047813601342cc80ed01fa154c2a8827d0cf6011c05f8d3307a20e9422e813f05ce370c1768210811b12e404641399242069c4e140fb81f6129c49040fd84fa19ec014809b1b52059c687404d809a03b685480470502138a075c1c50e2e0542026c27d0cf6026c1d2827d0cf6011c854809b0052013467281611ab603ac7e881191522329c3898a9c81d72cb418d82bf153a1ad2026c27d0cf60f4404d4029a152011c13e8281005216dc04a804d006e03f42d8911d0cc616e40bd87df1aee0f9c7cf8bfb0232170c57c840701ae0ddc16481e1027209ec386877d09c603ac20280ec827300a47a740fd809a00dc014809b2152011c13e85510aa6166c2cc860701fa0ac409c814d04f60f420a6c27b026d04e6023813f1c360bb410e413782ce054c66a40fd84fa181c2cc859b009a00a404d90a9026e03f413d83a4826f00dc023813f0fbe386c7e884e701860ddc1448219059103f613d814e81db35c46d788571b2103ae271800a814319144e140958a8a42d2041c31112d1013601485b7013642a4023827d050207dc0248143009a0ddc389876d165a1c3418d8fd90b320e7c2a2854b055e143c167805b1e0101360a180490b6e305c19587130eda1c5c16982f10cf6138c02684750aee446a026cd5b1aba35346ab8cc51a9617fc0ea4029897212ec78c80bf013642a402382810052012401b8783105213841f485770b8a01342d5801b036e08c419f83770abe045400b844a809b138c0754029897212ec78c80bf013642a4023828101423da41f383e90aee17d401485b322b2153409f84ed0d520acc1bb8a9480530fa42fa85eb0b8a170c1f385771ed23c642d5801b01da00a4823813e8053050c00d84cf012a020c20182f509c6002c4b7804d0d4200a421587fc805336240148d5681db13847e881b714a5020e2bb8083026e130c82381391f5a061c35482b31d35028600680371522050c0dd83e50d3e3d342e1840109c611d44b78d53198a105c6ab409b808e232a04ac339166101c634685d8809f25ac4b6830f1226259c0c589728093282c0ff8161029a3332023c049008e0ddc01c80710976068413e82811e9e0c9c33d839f02f205dc06a809b01fa152c027820f0442446456f864100b61bc2027c27d00e200e40248047064e05dc04d80fd0ac2152c2a4804f02f20a0425d8f4f073e06fc076836106ee025413880c3092207ac1ab82b30c863c7c39d843d114e18a443f86970d3a129c0e4409b897615e405086731fb21142024c0ed037e011c1bb803900e212ec13e8319051205dc3eb813500920aec04d911d1392162c321821b05921ac47c2889f1cfe09ec3aa897a81db03b44bc409b808e0c9c13e803900e212ec06187eb012a29ec144809b03820fb207ec04700e200e425d809504fa3f64193804f02ee03f4061809b08a241b41f640fd8072011c03884bb05020c9c0bb817901aa09f42d886070aa6431c1bb81a1041e08843eb91190c820e7c02d8adf0de103b60238377007201c425d81a1012a09f42bd876914ca3f6433d80ed05fa083c11086170cd903b653284bb0186026c3f583ed1d7603b2077c6450ed5012625d80c301361fac07e85c30bd603ba023c03900e212ec2db827d050209c47a78773008e166453d911d12da29744bc836103520baa023c071007212ec7a790a904fa0a0404e81a500e20a0401c84bb0b6e1dcc854809d13963d3c04a827d04e201244d38047113e39fc2fb85fb033901260c68071050200e425d85b70ee642a404e89cb1e9e068404a827d014227247748643078e063c53a8a8f129a012444e418f923a3fc444f8be7132d06361408039215202744e3407180720a044b6827d012a070c85481cf00e224a4490818f122d01c60e7896f04fa02540e184ab04e20d7c4b3807112f225ec899897081171f4c86f8015001a05dc0b88327023901c62cd808b0eda453457c80710366151482f83d7031a06420e7d0a90af62c543a8809c8117166c3b6808b0cf201c43838ec503660f5a0e4c6670cd6298a0e2c41f084234920e1c4b9014227240ca80c30fd643f20d9c1d107ca0ce42df41a58cce19ac5304095834a043401c8577020e09f41408271229a06cc25184b9012a443c4e589cd0cce070c52c8a5f0bee224a0e1c9c30f8244ca04ac1f704fa06940868107007215dc8a68271012a1d4413d81c31342211c4cd41c392f2) (q (ReplayFast.packedGroup 6 0x7e44808063098212ec05f80bd02ee07ac3db813302060ce419e8019019615542248023012609ba016c8cb007200a40948043017e16dc0bb81eb011215f40c0812d020e03a402d80470e161c44016862f02a100b605f80291cca0484014865f001225c40ee8d211c8200b4549405981ee3a82021c8cb0252021401c81f9005205dc0f5865501aa05141d6805b00b2030c25d80730eda02bc135804302c63d7c85b81ad012e3e643d440438e3e044c1f4804284d707ac388817b0087096402140af8302041c3db8339067a09bc7ae8ebd1d7e2ce42f740738072232c0bb8655010a07e40f580d5075a030c25d814500b204a422c80af0302041c3db863500e60ce419e8ebd04dd02be014803903d611640bd817701aa051402d8129010a07e413586d3015e09640d6c0290cbe02140d6426b805200e40f5817b02ee03540a2805b0252197c0428c13013a26340d6c04304be1c1c00481ad144d04a601c8773040e16dc30a80bf035205dc0f58ec90251049e12a8e2e805b049c80f802d1a1109664b88965231a25ea049c25901261824311867484d317141ef844a84c300a4090419d833a245212fc085005201020f1c35f03c509061208ce084bb399406442558442083c72142539bf237f41098cfa84a310dc1078cf4845308a4113c221044d09367e18a15061a2832124cd2704423442123cd0704423452120c22119b508e666e820f19b5072603c81c8843708641078e3283cf199c51441cd8eda03120e4c469089504fe28880c682773fb406140f38372395a042c08501e600e45008779005209c409d84b90b6d04ee0dc897912ca25c41b581e7087e090411c897b039a244a079c0391402249c0d48973043625d2042c13b007209fc0428749140d0216079813b0072280413f808514d606a44938a67043629a2079c0390ef20dcc08c87b6810b091c13f891704fe00e40428fb50972266a042c0390ef21134324808501e6046605f85b681e700e450080290392197c0d48207124e160c0798119027e232a0e4c27f0cce19ec69c413b80721de413f80290e6a07242cc8175074e197c09d867b1cce199c0e4817504fe28220e4c27f133e1cd401c8a010ef209fc01482491f6a0ca425c845902f205dc32f813b02f61e8c0e48d17043e388a124c8cb0072280410e424784fe00a44be42459f6a00e2121c5990aee16cc823871303d508fe66c81571ad108e63258571047e1f9411c424183ba44ca11fc36922e508ee2ee91b0847302143258464846f0e6412842318b7634ea117c22f1b5a083c6d3422f843208846d141938aee1b4200ec1130e12007435d865d0b9a1c0a078c0f1141a28540c98a248367151c0d940cb875a032a114cdf5041e37ea113c2191be5089620383f68003101c0004223884625ba110c41f12dd0876292896e843714744b74219882625ba10ac40f12dd084e206896e8423102c4b7420f881225ba0dbc353036d065625c8194841b04dc1e8415b9cca056a105c14d0d9108260148b02840f2c5401c4201813215020ffc00d04bd076618881d883f717242e1867f006a19720b1c5eb0fe1057e4b781631e9a057a026c1d1009907e6014828282eb00e433c876d0de634ec076817f1d4a16ea0a8c4bb012a018c7eb810307da1f1a076c59901d9042e085873102ea05420fac5b91fb105d639886870d1a382a02ec62500ba166420241438b82050a078ca25126603c4506403586fe00e40ba803481df0eb4134403581de00e4854837f03d600d458a8243031907ae0bc8143119503be01c80ef21d5036606c80dd03dd03be01c837f02ea03ba01ac029006a07ac14b40ef829a00e40f084bb06fe12e407790a903ea16644b78b150e2a0f5c1ff87a3014e06ee5fd81ba83ef1dcc01c41f58072053437f41ef82e206ea0ebc5590aaa1424283830683ab0b74225807b0181070e0ea81d7038507460b581d083d700a404c8ed10fd5038e07180c883cb106441541e1a2fe00e20eec4af12dd075e349871c83ab365c3ca8db483a3056466941cf839e12e47da8982839f05dc0bc81cf12de260c3bc845902f61fe486f8720839f28044c141c987e225ba023c43b008e25ba069c0d312dd07161e4896e819b191c06641c39b2a1a1c6cc41c1898640fa079c7731eaa0ca440a80f3063a00a435d86cb0c62318a0c7c3e51d56063a0dfc3ff0026005453e41bb8092232a0d9c54f0b6506a63b986cd0f7e0d247d2823f0b6d063e365801c831712ec0c5418d831e232a037c77900dd051e124824480df09fc7fb81a9031a280403785b70972232c0958fe7009104ae1f483e70bea0d22037c27f072a0f0419e8d85207a0634037857909720e9c3a590c7028e04ac571406f84fe06a41ca83c1067a0634465806f0faa2b0409fc13f009101be0578d8504fe0e54426903d0cbe232c50081a907820cf4775818d0366012409f8bd10b3234ec2a2802304ce3d7475f820d07ae1f3c03791410242358a0d9c57720c2329a0d4c39504fe0f0419e884d07863bac0c681190aee45645008483229a16dc25c87d50fe23e9438a81a587ae25ba0cec6490bc506464b88965011a244a0c7c1190285063613f88010071062e02780e3018d054670286831c0d05362bd803881fb331c0b38d4e81df0f9475582f281db20942d940eb81d635e40ab8cfc81d705640b58cd0819b) (ReplayFast.packedGroup 6 0x4064407d84aa049c10c8e2280d70ce471b40678472087c21b8da280c3018468484371c3d018610f820f1a2501762cc8505007a24043da403d8b5a06c2014cbdb018a2be2000c029000225d201bc9c7034e2492014c02300721664014911d024200e42cc911d02ea0214138805c804b04e43248915034e0182011c9270071004e8ac803880030214011807d002600dc01e89cb007a26c4014898f004a0b640004025807a009401c403d80721dcc08c8ec8806f000401b8067125500de042891d00022464188802904662452009c02312261cd403e8001005209c401b806b0242004c1c589710ae2020c0824013800200f4009897a80d700dc01c857d000200a413884b9013e28fc863806b1366264418880cd0a3e268c4b980ff018501ae01b838b00521cd46a8800104e201ac4bf8311227901ae04f8735000200a4035864704e200dc0dc913e806f1cd40008085005209c44c1803706d625cc00989cd0cce17ec4e1809f0282087203ec0231226000442e803c80d7050401e4067802600f2011c001004600f628f8972806f147c00040238002008c10e8039031212ec01e917f006d01764b6897b231625c201ec62f024900de01e805d0d86019c1ea8029006d019e01c84bb0c2d017601c84bb00ba0f5421e87110b6d017604281f903e200a401c865f00cd00f60148085007212ec0fc805d07aa00f432f81f100cf0684320405d807212ec522403d807212ec014865b156600de0c889788047004c75e8039004612ec04281f904b600a42db877314a23b1c0a480390ee6030c03f88e8804708740004013931a00e2000c8cb007200040098181004600a44104023810a008c0fc80390972030c03e80b502a9008e03f803920b20214014896d03c6244c4b2897b180e08cc45883090f7605e40708022802700e4000857909723f64042801303fe07e401b8a3f013e03dc1d68672806f004c01c84b90b6e15e47ec803d07aa00e4009911d0aa2154c2bc84b91fb207fc04281f9005216dc3b98383006e19cc04e89cb00ba0bfc0338717047a05e2033c09d010a00e42db87731396011c02d814501aa05e4031c30901e101760bb8309064203c201ec435236210f402d871702ed00de1278257075a0d5c39480db02e1004e01e8039097206842db8579010a07e4383807d0e2e05dc0bc801305fe081401b847c802700f401c84b90b6e1c5c0bb817901aa15e47ec806b013a02143b989cb0052073c38890591eba07e40a280b51826030c52284790c8e004a01ec0390af212e47ec806b013a16dc82c8085005207940238511018611e401e877300cd00f60238f2d0027079c07940019196000401e801280b306947b4807280872e2410f82408027004c04287c3035d004e01c8085005205cc00981df1d921edc75080590676040c19081f90cbe2dbc1d687c3018612ec79b8096802700e40b980130976079402381df00c6030c750907502061782009c0390afa060c04283cb03ca069405f80bd1e0a1edc0fc833b06720cf41a0826f1a8a3cb4009859903ae384a01ec8cb00020c6401c818102ee07ac7478135026200f40218ddb1ac203e40848029008e028c30c81f30416098411d8088808707ac014803909761e8c0518207015d00f618c803902ee04d47478085007a12ec16687a3034a1c1c11b81f8807b0c640f581091d1e021401e804703f20e6479a870f0e0d00f618c8177026207ac08481351d1e00a401e91b101d20fb201ec0290275008e0cb856f12e5007671284371a1d000601180391196007400084bb017e00e475080291d92197c8cf87830afa00f438b8d3b204e025a01ec0290cbe032a000c8cb0072008c00e81810afa02140148fd90b6e02542d8812d02a21dcc38b87130e1a07e432f81e5008e3f5c11a83e707da01742e885c3080a00f402d81210012010c3008b5110de21d433e830503a6000467840439b76348c6f78de701a2360a00ec0230072232c00e808d097616dc3b6803909763f642bd85610b32284c1848085005209c4130832701da18fc082804281db03c44e5408d80720074493801d004600e44658113011a1c1c38b808b01d9023601c808d022716641219159098605b43be408d8052197c04680cb8242024a046c0290cbe0f9c1f2800d0b8610041308073835a08642298d16803b008c465808d003a00e406581a30052197c0428327021e097c0b181130eda01ca089c12b011205ec089412b82e219540954113931a1c641a481130fe1058e38b871502c60d247a640cb8052197c0428327021e097c0498717204e032a00ec08d0072007400fc1a9031d007601c80291196008c04681dd0ed215ec3b9801d03f6084c00f821908a6091a00fc21b003e083c685421b9c42087c68a41fb8e2a2c1c31881fb0e85084e10d8e471a36088c71341dd864e06a405341ad9a4610dc721413b87fe144409d408d8046232c0428039097616dc01483270ee6043c4e58933144602344f841518caa180c094c71703c903a62e1840520ea04ea065c0290cbe04846958e4f042638e2057c2610111025e09080888127024c68682211a45024e10f84531c5d02263c1802c80c301844c1402d805a345c1078d0c805b087c21b8e228047232c01680230072249c0ba8039010a00a412c81cf139624cc0468a2280e70644021c2591395008e01c8599010a)))) (q (q (ReplayFast.packedGroup 6 0x4c05d815500021c5c38881eb09d200bc0cd8117011602ac1f980db1d3e0994025896c80b300dc079828f011900ce01e814080271e940ac81551cca000400984950b8a07242e1803300ee0164347815902aa1e9400080131cca12542e281c900da232c03d8ce1159e2b4410e815d199613940bc897480f710dc0b38dac802712542e281c90b862ee478c8e650802068c0bc8013098600f40c1833f06a208ac7f64077836a01ec6028c0319f210dc03b8dfa80f706d42298abd1576086467b80778802068c02d81790a123ffa036c15502b2007a01bc1191bea087c67c40318482114c10f8da6803713e46d6401783ee190c00d806d026201dc01b8031002e1c5c00f8a9100b1005e0fb880500da190c0008003025a042401e8037002e00c4266801b026201dc0f584e100f500c603686430002000c00d81f7026201dc0188eab00f719fc0794017825a005c06e91a9007900de00d81f700da04c403b812d0c860004001865f02fa2014084803d01b201ec26681ef006e13842f380f2806f07bc3f8810300ce03cc38b81771196087401b407b803607dc036813100ee190c000800300621454755870b01e501de32180010006197c0be873907fa10040848031001a016c28481bb02ee05c4193808e807f232c01f820c80db07dc00087390df601dc03680d280ef030c7b4406d83ee19fa030c06d00c101ce00e821f1a3101560b786890d0a390a018c179036a0702015c7170291008e0278075018d005600683e702f204cc0b8801f002a3c14609817d035200c405a8023005603d2018c179006200540998171003e03840cc80f7182606a40be812b030600341f381770b7a0154355907f004501561da80f9073d008e0118092800f007c0188007080205f40eb8055022206b40654031800201ca003c031003e05e400084010b92044403b812f0a0e028c04e81b5002602a400380c102ca07240c3803c800f11b4003807b007902a6000828f016611b415e803c8063007c0008030814704bc00f805b0002028c018cf050802170c08881cb038e00c406080a9017a1faa051c4010b8604441f28093013a008e0118120813b000437c407780ee007c000817101061e0c04984010c420714047802f045a07dc0904077826605c40418c128043020c00f817102ee051419383fd0b92172c1ff800d002a00040918483023a06640c1812b02fa03dc051807702e602840104083803e05c40bb815b01260004083810d02260ffc091809d1fda00d40c0808282b71e0c08981a2828b007c00080c70192079402b80751dee0972047c0a7023a05e406c851280e705ec12e81e480e319540a283e701b2064a02fc0730d1e1a1472284371a49007e02f801f01e5017e0ee80f31e32017c0f5878310523a3c0398121000208b4035820100e2062202fc1dd01e63c64023800103b2056c02f812d0142023c02c80730c060f8c0198ced0e723abc32c80c108de18ec19c82670fd5023e000815b036a076c78c8643045a1254019808f0bea09a40b6817109c213940db833f0dcd05b60008643045a023c0b684d51cbe062604e808280bf076402f800101e6056c00980590022003430183210289017e00080f303b2056c0c481730a9a3c640238643045a01ac05d84950066023c2fa8ebd032607545f1816d00be143438c41d98cbe07620eec0f302fa06b48cf87e117720766090807283af092c76441d59dee064a025c2771412280c497804b140d074e03e868f1c92073e1078e34811b39ec04640a180020602041c0a1139500e6041803880bb017401c403d807a00e2014c0290071073682480388227044c01c401f803e00e20e2c2310071064e0c98038837f410401c41b9839a00e206fc0df007106ce3ce8038836306cc01c406f80de00e20c5c18b0071067e0cf80388297052c01c4195832a00e20d7c1f50071025604a8038809f013c01c417f82fe00e2013c027007106b61e580388353240401c41a59e9e00e20d0ca5b0071065e500803883233f6401c418f9a7600e20c4cca7007106067aa803882fb42a401c417b9fb600e20bcc599007105ce2cd803882c71dc401c4159897600e20aac4b9007105463b68038829316dc01c41418b6600e209dc5b1007104d62d78038826316b401c412d8b5600e2095c57d0071049e2bc8038824b04447e2411988a6088467a41118d7600d439c41098c720752048c091018d041601c84b9000203240638047223a079402b859908f2380c08541038ef200e207fc0390aee157207cd14d007103de01c85510a9216cc2ad83550aae12ec01e40c58136031204bc0971f8503ce21c81a481e3026c0778169018903be11f809b199d03b630e80e988020386000811081b7036c1288df281b7094410f8cf681ab000406340b9982e02e40f240d19e26030e00080c2819b114c6fd40c5999a056411f40b182ce359a04dc16702d608fa040c453043e38d2036c087042a06f4683404b86da2ab4453887f106e227c41e8e7f0c8a1c942b9817d087e129c333859701363ad40368b2f093e439c40186950936020410884ff009602c43d68224818700cc06440bf9bfa08446fc40bd83d214e413240b5800203ba057c0c915b60792051c1bf0b960ff204bc1d9049902364f8827513fd02264fa81c513ed02160b4816719e5020e30986311eba3d7c1e9802880ff) (ReplayFast.packedGroup 6 0x31c002804f001e011c0f28ae9002a00340314015800a0004001800f0046031c0238057012a05240088ef700271c4c0d940118002062c002400980060912003c00f1196001c8288003002600440a4870b0e2e0054095814b032204844ba800902d2054c27c8d7d0a16385200ac00302921c5c00788cb000a065c00a81671a0201040d3819c802b003c0b488ca8027000c0f04011800e04840039051001e232c00181490e2e36740b58ce2801f001400180010056062a003c00502fe19ec003817d0c2600143178785000600040a4807f018e1c5c04c8263075a062c586818c800f00140018613004e033c0088007086a0f740cb817f0002003c38587110e2e06cc0c580130202000c00080650cf5004e46581b3036a05f40018001182e1aa408a806b009a035c180809701f608fa003c1b5000a05fc00180010c2610bc83484e9037e02e4361871100d607b400381470cf500460018094801b000c095809f0322178483a400782f204d2002c0030002031c0038003018601fc0068005008e406406880950292000438b871101c6419c46585c101d60854026400d836a049c73240078006052400887170006052400988cb001a001c03f81430099004e00880030002001c38b80e2801b00440068003037a021c03091031981004600181e4801f000c0a4400d815a001e00180d4800b000c000813b02f204fa001c00302aa056400080c1003e001400380db014a005c00a4007803a000c0aa81590002004c091846d0b92174c0034005803e056400080050b8617ac2f880130021001600f8001003a05540ac87f107d2003c0068005057a46a40d88fa90e22004602f8030800b000c000815902aa0fa400680050fe2007400381eb03de00441908070802305540ac87f1003a000c00083e9001a00140088007027a07ba00fc0030002030400e815502b200cc2ea803900da232c00f80290fe20fa40068005000e2a44024402982aa175400e81b502b20f8c75e8af9075a05cc0c2802e803f00cc0ac803901e500760ac801d0072055400f8159024a007200fc01d003e05640aa802907ca00540ac815500520f9400080da803f000c00090d7018100760ac815500520f940008037003e0074016815902aa00a41f2803301261a14718821f1a49007e00e815902aa00a41f28003000201f400f8229045e232c0e9803b007a012c01a8ec9004900f60b1806f0cf500760aa8111002605640aa802907ca005c00e402d82b2055401483e5000200b400b8111007a004c05f8689008500f60aa8ced006a01a2016c159005a024c3478159000200cc113402d82b2000401686810d1e08846fb402d82b2024a014c00100523af4016803d007e170c0ac80451cc2039c009801c808b00040148ebd005a00f401f85c302b201143448e0f01ce004c05f4045800200a475e802d007a00fc2e181591cce039c00980439c760844728403f807e1a043478e10807f398c3428e08807b00b400180010bce17a43a781cd007e179c01681590002000c3a785ed0bd605546f58e391a7a383c0fe8088805b00a475e85c3000605540ac8001002e004c01e803b0e9e07dc016803f82aa048201dc07d04521a143478055041e38c2014c5c50b8605cc01d815100521d8c19c803f029a047a01fc03b02a200a40228003000205cc3b18345067217cc021815907a6055432f803e808717142e1815502b200047ee8ec5080238f402e403f807a074c129403d9e9a017c0af403b806600ec57c81b907a603ca01dc173000605540ac80011e9a1e0c1f3800f001a3d640028d45007600f4014806d05a207ba01dc15902aa0f9c00885c702ea1332019c00302b203b2018c031086e0332018ccf7043233e2017c4c70065004e001815901d1001e0bc81b5098600ca001c1590026000c0bc812d000e409c0524007800604b40034003800604c40da812b0026056401780a50fa6437c04581ba805f04c4003c01302b202041244003800e000a00ec0431c9238a41118d1c800f055410b80010212004c0ac800701b6005601686850039001e0d881c90b92055410b8001021201e40098159057a0ff402d91af0e16024c01b8015005e232c0418006802b05640098031000200dc0bb88cb0d0a053a001c159002a01640a087170006437c0bb803b1195000e001803f002a01640a080f90026056400080db005a1a140ac801302aa1c5c0f5810303ee036400e8ebf0096232c03382010241019e0aa804b11961334249810703110076039820f0039016600a8059002605640c780670e2e437c0bb80c51195016600a801302b2409c033404b82aa0086090817d027219140724015802a232c01f8003002605640008093006e03cc01087a31e5a00be342820c8043056400980f302aa036404988cb0986141c0f7802f022e046c0be802101e100ee0b480ee80432de40904015807e000c009815502b203cc01084c30a0e05dc003c327002a001a010c01301e605540ac87a300760082021c1cf0422140c688403f82aa056400b81408007056400080330006190c0ac803306a2060c1a3801301760554000814101f2040c02580f300863c14132867b007e3fb402c403f800202ec1a3835102b23c141328103067e060c10480990456016c01f81771d321df407f80a6809705040ac8033020603e40fb835506a206140c18347030e)) (q (ReplayFast.packedGroup 4 0xc0d280050026008c0078021046a005c7a98ebd1d7e3c1c6d6829b0bfa186c6c7800b088601443ec882d00360892007c0190006003c66f402380060004048400f8d26003a010c019002e000c00080c719be008402b8cdd0912339483280468043000c00080c705f2032200fc003000202ba009c0170026000c0a48017032216ec10180010e16070a00cc0210046007c00080030192031c03a8017000a003402381e515d2015c56d85f1035e006405b88cb00de0a2c77980250656026a012c3990919008e00b80210002000c0648005008e07945748ddb0be206ba010c01f001a000c46581490e2e026a00fc0170027000400180c7019217040a4801302f607ac56d81288027000c04a81490002031c06480530b8200148d88adb002607aa00bc021002e008c0ab800f003e1a446b74023803e003c3488ce28043000c00b80010192031c2e087ff003e1a44007401f8002000c06480c719be005c0ab81611ada17046aa400f8002000c06380c919ae005c00781610b8203f200ec0030002031c0a180c8802f00344654015804a00d401040118cb206ac32e400f82ae02c2006c0a10002000c002804f0022031c0a48023001e07940238ae900ae006400a800d064e0c843868017021e04bc0cf40178142000c0a481f71396004419083270002) (q (ReplayFast.packedGroup 2 0xc00080051196052438b8085003a04dc007868b03a1003e00688cb003a03ba002c0090002000c064800b000a0034465800f02f2037c0c8817b0296079457480fb002a3c7c5a5400f8002000c063804720ea170c2e4810b020a004400f400b8016003c0098019000600040638cdf19ca338440488508017) (ReplayFast.packedGroup 1 0x90002000c002812b0322008c003804680130004002817d013e46040d08fbf032900160058009001a138a000c00b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33774 : (runProg 6 (evenMask 217) (s33774,get4 s33774 0) p33774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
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
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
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
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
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
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h20 h39 h44 h56 h64 h68 h72 h79 h80 h84 h103 h108 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u17 := (R (R (R (R Z4189 u15 15) u20 20) u79 79) u84 84)
  have u81 := (R (R (R (R Z4190 u15 15) u20 20) u79 79) u84 84)
  have u33 := (R (R (R (R Z4191 u15 15) u20 20) u79 79) u84 84)
  have u97 := (R (R (R (R Z4192 u15 15) u20 20) u79 79) u84 84)
  have good : Claims4 f s33774 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1111,(R (R Z5330 u20 20) u84 84),Z1111,Z1111⟩,⟨(R (R Z1814 u97 97) u103 103),Z6464,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2577 49),Z7662,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z256,Z3830,Z256,Z256⟩,⟨(R u72 Z1241 72),Z5637,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z1974,Z6624,Z1974,Z1974⟩,(R u56 Z2841 56)⟩,⟨⟨Z495,Z4996,Z495,Z495⟩,⟨Z1409,Z6078,Z1409,Z1409⟩,⟨Z2204,(R Z6834 u68 68),Z2204,Z2204⟩,Z3044⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5210 u15 15) u79 79),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1536 93),(R Z6294 u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2361 109),(R Z7361 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1137,(R (R Z5363 u20 20) u84 84),Z1137,Z1137⟩,⟨(R u44 Z1833 44),Z6510,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2615 113),Z7735,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3874,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1321,(R Z5954 u68 68),Z1321,Z1321⟩,⟨(R u39 Z2002 39),Z6681,(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u49 Z2895 49)⟩,⟨⟨Z512,(R (R Z5064 u15 15) u79 79),Z512,Z512⟩,⟨(R u124 Z1449 124),Z6128,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u44 Z2247 44),(R Z6858 u68 68),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R Z720 u80 80),(R (R Z5233 u15 15) u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1606,(R Z6344 u80 80),Z1606,Z1606⟩,⟨(R u44 Z2442 44),(R Z7442 u80 80),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3368⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3684,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1158,Z5422,Z1158,Z1158⟩,⟨(R u45 Z1880 45),Z6548,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2731,Z7771,Z2731,Z2731⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z4911,(R (R u72 (R Z400 u68 68) 72) u80 80),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨Z1350,(R Z5988 u68 68),Z1350,Z1350⟩,⟨(R u45 Z2090 45),(R Z6738 u68 68),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u124 Z2973 124)⟩,⟨⟨Z562,Z5096,Z562,Z562⟩,⟨(R u93 Z1488 93),Z6190,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2312 45),(R Z7078 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3201⟩,⟨⟨Z927,(R (R Z5258 u15 15) u79 79),Z927,Z927⟩,⟨(R Z1656 u80 80),Z6384,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7477 u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3456⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3759,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1193,Z5541,Z1193,Z1193⟩,⟨Z1946,Z6584,Z1946,Z1946⟩,⟨Z2785,(R Z7836 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z459,(R (R Z4935 u15 15) u79 79),Z459,Z459⟩,⟨Z1380,(R Z6024 u68 68),Z1380,Z1380⟩,⟨Z2171,(R (R Z6787 u68 68) u80 80),Z2171,Z2171⟩,Z3018⟩,⟨⟨(R u44 Z580 44),Z5181,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1504 29),(R Z6230 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2329,Z7207,Z2329,Z2329⟩,Z3260⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R Z5292 u15 15) u79 79),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1756,Z6430,Z1756,Z1756⟩,⟨(R u49 Z2530 49),Z7543,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1117,(R (R Z5339 u20 20) u84 84),Z1117,Z1117⟩,⟨(R u44 Z1820 44),Z6476,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2587 49),(R Z7677 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3848,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1281 93),Z5724,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1983 39),Z6658,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u56 Z2847 56)⟩,⟨⟨Z499,Z5007,Z499,Z499⟩,⟨Z1413,Z6086,Z1413,Z1413⟩,⟨Z2232,(R Z6840 u68 68),Z2232,Z2232⟩,(R u124 Z3082 124)⟩,⟨⟨Z671,(R (R Z5215 u15 15) u79 79),Z671,Z671⟩,⟨(R u29 Z1555 29),(R Z6310 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2365 109),(R Z7405 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1142,(R (R Z5372 u20 20) u84 84),Z1142,Z1142⟩,⟨Z1837,Z6518,Z1837,Z1837⟩,⟨Z2628,(R Z7740 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z293,Z3878,Z293,Z293⟩,⟨Z1328,(R Z5962 u68 68),Z1328,Z1328⟩,⟨(R u39 Z2035 39),(R Z6688 u64 64),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u113 Z2933 113)⟩,⟨⟨Z536,(R (R Z5071 u15 15) u79 79),Z536,Z536⟩,⟨(R u124 Z1458 124),Z6146,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u44 Z2255 44),(R Z6876 u68 68),(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z790,(R (R Z5237 u15 15) u79 79),Z790,Z790⟩,⟨Z1627,Z6354,Z1627,Z1627⟩,⟨(R Z2459 u64 64),(R Z7449 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3725,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1170,Z5437,Z1170,Z1170⟩,⟨(R u109 Z1917 109),Z6556,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2750 56),(R Z7786 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),Z4920,(R (R u72 (R Z405 u68 68) 72) u80 80),(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨Z1355,(R Z5996 u68 68),Z1355,Z1355⟩,⟨(R u109 Z2121 109),(R Z6753 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2979⟩,⟨⟨Z567,Z5142,Z567,Z567⟩,⟨(R u93 Z1492 93),Z6198,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),(R Z7173 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3208⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5263 u15 15) u79 79),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1723,(R Z6400 u64 64),Z1723,Z1723⟩,⟨(R u113 Z2511 113),(R Z7484 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3488⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3764,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1197,Z5576,Z1197,Z1197⟩,⟨Z1954,Z6592,Z1954,Z1954⟩,⟨(R u56 Z2796 56),Z7846,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z469,(R (R Z4941 u20 20) u84 84),Z469,Z469⟩,⟨Z1390,Z6038,Z1390,Z1390⟩,⟨(R Z2183 u108 108),(R (R Z6791 u68 68) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3024 u60 60)⟩,⟨⟨(R u44 Z584 44),(R (R (R (R Z5195 u15 15) u20 20) u79 79) u84 84),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u29 Z1508 29),Z6242,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),(R Z7296 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3293⟩,⟨⟨(R u93 Z1070 93),(R (R Z5302 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1761 u97 97),Z6438,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2550 113),Z7559,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1125,(R (R Z5345 u20 20) u84 84),Z1125,Z1125⟩,⟨Z1825,Z6484,Z1825,Z1825⟩,⟨(R u49 Z2591 49),(R Z7684 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3854,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1293 93),Z5738,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1989 39),Z6666,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u56 Z2856 56)⟩,⟨⟨Z503,Z5041,Z503,Z503⟩,⟨Z1425,(R Z6098 u64 64),Z1425,Z1425⟩,⟨(R Z2237 u108 108),(R (R Z6847 u64 64) u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u124 Z3089 124)⟩,⟨⟨Z688,(R (R Z5221 u15 15) u79 79),Z688,Z688⟩,⟨(R u29 Z1568 29),(R Z6328 u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2385 45),(R Z7419 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3671,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,(R (R Z5380 u20 20) u84 84),Z1146,Z1146⟩,⟨Z1850,Z6528,Z1850,Z1850⟩,⟨(R (R Z2677 u84 84) u120 120),Z7755,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3882,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1336,(R (R Z5972 u68 68) u80 80),Z1336,Z1336⟩,⟨(R u56 Z2044 56),Z6696,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z2946⟩,⟨⟨Z546,(R (R Z5075 u20 20) u84 84),Z546,Z546⟩,⟨(R u29 Z1473 29),Z6156,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z6940 u80 80),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z799 u8 8) u15 15),(R (R Z5245 u15 15) u79 79),(R (R Z799 u8 8) u15 15),(R (R Z799 u8 8) u15 15)⟩,⟨(R Z1631 u64 64),Z6366,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7458 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3732,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1179,Z5462,Z1179,Z1179⟩,⟨Z1928,Z6564,Z1928,Z1928⟩,⟨Z2770,(R Z7793 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4924 u15 15) u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1359,(R Z6008 u68 68),Z1359,Z1359⟩,⟨(R u44 Z2138 44),(R Z6770 u68 68),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u124 Z2986 124)⟩,⟨⟨Z571,Z5150,Z571,Z571⟩,⟨(R u93 Z1496 93),Z6210,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),(R Z7191 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z5271 u15 15) u79 79),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1736 u33 33),Z6410,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2522,Z7504,Z2522,Z2522⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3794,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1201,Z5601,Z1201,Z1201⟩,⟨Z1962,Z6606,Z1962,Z1962⟩,Z2828⟩,⟨⟨Z478,(R (R Z4946 u20 20) u84 84),Z478,Z478⟩,⟨Z1394,Z6054,Z1394,Z1394⟩,⟨Z2187,(R Z6813 u68 68),Z2187,Z2187⟩,(R u124 Z3030 124)⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R (R Z5199 u15 15) u20 20) u79 79) u84 84),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1528 93),Z6270,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2337 45),(R Z7303 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3300⟩,⟨⟨(R u93 Z1083 93),(R (R Z5316 u20 20) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1770 39),(R Z6448 u64 64),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2554 113),Z7625,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3632,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1133,(R (R Z5356 u20 20) u84 84),Z1133,Z1133⟩,⟨(R u44 Z1829 44),Z6496,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2605 113),Z7707,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3861,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1311,Z5907,Z1311,Z1311⟩,⟨(R u39 Z1996 39),Z6674,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z508,(R (R Z5060 u15 15) u79 79),Z508,Z508⟩,⟨Z1442,Z6114,Z1442,Z1442⟩,⟨Z2241,(R Z6852 u68 68),Z2241,Z2241⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z714,(R (R Z5225 u15 15) u79 79),Z714,Z714⟩,⟨(R u93 Z1590 93),(R Z6338 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),(R Z7430 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1151,(R (R Z5388 u20 20) u84 84),Z1151,Z1151⟩,⟨(R (R Z1868 u68 68) u108 108),Z6536,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2713 113),(R Z7762 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z382 72),(R (R Z4904 u15 15) u79 79),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1344,(R Z5980 u68 68),Z1344,Z1344⟩,⟨(R u72 Z2071 72),(R Z6706 u64 64),(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R Z2969 u60 60)⟩,⟨⟨Z558,Z5089,Z558,Z558⟩,⟨(R u93 Z1484 93),Z6178,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2301 45),Z7027,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5251 u15 15) u79 79),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1650,Z6372,Z1650,Z1650⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7466 u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1183,Z5510,Z1183,Z1183⟩,⟨Z1939,Z6572,Z1939,Z1939⟩,⟨(R Z2781 u120 120),Z7810,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4928 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1368,(R Z6016 u68 68),Z1368,Z1368⟩,⟨(R u44 Z2152 44),(R (R Z6782 u68 68) u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z2990⟩,⟨⟨(R u44 Z575 44),Z5163,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1500,Z6218,Z1500,Z1500⟩,⟨(R u109 Z2324 109),(R Z7197 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3246⟩,⟨⟨Z980,(R (R Z5279 u15 15) u79 79),Z980,Z980⟩,⟨Z1751,Z6418,Z1751,Z1751⟩,⟨(R u49 Z2526 49),Z7531,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3823,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u56 Z1216 56),Z5618,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1969,Z6614,Z1969,Z1969⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z488,Z4959,Z488,Z488⟩,⟨Z1403,Z6066,Z1403,Z1403⟩,⟨(R u44 Z2197 44),(R Z6823 u68 68),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u124 Z3034 124)⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R (R Z5206 u15 15) u20 20) u79 79) u84 84),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1532 93),Z6282,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2357 109),Z7344,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u124 Z3309 124)⟩,⟨⟨Z1096,(R (R Z5321 u20 20) u84 84),Z1096,Z1096⟩,⟨Z1799,Z6456,Z1799,Z1799⟩,⟨(R u113 Z2558 113),(R Z7651 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1112,(R (R Z5331 u20 20) u84 84),Z1112,Z1112⟩,⟨(R Z1815 u97 97),Z6470,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2578 49),Z7663,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z266,Z3842,Z266,Z266⟩,⟨(R (R Z1249 u84 84) u120 120),Z5666,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1975,(R Z6628 u64 64),Z1975,Z1975⟩,(R u56 Z2843 56)⟩,⟨⟨Z496,Z5000,Z496,Z496⟩,⟨Z1410,Z6080,Z1410,Z1410⟩,⟨Z2209,(R Z6835 u68 68),Z2209,Z2209⟩,Z3051⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5211 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1552,(R Z6298 u80 80),Z1552,Z1552⟩,⟨(R u109 Z2362 109),Z7383,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1138,(R (R Z5364 u20 20) u84 84),Z1138,Z1138⟩,⟨Z1834,Z6512,Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z7736,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z290,Z3875,Z290,Z290⟩,⟨Z1322,(R Z5956 u68 68),Z1322,Z1322⟩,⟨Z2030,Z6682,Z2030,Z2030⟩,(R u113 Z2921 113)⟩,⟨⟨Z528,(R (R Z5066 u15 15) u79 79),Z528,Z528⟩,⟨Z1451,Z6130,Z1451,Z1451⟩,⟨(R u44 Z2249 44),(R Z6869 u68 68),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨(R Z721 u80 80),(R (R Z5234 u15 15) u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1618,(R (R Z6346 u64 64) u80 80),Z1618,Z1618⟩,⟨Z2444,(R Z7444 u80 80),Z2444,Z2444⟩,Z3370⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1160,Z5433,Z1160,Z1160⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6550,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2734,Z7782,Z2734,Z2734⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z4912,(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1351,(R Z5990 u68 68),Z1351,Z1351⟩,⟨(R u109 Z2110 109),(R Z6748 u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z563 u79 79),Z5117,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1489 93),Z6192,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),(R Z7080 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3205⟩,⟨⟨Z928,(R (R Z5259 u15 15) u79 79),Z928,Z928⟩,⟨(R Z1657 u80 80),Z6386,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2506 113),(R Z7479 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3458⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3761,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1194,Z5558,Z1194,Z1194⟩,⟨Z1947,Z6586,Z1947,Z1947⟩,⟨(R Z2786 u120 120),(R Z7839 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z460,(R (R Z4936 u15 15) u79 79),Z460,Z460⟩,⟨Z1383,(R (R Z6026 u64 64) u68 68),Z1383,Z1383⟩,⟨Z2179,(R (R Z6788 u68 68) u80 80),Z2179,Z2179⟩,(R Z3020 u60 60)⟩,⟨⟨(R u44 Z581 44),Z5182,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1505 29),(R Z6232 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),Z7284,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3261⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z5296 u15 15) u79 79),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1758,Z6432,Z1758,Z1758⟩,⟨(R u49 Z2531 49),Z7544,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3613,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1119,(R (R Z5340 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1821,Z6478,Z1821,Z1821⟩,⟨(R u49 Z2588 49),Z7678,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3849,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1286 93),Z5732,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1984 39),Z6660,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u56 Z2850 56)⟩,⟨⟨Z500,Z5014,Z500,Z500⟩,⟨Z1414,Z6088,Z1414,Z1414⟩,⟨Z2233,(R Z6842 u68 68),Z2233,Z2233⟩,(R u124 Z3083 124)⟩,⟨⟨Z682,(R (R Z5216 u15 15) u79 79),Z682,Z682⟩,⟨(R u29 Z1557 29),(R Z6314 u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2382,(R Z7407 u80 80),Z2382,Z2382⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1143,(R (R Z5373 u20 20) u84 84),Z1143,Z1143⟩,⟨(R u44 Z1838 44),Z6520,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7742,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z298,Z3879,Z298,Z298⟩,⟨Z1330,(R Z5964 u68 68),Z1330,Z1330⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6690,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z537 u15 15),(R (R Z5072 u15 15) u79 79),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R Z1460 u84 84),Z6148,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u44 Z2260 44),(R (R Z6877 u64 64) u68 68),(R u44 Z2260 44),(R u44 Z2260 44)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z793,(R (R Z5238 u15 15) u79 79),Z793,Z793⟩,⟨(R Z1628 u64 64),Z6358,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2469,(R Z7451 u80 80),Z2469,Z2469⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3726,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1172,Z5441,Z1172,Z1172⟩,⟨(R (R Z1920 u97 97) u103 103),Z6558,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2754,Z7787,Z2754,Z2754⟩⟩,⟨⟨Z406,(R (R (R (R Z4921 u15 15) u20 20) u79 79) u84 84),Z406,Z406⟩,⟨Z1356,(R Z5998 u68 68),Z1356,Z1356⟩,⟨(R u109 Z2122 109),(R Z6758 u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z2983 124)⟩,⟨⟨Z568,Z5146,Z568,Z568⟩,⟨(R u93 Z1493 93),Z6200,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),(R Z7188 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3209⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z5266 u15 15) u79 79),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1729,Z6402,Z1729,Z1729⟩,⟨(R u113 Z2512 113),(R Z7486 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3765,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1198,Z5586,Z1198,Z1198⟩,⟨Z1956,Z6594,Z1956,Z1956⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7848 u64 64),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z471,(R (R Z4942 u20 20) u84 84),Z471,Z471⟩,⟨Z1391,(R Z6042 u80 80),Z1391,Z1391⟩,⟨(R Z2184 u108 108),(R (R (R Z6792 u64 64) u68 68) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 Z3026 124)⟩,⟨⟨(R u44 Z585 44),(R (R (R (R Z5196 u15 15) u20 20) u79 79) u84 84),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1509 29),Z6246,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),(R Z7298 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3294⟩,⟨⟨(R u93 Z1076 93),(R (R Z5312 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1762 u97 97),Z6442,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2551 113),(R Z7560 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1128,(R (R Z5346 u20 20) u84 84),Z1128,Z1128⟩,⟨(R u44 Z1826 44),Z6486,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2602 113),(R Z7696 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z281,Z3855,Z281,Z281⟩,⟨(R Z1304 u81 81),Z5754,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u39 Z1990 39),Z6668,(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R u56 Z2859 56)⟩,⟨⟨Z504,(R (R (R (R Z5057 u15 15) u20 20) u79 79) u84 84),Z504,Z504⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z6100 u64 64),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2238 u108 108),(R Z6848 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u124 Z3091 124)⟩,⟨⟨Z694,(R (R Z5222 u15 15) u79 79),Z694,Z694⟩,⟨(R u93 Z1580 93),(R Z6330 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7421 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1147,(R (R Z5381 u20 20) u84 84),Z1147,Z1147⟩,⟨Z1856,(R Z6530 u64 64),Z1856,Z1856⟩,⟨Z2681,Z7757,Z2681,Z2681⟩⟩,⟨⟨(R u72 Z329 72),Z3883,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1341,(R Z5974 u68 68),Z1341,Z1341⟩,⟨(R u56 Z2047 56),(R Z6698 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z2965⟩,⟨⟨Z547,(R (R Z5077 u20 20) u84 84),Z547,Z547⟩,⟨(R u29 Z1474 29),Z6162,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z6942 u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z802 u8 8) u15 15),(R (R Z5246 u15 15) u79 79),(R (R Z802 u8 8) u15 15),(R (R Z802 u8 8) u15 15)⟩,⟨(R Z1632 u64 64),Z6368,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7459 u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1180,Z5464,Z1180,Z1180⟩,⟨Z1935,(R Z6566 u64 64),Z1935,Z1935⟩,⟨Z2777,Z7803,Z2777,Z2777⟩⟩,⟨⟨Z429,(R (R Z4925 u15 15) u79 79),Z429,Z429⟩,⟨Z1360,(R Z6010 u68 68),Z1360,Z1360⟩,⟨Z2145,(R Z6771 u68 68),Z2145,Z2145⟩,(R u124 Z2987 124)⟩,⟨⟨(R u44 Z572 44),Z5156,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u93 Z1497 93),Z6212,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),(R Z7193 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z5275 u15 15) u79 79),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1737 u33 33),Z6412,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2523 49),Z7514,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3496⟩⟩,⟨⟨⟨Z218,Z3797,Z218,Z218⟩,⟨Z1203,Z5602,Z1203,Z1203⟩,⟨Z1963,Z6608,Z1963,Z1963⟩,Z2831⟩,⟨⟨Z483,(R (R Z4950 u20 20) u84 84),Z483,Z483⟩,⟨Z1395,Z6056,Z1395,Z1395⟩,⟨(R Z2188 u108 108),(R Z6818 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 Z3031 124)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R (R Z5201 u15 15) u20 20) u79 79) u84 84),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1529 93),Z6272,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2338 45),(R Z7305 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u93 Z1088 93),(R (R Z5317 u20 20) u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z1771 39),Z6450,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2555 113),Z7643,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨Z35,Z3633,Z35,Z35⟩,⟨Z1134,(R (R Z5357 u20 20) u84 84),Z1134,Z1134⟩,⟨Z1830,Z6498,Z1830,Z1830⟩,⟨(R u113 Z2612 113),Z7708,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3866,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1315,Z5915,Z1315,Z1315⟩,⟨(R u39 Z1998 39),Z6676,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z509,(R (R Z5061 u15 15) u79 79),Z509,Z509⟩,⟨(R u124 Z1443 124),Z6118,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2243 44),(R Z6854 u68 68),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u124 Z3100 124)⟩,⟨⟨Z715,(R (R Z5226 u15 15) u79 79),Z715,Z715⟩,⟨(R u93 Z1592 93),(R Z6341 u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2411 109),(R Z7432 u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3355⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3679,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1153,(R (R Z5397 u20 20) u84 84),Z1153,Z1153⟩,⟨(R (R Z1869 u68 68) u108 108),Z6538,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2714 113),(R Z7765 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4905 u20 20) u84 84),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1347,(R Z5982 u68 68),Z1347,Z1347⟩,⟨(R u72 Z2074 72),(R Z6708 u64 64),(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z559 u79 79),Z5092,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1485 93),Z6182,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),Z7029,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5252 u15 15) u79 79),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1653 u80 80),Z6378,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2490 49),(R Z7474 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3741,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1184,Z5526,Z1184,Z1184⟩,⟨Z1940,Z6578,Z1940,Z1940⟩,⟨(R Z2782 u120 120),(R Z7811 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4930 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R Z6018 u68 68),Z1369,Z1369⟩,⟨Z2156,(R (R Z6783 u68 68) u80 80),Z2156,Z2156⟩,Z2991⟩,⟨⟨Z576,Z5172,Z576,Z576⟩,⟨(R u29 Z1501 29),Z6220,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),(R Z7198 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3257⟩,⟨⟨Z982,(R (R Z5280 u15 15) u79 79),Z982,Z982⟩,⟨Z1752,Z6420,Z1752,Z1752⟩,⟨(R u49 Z2527 49),Z7540,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3826,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1229,Z5623,Z1229,Z1229⟩,⟨Z1971,Z6616,Z1971,Z1971⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨Z489,Z4964,Z489,Z489⟩,⟨Z1406,Z6068,Z1406,Z1406⟩,⟨(R u44 Z2198 44),(R (R Z6828 u64 64) u68 68),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u124 Z3035 124)⟩,⟨⟨Z618,(R (R (R (R Z5207 u15 15) u20 20) u79 79) u84 84),Z618,Z618⟩,⟨(R u93 Z1533 93),Z6286,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2358 109),Z7345,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3314 u120 120)⟩,⟨⟨Z1101,(R (R Z5325 u20 20) u84 84),Z1101,Z1101⟩,⟨Z1800,Z6458,Z1800,Z1800⟩,⟨Z2574,Z7654,Z2574,Z2574⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3594,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1114,(R (R Z5333 u20 20) u84 84),Z1114,Z1114⟩,⟨(R (R Z1817 u97 97) u103 103),Z6472,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2579 49),Z7673,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z267,Z3843,Z267,Z267⟩,⟨Z1254,Z5718,Z1254,Z1254⟩,⟨Z1976,Z6654,Z1976,Z1976⟩,(R u56 Z2844 56)⟩,⟨⟨Z497,Z5005,Z497,Z497⟩,⟨Z1411,Z6082,Z1411,Z1411⟩,⟨Z2229,(R (R Z6838 u64 64) u68 68),Z2229,Z2229⟩,(R u124 Z3079 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5212 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R Z6302 u80 80),Z1553,Z1553⟩,⟨(R u109 Z2363 109),Z7390,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1139,(R (R Z5366 u20 20) u84 84),Z1139,Z1139⟩,⟨(R u44 Z1835 44),Z6514,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2617 113),Z7737,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z291,Z3876,Z291,Z291⟩,⟨Z1323,(R Z5958 u68 68),Z1323,Z1323⟩,⟨(R u39 Z2032 39),Z6683,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z533 u15 15),(R (R Z5067 u15 15) u79 79),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u124 Z1452 124),Z6134,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u44 Z2251 44),(R Z6870 u68 68),(R u44 Z2251 44),(R u44 Z2251 44)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z722,(R (R Z5235 u15 15) u79 79),Z722,Z722⟩,⟨Z1620,(R (R Z6348 u64 64) u80 80),Z1620,Z1620⟩,⟨Z2450,(R Z7445 u80 80),Z2450,Z2450⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3688,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1165,Z5434,Z1165,Z1165⟩,⟨(R u109 Z1905 109),Z6552,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2748 56),Z7783,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),Z4914,(R u72 (R Z402 u68 68) 72),(R u72 (R Z402 u68 68) 72)⟩,⟨Z1353,(R Z5992 u68 68),Z1353,Z1353⟩,⟨(R u109 Z2115 109),(R (R Z6749 u68 68) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z564 u79 79),Z5138,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1490 93),Z6194,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),Z7087,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3206⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5261 u15 15) u79 79),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1658 u80 80),Z6390,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2507 113),(R Z7481 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3470⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3762,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1195,Z5566,Z1195,Z1195⟩,⟨Z1948,Z6588,Z1948,Z1948⟩,⟨Z2787,Z7844,Z2787,Z2787⟩⟩,⟨⟨Z465,(R (R Z4939 u20 20) u84 84),Z465,Z465⟩,⟨Z1388,(R (R Z6028 u64 64) u68 68),Z1388,Z1388⟩,⟨Z2180,(R (R Z6789 u68 68) u80 80),Z2180,Z2180⟩,(R Z3022 u60 60)⟩,⟨⟨Z582,(R (R (R (R Z5193 u15 15) u20 20) u79 79) u84 84),Z582,Z582⟩,⟨(R u29 Z1506 29),(R Z6234 u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),Z7285,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3263⟩,⟨⟨(R Z988 u81 81),(R (R Z5297 u15 15) u79 79),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1759 u97 97),Z6434,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2532 49),(R Z7545 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1122,(R (R Z5341 u20 20) u84 84),Z1122,Z1122⟩,⟨Z1822,Z6480,Z1822,Z1822⟩,⟨(R u49 Z2589 49),Z7680,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3850,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1287 93),Z5733,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1986 39),Z6662,(R u39 Z1986 39),(R u39 Z1986 39)⟩,(R u56 Z2852 56)⟩,⟨⟨Z501,Z5015,Z501,Z501⟩,⟨Z1416,Z6090,Z1416,Z1416⟩,⟨Z2235,(R Z6843 u68 68),Z2235,Z2235⟩,(R u124 Z3085 124)⟩,⟨⟨Z685,(R (R Z5217 u15 15) u79 79),Z685,Z685⟩,⟨(R u29 Z1564 29),(R Z6316 u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),(R Z7409 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1144,(R (R Z5375 u20 20) u84 84),Z1144,Z1144⟩,⟨Z1845,Z6524,Z1845,Z1845⟩,⟨(R u124 Z2662 124),(R Z7747 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z300,Z3880,Z300,Z300⟩,⟨Z1332,(R Z5966 u68 68),Z1332,Z1332⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6692,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R u113 Z2939 113)⟩,⟨⟨Z541,(R (R Z5073 u20 20) u84 84),Z541,Z541⟩,⟨(R u29 Z1468 29),Z6150,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 Z2264 44),(R (R Z6882 u64 64) u68 68),(R u44 Z2264 44),(R u44 Z2264 44)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z796,(R (R Z5240 u15 15) u79 79),Z796,Z796⟩,⟨(R Z1629 u64 64),Z6362,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2475,(R Z7455 u80 80),Z2475,Z2475⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3729,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1175,Z5454,Z1175,Z1175⟩,⟨Z1924,Z6560,Z1924,Z1924⟩,⟨Z2768,Z7789,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4922 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,(R Z6000 u68 68),Z1357,Z1357⟩,⟨(R Z2133 u97 97),(R (R Z6764 u68 68) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u44 Z569 44),Z5147,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1494 93),Z6202,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),(R Z7189 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3211⟩,⟨⟨(R Z934 u81 81),(R (R Z5267 u15 15) u79 79),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1734 u33 33),Z6404,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2515 113),(R (R Z7488 u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3491⟩⟩,⟨⟨⟨Z194,Z3767,Z194,Z194⟩,⟨Z1199,Z5598,Z1199,Z1199⟩,⟨Z1960,Z6596,Z1960,Z1960⟩,(R u39 Z2804 39)⟩,⟨⟨Z472,(R (R Z4943 u20 20) u84 84),Z472,Z472⟩,⟨Z1392,Z6046,Z1392,Z1392⟩,⟨(R Z2185 u108 108),(R Z6798 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 Z3028 124)⟩,⟨⟨Z594,(R (R (R (R Z5197 u15 15) u20 20) u79 79) u84 84),Z594,Z594⟩,⟨(R u29 Z1510 29),Z6254,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2335 45),(R Z7299 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u93 Z1077 93),(R (R Z5313 u20 20) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1763 u97 97),Z6444,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2552 113),(R Z7596 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1131,(R (R Z5352 u20 20) u84 84),Z1131,Z1131⟩,⟨(R u44 Z1827 44),(R Z6490 u64 64),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2603 113),Z7700,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z282,Z3856,Z282,Z282⟩,⟨Z1307,Z5778,Z1307,Z1307⟩,⟨(R u39 Z1994 39),(R Z6670 u64 64),(R u39 Z1994 39),(R u39 Z1994 39)⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z506,(R (R Z5058 u15 15) u79 79),Z506,Z506⟩,⟨(R (R Z1438 u20 20) u60 60),Z6102,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2239 u108 108),(R Z6850 u68 68),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u124 Z3093 124)⟩,⟨⟨Z695,(R (R Z5223 u15 15) u79 79),Z695,Z695⟩,⟨(R u93 Z1581 93),(R Z6334 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2394 45),(R Z7426 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3674,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,(R (R Z5383 u20 20) u84 84),Z1148,Z1148⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z6532 u64 64),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u49 Z2682 49),(R Z7758 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3884,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1342,(R Z5976 u68 68),Z1342,Z1342⟩,⟨Z2067,(R Z6700 u64 64),Z2067,Z2067⟩,(R Z2967 u60 60)⟩,⟨⟨Z548,(R (R Z5079 u20 20) u84 84),Z548,Z548⟩,⟨(R u29 Z1477 29),(R Z6168 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),(R Z6944 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3158⟩,⟨⟨Z883,(R (R Z5247 u15 15) u79 79),Z883,Z883⟩,⟨Z1639,Z6370,Z1639,Z1639⟩,⟨(R Z2485 u80 80),(R Z7462 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1181,Z5466,Z1181,Z1181⟩,⟨Z1936,(R Z6568 u64 64),Z1936,Z1936⟩,⟨Z2778,Z7804,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4926 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1362,(R Z6012 u68 68),Z1362,Z1362⟩,⟨(R u44 Z2150 44),(R Z6775 u68 68),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u124 Z2988 124)⟩,⟨⟨Z573,Z5158,Z573,Z573⟩,⟨(R u93 Z1498 93),Z6214,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),(R Z7194 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z5276 u15 15) u79 79),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1749,Z6414,Z1749,Z1749⟩,⟨(R u49 Z2524 49),Z7523,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3799,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 Z1205 56),Z5607,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1966,Z6610,Z1966,Z1966⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨Z485,(R (R Z4951 u20 20) u84 84),Z485,Z485⟩,⟨Z1396,Z6058,Z1396,Z1396⟩,⟨Z2189,(R Z6819 u68 68),Z2189,Z2189⟩,(R u124 Z3032 124)⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R (R (R Z5202 u15 15) u20 20) u79 79) u84 84),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u93 Z1530 93),Z6274,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2339 45),(R (R Z7306 u64 64) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u124 Z3303 124)⟩,⟨⟨(R Z1091 u81 81),(R (R Z5318 u20 20) u84 84),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u39 Z1772 39),Z6452,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2556 113),Z7646,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3635,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1135,(R (R Z5361 u20 20) u84 84),Z1135,Z1135⟩,⟨Z1831,Z6500,Z1831,Z1831⟩,⟨(R u113 Z2613 113),Z7725,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3868,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1316,Z5935,Z1316,Z1316⟩,⟨(R u39 Z1999 39),Z6678,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z510,(R (R Z5062 u15 15) u79 79),Z510,Z510⟩,⟨Z1445,Z6122,Z1445,Z1445⟩,⟨(R u44 Z2244 44),(R (R Z6855 u64 64) u68 68),(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R Z718 u80 80),(R (R Z5228 u15 15) u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1594 93),(R Z6342 u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2420 109),(R Z7439 u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3357⟩⟩,⟨⟨⟨Z88,Z3680,Z88,Z88⟩,⟨Z1154,(R (R Z5401 u20 20) u84 84),Z1154,Z1154⟩,⟨(R (R Z1870 u68 68) u108 108),Z6540,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2719 113),(R Z7767 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z389 72),Z4906,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1348,(R Z5984 u68 68),Z1348,Z1348⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6710 u64 64),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z2971⟩,⟨⟨(R Z560 u79 79),Z5093,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1486 93),Z6184,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2304 45),(R Z7030 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3183⟩,⟨⟨(R Z908 u17 17),(R (R Z5256 u15 15) u79 79),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1654,Z6380,Z1654,Z1654⟩,⟨(R u49 Z2492 49),(R Z7475 u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1187,Z5531,Z1187,Z1187⟩,⟨Z1943,Z6580,Z1943,Z1943⟩,⟨(R Z2783 u120 120),Z7833,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4931 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,(R Z6020 u68 68),Z1370,Z1370⟩,⟨Z2161,(R (R Z6784 u68 68) u80 80),Z2161,Z2161⟩,Z2997⟩,⟨⟨(R u44 Z578 44),Z5176,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u29 Z1502 29),Z6226,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),(R Z7199 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3258⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z5283 u15 15) u79 79),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1753,Z6426,Z1753,Z1753⟩,⟨(R u49 Z2528 49),Z7541,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3527⟩⟩,⟨⟨⟨Z244,Z3827,Z244,Z244⟩,⟨(R u72 Z1230 72),Z5632,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z1972,Z6618,Z1972,Z1972⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨Z491,Z4981,Z491,Z491⟩,⟨Z1407,Z6070,Z1407,Z1407⟩,⟨(R u44 Z2199 44),(R Z6830 u68 68),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3037⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5208 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),(R Z6290 u64 64),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2359 109),Z7348,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3317⟩,⟨⟨Z1107,(R (R Z5327 u20 20) u84 84),Z1107,Z1107⟩,⟨(R (R Z1812 u97 97) u103 103),Z6460,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2575,(R Z7659 u64 64),Z2575,Z2575⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1116,(R (R Z5338 u20 20) u84 84),Z1116,Z1116⟩,⟨Z1818,Z6474,Z1818,Z1818⟩,⟨(R u49 Z2586 49),Z7674,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3847,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u29 Z1255 29),Z5723,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1982 39),Z6656,(R u39 Z1982 39),(R u39 Z1982 39)⟩,(R u56 Z2846 56)⟩,⟨⟨Z498,Z5006,Z498,Z498⟩,⟨Z1412,Z6084,Z1412,Z1412⟩,⟨Z2230,(R Z6839 u68 68),Z2230,Z2230⟩,(R u124 Z3080 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5213 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),(R Z6306 u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2364 109),(R Z7403 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1140,(R (R Z5367 u20 20) u84 84),Z1140,Z1140⟩,⟨(R u44 Z1836 44),Z6516,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2626,Z7739,Z2626,Z2626⟩⟩,⟨⟨Z292,Z3877,Z292,Z292⟩,⟨Z1327,(R Z5960 u68 68),Z1327,Z1327⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6684,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z534 u15 15),(R (R Z5068 u15 15) u79 79),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u124 Z1455 124),Z6138,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u44 Z2253 44),(R (R Z6873 u64 64) u68 68),(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z789,(R (R Z5236 u15 15) u79 79),Z789,Z789⟩,⟨Z1623,Z6350,Z1623,Z1623⟩,⟨(R u44 Z2453 44),(R Z7447 u80 80),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3710,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,Z5436,Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z6554,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2749 56),Z7785,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),Z4919,(R (R u72 (R Z404 u68 68) 72) u80 80),(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨Z1354,(R Z5994 u68 68),Z1354,Z1354⟩,⟨(R u109 Z2116 109),(R Z6752 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2978⟩,⟨⟨Z565,Z5141,Z565,Z565⟩,⟨(R u93 Z1491 93),Z6196,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),Z7165,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3207⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5262 u15 15) u79 79),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1712,(R Z6398 u64 64),Z1712,Z1712⟩,⟨(R u113 Z2508 113),(R (R Z7482 u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3471⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3763,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1196,Z5571,Z1196,Z1196⟩,⟨Z1950,Z6590,Z1950,Z1950⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7845 u64 64),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z466,(R (R Z4940 u20 20) u84 84),Z466,Z466⟩,⟨Z1389,Z6034,Z1389,Z1389⟩,⟨Z2182,(R (R Z6790 u68 68) u80 80),Z2182,Z2182⟩,(R Z3023 u60 60)⟩,⟨⟨(R u44 Z583 44),(R (R (R (R Z5194 u15 15) u20 20) u79 79) u84 84),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u29 Z1507 29),Z6238,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),(R Z7295 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5301 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1760 u97 97),Z6436,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2549 113),Z7552,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1124,(R (R Z5342 u20 20) u84 84),Z1124,Z1124⟩,⟨(R u44 Z1823 44),Z6482,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2590 49),(R Z7681 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3852,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1292 93),Z5737,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1987 39),Z6664,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u56 Z2853 56)⟩,⟨⟨Z502,Z5022,Z502,Z502⟩,⟨Z1419,Z6094,Z1419,Z1419⟩,⟨(R Z2236 u108 108),(R Z6844 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u124 Z3087 124)⟩,⟨⟨Z686,(R (R Z5220 u15 15) u79 79),Z686,Z686⟩,⟨(R u29 Z1566 29),(R Z6326 u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7417 u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1145,(R (R Z5376 u20 20) u84 84),Z1145,Z1145⟩,⟨Z1847,Z6526,Z1847,Z1847⟩,⟨(R u124 Z2668 124),Z7754,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u39 Z316 39),Z3881,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1335,(R Z5968 u68 68),Z1335,Z1335⟩,⟨(R u56 Z2042 56),Z6694,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z2942⟩,⟨⟨Z542,(R (R Z5074 u20 20) u84 84),Z542,Z542⟩,⟨(R u29 Z1469 29),Z6154,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6911,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R Z798 u8 8) u15 15),(R (R Z5241 u15 15) u79 79),(R (R Z798 u8 8) u15 15),(R (R Z798 u8 8) u15 15)⟩,⟨(R Z1630 u64 64),Z6364,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2482 u108 108),(R Z7457 u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3410⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3730,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1177,Z5457,Z1177,Z1177⟩,⟨Z1925,Z6562,Z1925,Z1925⟩,⟨Z2769,(R Z7790 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4923 u15 15) u79 79),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1358,(R Z6006 u68 68),Z1358,Z1358⟩,⟨Z2136,(R Z6768 u68 68),Z2136,Z2136⟩,(R u124 Z2985 124)⟩,⟨⟨Z570,Z5148,Z570,Z570⟩,⟨(R u93 Z1495 93),Z6204,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),(R Z7190 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z936,(R (R Z5268 u15 15) u79 79),Z936,Z936⟩,⟨(R Z1735 u33 33),Z6408,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7493,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3793,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1200,Z5599,Z1200,Z1200⟩,⟨Z1961,(R Z6600 u64 64),Z1961,Z1961⟩,(R u39 Z2807 39)⟩,⟨⟨Z475,(R (R Z4945 u20 20) u84 84),Z475,Z475⟩,⟨Z1393,Z6050,Z1393,Z1393⟩,⟨(R Z2186 u108 108),(R (R Z6805 u64 64) u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 Z3029 124)⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R (R (R Z5198 u15 15) u20 20) u79 79) u84 84),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1527 93),Z6258,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2336 45),(R Z7302 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u93 Z1082 93),(R (R Z5314 u20 20) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,(R Z6446 u64 64),Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z7618,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1132,(R (R Z5353 u20 20) u84 84),Z1132,Z1132⟩,⟨Z1828,Z6494,Z1828,Z1828⟩,⟨(R u113 Z2604 113),Z7706,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3857,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1309,Z5797,Z1309,Z1309⟩,⟨(R u39 Z1995 39),(R Z6672 u64 64),(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨Z507,(R (R Z5059 u15 15) u79 79),Z507,Z507⟩,⟨(R (R Z1439 u20 20) u60 60),Z6106,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2240 u108 108),(R Z6851 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u124 Z3096 124)⟩,⟨⟨Z696,(R (R Z5224 u15 15) u79 79),Z696,Z696⟩,⟨(R u93 Z1583 93),(R Z6336 u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7428 u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1149,(R (R Z5384 u20 20) u84 84),Z1149,Z1149⟩,⟨(R Z1867 u68 68),Z6534,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2708 113),Z7761,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3886,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1343,(R Z5978 u68 68),Z1343,Z1343⟩,⟨(R u72 Z2069 72),Z6702,(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R Z2968 u60 60)⟩,⟨⟨Z554,(R (R Z5081 u20 20) u84 84),Z554,Z554⟩,⟨(R u29 Z1483 29),Z6170,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2299 45),Z6951,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z5249 u15 15) u79 79),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1643,Z6371,Z1643,Z1643⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7464 u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3738,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1182,Z5508,Z1182,Z1182⟩,⟨Z1937,Z6570,Z1937,Z1937⟩,⟨Z2780,Z7808,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4927 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1365,(R Z6014 u68 68),Z1365,Z1365⟩,⟨(R u44 Z2151 44),(R (R Z6781 u68 68) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z2989⟩,⟨⟨(R u44 Z574 44),Z5159,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1499 93),Z6216,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),(R Z7196 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3242⟩,⟨⟨Z979,(R (R Z5278 u15 15) u79 79),Z979,Z979⟩,⟨Z1750,Z6416,Z1750,Z1750⟩,⟨(R u49 Z2525 49),(R Z7530 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3800,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u56 Z1210 56),Z5610,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1967,Z6612,Z1967,Z1967⟩,(R Z2835 u120 120)⟩,⟨⟨Z486,Z4953,Z486,Z486⟩,⟨Z1400,Z6062,Z1400,Z1400⟩,⟨(R u44 Z2191 44),(R Z6820 u68 68),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u124 Z3033 124)⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R (R Z5203 u15 15) u20 20) u79 79) u84 84),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1531 93),Z6278,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),Z7312,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3306⟩,⟨⟨Z1095,(R (R Z5320 u20 20) u84 84),Z1095,Z1095⟩,⟨(R Z1789 u33 33),Z6454,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2557 113),Z7648,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3637,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1136,(R (R Z5362 u20 20) u84 84),Z1136,Z1136⟩,⟨(R u44 Z1832 44),Z6504,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2614 113),Z7733,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3873,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1318,Z5939,Z1318,Z1318⟩,⟨(R u39 Z2001 39),Z6680,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2893⟩,⟨⟨Z511,(R (R Z5063 u15 15) u79 79),Z511,Z511⟩,⟨(R u124 Z1446 124),Z6126,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 Z2246 44),(R Z6857 u68 68),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R Z719 u80 80),(R (R Z5229 u15 15) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1604 u79 79),(R Z6343 u80 80),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2435,(R Z7440 u80 80),Z2435,Z2435⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1155,(R (R Z5407 u20 20) u84 84),Z1155,Z1155⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6546,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2720 113),Z7770,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z395 72),Z4910,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1349,(R Z5986 u68 68),Z1349,Z1349⟩,⟨(R u45 Z2084 45),(R Z6712 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2972 u60 60)⟩,⟨⟨(R Z561 u79 79),Z5095,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1487 93),Z6186,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2305 45),(R Z7076 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3195⟩,⟨⟨Z926,(R (R Z5257 u15 15) u79 79),Z926,Z926⟩,⟨(R Z1655 u80 80),Z6382,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2496 49),(R Z7476 u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3455⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3758,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1192,Z5533,Z1192,Z1192⟩,⟨Z1945,Z6582,Z1945,Z1945⟩,⟨(R Z2784 u120 120),Z7835,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z455,(R (R Z4932 u15 15) u79 79),Z455,Z455⟩,⟨Z1374,(R Z6022 u68 68),Z1374,Z1374⟩,⟨Z2170,(R (R Z6785 u68 68) u80 80),Z2170,Z2170⟩,Z2999⟩,⟨⟨Z579,Z5177,Z579,Z579⟩,⟨(R u29 Z1503 29),Z6228,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2328 109),(R Z7200 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3259⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z5284 u15 15) u79 79),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1755,Z6428,Z1755,Z1755⟩,⟨(R u49 Z2529 49),Z7542,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3528⟩⟩,⟨⟨⟨Z247,Z3829,Z247,Z247⟩,⟨(R u72 Z1235 72),Z5636,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1973,Z6620,Z1973,Z1973⟩,(R Z2839 u103 103)⟩,⟨⟨Z492,Z4989,Z492,Z492⟩,⟨Z1408,Z6072,Z1408,Z1408⟩,⟨Z2203,(R Z6831 u68 68),Z2203,Z2203⟩,Z3042⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5209 u15 15) u79 79),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1535 93),(R Z6292 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2360 109),Z7349,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3318⟩,⟨⟨Z1108,(R (R Z5329 u20 20) u84 84),Z1108,Z1108⟩,⟨(R (R Z1813 u97 97) u103 103),Z6462,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2576 49),Z7661,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3586⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33774 ok33774)
