import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s35784 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 9076897090125446414440) (lf 57349)) (node (lf 7181033515) (lf 109961363914776) (lf 7181033515) (lf 7181033515)) (node (lf 57730333810761) (lf 1062934733606715404) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726059) (lf 1108013059601661960) (lf 15906726059) (lf 15906726059))) (node (node (lf 3020005387) (lf 3375481) (lf 3020005387) (lf 3020005387)) (node (lf 11215908654132681342992) (lf 131952938975276) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 133055269986450) (lf 137999715794980) (lf 133055269986450) (lf 133055269986450)) (node (lf 62129856946225) (lf 1044916484390125588) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161207443) (lf 16912769148) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 138553498501216) (lf 100617327796375) (lf 100617327796375)) (node (lf 778315) (lf 108862053679174) (lf 778315) (lf 778315)) (node (lf 7986913385) (lf 1098968476816900132) (lf 7986913385) (lf 7986913385))) (node (node (lf 972878684850667668) (lf 1144052852273938499) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8389107757) (lf 9371954901322555981888) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 1044912086343319560) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157563658807279808) (lf 140753461166128) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1335431) (lf 3440973) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307651596) (lf 9371720692151699734552) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663115) (lf 972862741193359374) (lf 1663115) (lf 1663115)) (node (lf 139104127639757) (lf 8560181039900245147660) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339638579221) (lf 109963242962996) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415315) (lf 137999849750566) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303419347177) (lf 140747421122580) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 98966046916740) (lf 1144008874291871788) (lf 98966046916740) (lf 98966046916740)) (node (lf 3825655833) (lf 900814489111822380) (lf 3825655833) (lf 3825655833)) (node (lf 1663131) (lf 138003205521488) (lf 1663131) (lf 1663131)) (node (lf 1040507) (lf 9076843009546522525732) (lf 1040507) (lf 1040507))) (node (node (lf 303139) (lf 109960827043856) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 129752774959212) (lf 12953575607) (lf 12953575607)) (node (lf 7852630117) (lf 1044916484389896200) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 9076843020541638803512) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1351813) (lf 3490135) (lf 1351813) (lf 1351813)) (node (lf 61026184060971) (lf 9371765728147973521432) (lf 61026184060971) (lf 61026184060971)) (node (lf 1062970472097464460) (lf 972862741596012564) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368015970476) (lf 738668407435853838) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1187857) (lf 783715955561054232) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 139650191573046) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 140748629696550) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566549) (lf 828744798566744086) (lf 8389566549) (lf 8389566549))) (node (node (lf 963853893275631750) (lf 1008906383028650038) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 516157) (lf 8265006131814288850990) (lf 516157) (lf 516157)) (node (lf 138553499295948) (lf 1130534362850115672) (lf 138553499295948) (lf 138553499295948)) (node (lf 9445872513900345000124) (lf 1153051258119880742) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15369281669) (lf 6715398548333900709904) (lf 15369281669) (lf 15369281669)) (node (lf 140750441906360) (lf 138001997414408) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274567) (lf 101158828245000) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 9076843028238220197958) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3178857) (lf 13355901063) (lf 13355901063)) (node (lf 105015105872015) (lf 1143997876692221976) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192781) (lf 1130531059885998102) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 7305586274501646270484) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473609) (lf 12885426211) (lf 3288473609) (lf 3288473609)) (node (lf 65424767508519) (lf 13690896460) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288921) (lf 138005084799024) (lf 6510288921) (lf 6510288921)) (node (lf 8523800663) (lf 8707908120375079010326) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677893641) (lf 1135019264605519939) (lf 1677893641) (lf 1677893641)) (node (lf 1466539) (lf 9371864823832450269238) (lf 1466539) (lf 1466539)) (node (lf 141302345490649) (lf 1108015261108060268) (lf 141302345490649) (lf 141302345490649)) (node (lf 9408965512754617893054) (lf 130849266335792) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 100617059360903) (lf 8855337954478412857360) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736542807803314182) (lf 17181925384) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781927) (lf 1062958370958917640) (lf 16577781927) (lf 16577781927)) (node (lf 3178801) (lf 1108016358136594512) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548869) (lf 3440961) (lf 9076897092324469669996) (lf 548869)) (node (lf 11745452171) (lf 123155503644696) (lf 11745452171) (lf 11745452171)) (node (lf 12101532535098593321030) (lf 1098963530625744908) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 9224444023324234301610) (lf 140753863868424) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217707533) (lf 3539321) (lf 42334217707533) (lf 42334217707533)) (node (lf 1466419) (lf 100067235512366) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 1130531060825522212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 140747420860436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1677893651) (lf 783720904101576748) (lf 1677893651) (lf 1677893651)) (node (lf 135801968320663) (lf 139654889193596) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 1130531063107223622) (lf 1810643) (lf 1810643)) (node (lf 7986815033) (lf 891802891542118436) (lf 7986815033) (lf 7986815033))) (node (node (lf 1269907) (lf 6715299469142098378768) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 9298167931624653324364) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 78070694395912) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 1044936275599687736) (lf 3219847) (lf 3219847)))) (node (node (node (lf 729663413244969092) (lf 3244369) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 130303739125901) (lf 8264925054926368129048) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162573) (lf 1130534357884059662) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 1044912086343876620) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 123157382692916) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415303) (lf 137999850012710) (lf 135804250415303) (lf 135804250415303)) (node (lf 140753663541480) (lf 9076843000750429503508) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 47832446984211) (lf 900815593925050414) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362543129) (lf 8265060173910305767468) (lf 4362543129) (lf 4362543129)) (node (lf 6510321741) (lf 138004547862608) (lf 6510321741) (lf 6510321741)) (node (lf 2056427) (lf 1153056755543883812) (lf 2056427) (lf 2056427))) (node (node (lf 1400995) (lf 123154966773776) (lf 1400995) (lf 1400995)) (node (lf 17114325175) (lf 85222083428360) (lf 17114325175) (lf 17114325175)) (node (lf 16443580645) (lf 82466593488904) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 9076897063737167347768) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3440987) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060943) (lf 8855301930079440338968) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040845511) (lf 1071941933398343700) (lf 16040845511) (lf 16040845511)) (node (lf 69826572574827) (lf 78070694674446) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1140973577) (lf 89620398899224) (lf 1140973577) (lf 1140973577)) (node (lf 134702859460773) (lf 117660629778496) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106603593) (lf 138001997414448) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727329169461) (lf 140747555078166) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870385950048390) (lf 105564055699520) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516139) (lf 8265006135112823734324) (lf 516139) (lf 516139)) (node (lf 8523604055) (lf 1130533264412213352) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902529118) (lf 972878680487821360) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8412526040113556504708) (lf 9297969740255699828752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369609417) (lf 138003205521416) (lf 15369609417) (lf 15369609417)) (node (lf 7449927719) (lf 129749620228104) (lf 7449927719) (lf 7449927719)) (node (lf 3211559) (lf 1044953867785797712) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760533807327459983364) (lf 3342697) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1071961176664260774) (lf 9298239960631389061144) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750363153) (lf 1130537656955863062) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194287) (lf 9002686729286012026900) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731948684) (lf 13423108168) (lf 9731948684) (lf 9731948684)) (node (lf 65424633159703) (lf 138552156323916) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509721) (lf 17180876848) (lf 123709622509721) (lf 123709622509721)) (node (lf 140204310421719) (lf 1153051257046138902) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 48929945329673) (lf 138549404860500) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056363) (lf 8855401025763917086774) (lf 2056363) (lf 2056363)) (node (lf 1153045214564942040) (lf 1099009161364930670) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304358904033) (lf 1098997064119550000) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 15637733541) (lf 1134986279256752144) (lf 15637733541) (lf 15637733541)) (node (lf 13490512007) (lf 738675560435449868) (lf 13490512007) (lf 13490512007)) (node (lf 7584161865) (lf 118753162035208) (lf 7584161865) (lf 7584161865)) (node (lf 3195187) (lf 8707908156658962727000) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 1153055660998295662) (lf 548883)) (node (lf 26941055131685) (lf 6420241640352802766872) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638143177) (lf 140747891376140) (lf 15638143177) (lf 15638143177)) (node (lf 62129722466349) (lf 7305649320498383061004) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112709673787531) (lf 3391869) (lf 112709673787531) (lf 112709673787531)) (node (lf 12148170899) (lf 11677630510) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1130534359360454692) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510992464) (lf 9002839851673342902292) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 46732801155093) (lf 900814494413422636) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 7527082324569524437036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 1130534361642156102) (lf 1827027) (lf 1827027)) (node (lf 7852466233) (lf 1044925280483409956) (lf 7852466233) (lf 7852466233))) (node (node (lf 204817) (lf 684626313834856464) (lf 204817) (lf 204817)) (node (lf 1135012671898681516) (lf 1135030259721961556) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1990891) (lf 1107963581577674760) (lf 1990891) (lf 1990891)) (node (lf 3482023) (lf 1107986671322398776) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 846771849111306380) (lf 810731501447970840) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114947084) (lf 698140415546802196) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057627309) (lf 9002983962463372509196) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96216999387275) (lf 819744752043212816) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593337380) (lf 105565330604086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 1130531060959739942) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662547) (lf 1153051256911921172) (lf 16443662547) (lf 16443662547))) (node (node (lf 84023517546404981246148614) (lf 98966985932852) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953526455) (lf 8855446056262632734764) (lf 12953526455) (lf 12953526455)) (node (lf 8389369941) (lf 138005084799056) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675216444) (lf 140748628820006) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10773348927599370608674) (lf 6641602564839673528336) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11806208975238779568176) (lf 137999715434504) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1941733) (lf 1098960780235292680) (lf 1941733) (lf 1941733)) (node (lf 3277079) (lf 1062958370958999622) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764852231) (lf 3408225) (lf 4764852231) (lf 4764852231)) (node (lf 61026049777679) (lf 7896125281440327368728) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783528134) (lf 1130493676490096662) (lf 130856783528134) (lf 130856783528134)) (node (lf 110621361578709332567834670) (lf 140747018207246) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5435957263) (lf 1134990677303123992) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759972) (lf 139650862661696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401673) (lf 138003205521456) (lf 5973401673) (lf 5973401673)) (node (lf 1135041812513980596) (lf 9076689879462610255894) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 31337759301653) (lf 1135012667535679552) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548467) (lf 1008905279020630068) (lf 1548467) (lf 1548467)) (node (lf 1827031) (lf 1108013062084804712) (lf 1827031) (lf 1827031)) (node (lf 115457101795695841518534718) (lf 1107986671322202160) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10846928735012479320070) (lf 8264961079325340647440) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15302492360) (lf 138004547862536) (lf 15302492360) (lf 15302492360)) (node (lf 16040927463) (lf 17180262408) (lf 16040927463) (lf 16040927463)) (node (lf 3326247) (lf 1071984262045827152) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205143287027277828) (lf 3285391) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 35737416622125) (lf 98967589650476) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396716465226405969936) (lf 1130494776941264932) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114718439) (lf 738671708118220820) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187982) (lf 1335380) (lf 1187982) (lf 1187982)) (node (lf 93696104703966975552176150) (lf 16107044948) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159866687640) (lf 138001057972280) (lf 123159866687640) (lf 123159866687640)) (node (lf 140204310323383) (lf 747687703466000420) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5973155865) (lf 1135024762163740739) (lf 5973155865) (lf 5973155865)) (node (lf 4362575925) (lf 9372080996614564446262) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 140753461534830) (lf 843877) (lf 843877)) (node (lf 141304224686273) (lf 1071984262045827120) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 127555698213028) (lf 9371954874934276915216) (lf 127555698213028) (lf 127555698213028)) (node (lf 1035945575462789254) (lf 828747552983023628) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638257865) (lf 134148203872264) (lf 15638257865) (lf 15638257865)) (node (lf 3506485) (lf 9003074076237361938520) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 774702704428941336) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679563) (lf 137998239137806) (lf 1679563) (lf 1679563)) (node (lf 110016824881924623630434348) (lf 76971183046668) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 112711552868493) (lf 3506557) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308920467) (lf 138550143057966) (lf 16308920467) (lf 16308920467)) (node (lf 65426780905495) (lf 1130538757407031332) (lf 65426780905495) (lf 65426780905495)) (node (lf 13577312604388730732592) (lf 1044916484390387732) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 810731505810817156) (lf 1008900885470511148) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953558581) (lf 9297969755648862617644) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 1130538759688732742) (lf 1728715) (lf 1728715)) (node (lf 1693418338862694456) (lf 1107975676206120996) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 794641) (lf 95667175669776) (lf 794641) (lf 794641)) (node (lf 8523358271) (lf 9372026971011221946454) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 828743699054886920) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 1153040264211398712) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 7084369463003828371480) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980237) (lf 1130494775867523092) (lf 13758980237) (lf 13758980237)) (node (lf 139104127393965) (lf 9076861010750892507148) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11745239183) (lf 1144003925214478352) (lf 11745239183) (lf 11745239183)) (node (lf 101716973740197) (lf 117659958689846) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571270) (lf 1130534359494672422) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16309182643) (lf 9076536757075279380502) (lf 16309182643) (lf 16309182643))) (node (node (lf 118207768879239) (lf 1144013272338382900) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288703129) (lf 7379517380278345973806) (lf 106115288703129) (lf 106115288703129)) (node (lf 1024093) (lf 1130531064315183192) (lf 1024093) (lf 1024093)) (node (lf 141304224719069) (lf 1107976775717748774) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11611185285) (lf 7527046280379342618640) (lf 11611185285) (lf 11611185285)) (node (lf 1153027620231151800) (lf 16844718088) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876133) (lf 90165322481672) (lf 1876133) (lf 1876133)) (node (lf 3473693) (lf 8560262136579375169606) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943850287122137102) (lf 963853888913047576) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130856783495310) (lf 137998776008726) (lf 130856783495310) (lf 130856783495310)) (node (lf 140203907735787) (lf 1071934784022380558) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44531361882121) (lf 12080930868) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857885867424645268) (lf 123158724870216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287332377) (lf 138004547862576) (lf 53332287332377) (lf 53332287332377)) (node (lf 138554908639412) (lf 1062931982679932950) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 5972893719) (lf 1144024264971190339) (lf 5972893719) (lf 5972893719)) (node (lf 1564851) (lf 7896071254737473241142) (lf 1564851) (lf 1564851)) (node (lf 6510338137) (lf 1071986464089030764) (lf 6510338137) (lf 6510338137)) (node (lf 9445881521099734106334) (lf 1107994367903711280) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11745419399) (lf 8265006115321614434320) (lf 11745419399) (lf 11745419399)) (node (lf 15302492292) (lf 138005084798984) (lf 15302492292) (lf 15302492292)) (node (lf 16577847527) (lf 1098979471933243400) (lf 16577847527) (lf 16577847527)) (node (lf 3506477) (lf 1071986461069115472) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446959) (lf 112161729380396) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167571) (lf 891802896575283236) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 828743699055116308) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3422740499) (lf 15033720928) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091735) (lf 131955757547606) (lf 105015777091735) (lf 105015777091735)) (node (lf 778333) (lf 1130537659237564472) (lf 778333) (lf 778333)) (node (lf 1144050111280365750) (lf 972867685371478052) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 119309428007063) (lf 1135039058432458864) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074925) (lf 8265105220901695832128) (lf 4094074925) (lf 4094074925)) (node (lf 827427) (lf 140754334695542) (lf 827427) (lf 827427)) (node (lf 1157564759124345024) (lf 1108015258624950320) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 15570763940) (lf 95667712540696) (lf 15570763940) (lf 15570763940)) (node (lf 44535120453641) (lf 137998105182220) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175145161) (lf 1062968266563715080) (lf 16175145161) (lf 16175145161)) (node (lf 3359035) (lf 1153056759033544792) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 1153055660595642472) (lf 90117)) (node (lf 11745468587) (lf 112160387203096) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 1130533258238197772) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943819) (lf 140753058463752) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167489035) (lf 3408249) (lf 5167489035) (lf 5167489035)) (node (lf 11216124826914795126800) (lf 138550008840236) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 64327403610133) (lf 972867689868099620) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856913489) (lf 1062930883168043028) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161436819) (lf 16912449603) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 139653010145376) (lf 135801968418983) (lf 135801968418983)) (node (lf 680011) (lf 138001997496390) (lf 680011) (lf 680011)) (node (lf 7986913369) (lf 1107975676205858852) (lf 7986913369) (lf 7986913369))) (node (node (lf 972878684850667668) (lf 83572547584016) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1024061) (lf 8855355999663247949896) (lf 1024061) (lf 1024061)) (node (lf 1892581) (lf 1098955282677071880) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 1108019656671526960) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 7084333434206809341976) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 1044920335231418382) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 8707754992490189996044) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828891648401546) (lf 3441023) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 29140480991253) (lf 112162266251316) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 891803996086911014) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153054011731837160) (lf 9002983966861419020308) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 98966248267908) (lf 819750800632234030) (lf 98966248267908) (lf 98966248267908)) (node (lf 35737953542169) (lf 8855337969871575646252) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956932425629850) (lf 127553751547984) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072827) (lf 9076861023945032040484) (lf 2072827) (lf 2072827))) (node (node (lf 319523) (lf 112159850332176) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 85221546491912) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 1062930883167813640) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 8781713129760258621496) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3277145) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 7379562404179991855128) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040681671) (lf 1044920335634071572) (lf 16040681671) (lf 16040681671)) (node (lf 9298226494919463764140) (lf 738668409583337486) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9346855575561) (lf 810737553325326360) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025317) (lf 109964048269376) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 140754334040102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 82468741185558) (lf 8389566517) (lf 8389566517))) (node (node (lf 963870386017198226) (lf 1144014371850010678) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 499763) (lf 9298167915131978907694) (lf 499763) (lf 499763)) (node (lf 1826911) (lf 1130537661385048152) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 9076897053841562697766) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 99517413499013) (lf 7379481334988652527632) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 10402529288) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 5369102344) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 1153049061244076102) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 13356032135) (lf 13356032135)) (node (lf 131404458746023) (lf 8265105198911463276568) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750395921) (lf 1062934734277804054) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192058031) (lf 675621313334919188) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5435957257) (lf 12886237248) (lf 5435957257) (lf 5435957257)) (node (lf 65424767508503) (lf 117661435084876) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973286937) (lf 135250333057072) (lf 5973286937) (lf 5973286937)) (node (lf 8523800631) (lf 9076843001849941131286) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825410069) (lf 1144026463994478659) (lf 3825410069) (lf 3825410069)) (node (lf 1466523) (lf 1008906378532257846) (lf 1466523) (lf 1466523)) (node (lf 141302345474265) (lf 1108015258960576620) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304359002353) (lf 135247849717808) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 127005875364007) (lf 8265060158517142978576) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 698136016963354636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 1098987168514752520) (lf 15503777959) (lf 15503777959)) (node (lf 3211569) (lf 1108019656671526992) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 90119) (lf 3473729) (lf 1153055660864077932) (lf 90119)) (node (lf 15772016811) (lf 131951596797976) (lf 15772016811) (lf 15772016811)) (node (lf 14564270279) (lf 1130537656284774412) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 140753998102536) (lf 1941613) (lf 1941613))) (node (node (lf 5167751181) (lf 3187075) (lf 5167751181) (lf 5167751181)) (node (lf 3691421747) (lf 105564793733166) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486623764) (lf 1062939682415673380) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 62129722695729) (lf 828743700665794580) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3556941843) (lf 810742501865848876) (lf 3556941843) (lf 3556941843)) (node (lf 7010591510958326464662) (lf 6641611587432091074604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 1062958374113345606) (lf 1810635) (lf 1810635)) (node (lf 7986683961) (lf 8707755005684329529380) (lf 7986683961) (lf 7986683961))) (node (node (lf 1269899) (lf 7084234350616960499728) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 9371954907919625748556) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 972855590743293960) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 1062950674377605176) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3293521) (lf 1089541) (lf 1089541)) (node (lf 130304812884133) (lf 9371729699350954491928) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124504285802504266) (lf 1098963530759962638) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507057823917) (lf 1062926485121794060) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1215980696489771014) (lf 10939924496) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 64325255864341) (lf 131953475846196) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441649815) (lf 972868789379727398) (lf 119311441649815) (lf 119311441649815)) (node (lf 140753663525096) (lf 1153049057888632852) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 47832446984199) (lf 95668451049518) (lf 47832446984199) (lf 47832446984199)) (node (lf 106115288719541) (lf 8855355984270085161004) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389402717) (lf 130852286480464) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 828753594659766310) (lf 2072701) (lf 2072701))) (node (node (lf 1466531) (lf 131951059927056) (lf 1466531) (lf 1466531)) (node (lf 17114325167) (lf 85222217662472) (lf 17114325167) (lf 17114325167)) (node (lf 1908965) (lf 82468740972552) (lf 1908965) (lf 1908965)) (node (lf 3162383) (lf 1153055657374416952) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 4764803079) (lf 4764803079)) (node (lf 25841409253391) (lf 9298023787849274884120) (lf 25841409253391) (lf 25841409253391)) (node (lf 14966907023) (lf 1130534358286712852) (lf 14966907023) (lf 14966907023)) (node (lf 69826572574767) (lf 972855590743572494) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 26939175854089) (lf 1008895936929988632) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702859460757) (lf 123158187999296) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973401685) (lf 10402529328) (lf 5973401685) (lf 5973401685)) (node (lf 139104664576181) (lf 828744800177422358) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1253401) (lf 105558753960000) (lf 1253401) (lf 1253401)) (node (lf 417835) (lf 8855355988668131672116) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 1071984265065775208) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902529086) (lf 1062950674377408560) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1368103) (lf 9371756716550672252944) (lf 1368103) (lf 1368103)) (node (lf 13758963845) (lf 127553751547912) (lf 13758963845) (lf 13758963845)) (node (lf 7986798663) (lf 130849266073608) (lf 7986798663) (lf 7986798663)) (node (lf 3227943) (lf 1062968266563715152) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205138888510980100) (lf 3195245) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1071952929991475342) (lf 9372026936926361485336) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843385361) (lf 1130538756467507222) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114718443) (lf 9076473705580984451092) (lf 17114718443) (lf 17114718443))) (node (node (lf 9731948684) (lf 13422362691) (lf 9731948684) (lf 9731948684)) (node (lf 93694038668630720082395158) (lf 139651667968076) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441666201) (lf 17181925424) (lf 119311441666201) (lf 119311441666201)) (node (lf 140204310421687) (lf 9076870023447705403414) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 48932092846101) (lf 139648916504660) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056347) (lf 9298167919530025418806) (lf 2056347) (lf 2056347)) (node (lf 140752589668572) (lf 1130537662861443182) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358904001) (lf 1108004263508508720) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 15637880999) (lf 1143993478645710864) (lf 15637880999) (lf 15637880999)) (node (lf 118210990497927) (lf 1130493675819008012) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960349040712) (lf 127550328799240) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375413) (lf 9003056061838852423768) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 1153056760509939822) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 6641602569237720039448) (lf 26941055082509) (lf 26941055082509)) (node (lf 127557845983430) (lf 698140415144149006) (lf 127557845983430) (lf 127557845983430)) (node (lf 68726792233005) (lf 738667310071709708) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552835723) (lf 3416479) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308936883) (lf 117659421818926) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254343) (lf 1098968479434702884) (lf 65426915254343) (lf 65426915254343)) (node (lf 13577312605488510992432) (lf 9076626827968315326484) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5704687637) (lf 900814488306475052) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651826838) (lf 810742496564248620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 1098987171132375110) (lf 1827019) (lf 1827019)) (node (lf 7047159865) (lf 1062939679261327396) (lf 7047159865) (lf 7047159865))) (node (node (lf 532505) (lf 8855121781696298680336) (lf 532505) (lf 532505)) (node (lf 1564735) (lf 1144037459110920276) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 675621309442588680) (lf 1925283) (lf 1925283)) (node (lf 3514795) (lf 8560262128882793775160) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763674276) (lf 8264952076524132401176) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12249124504285601153036) (lf 1130485979774369812) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127590605) (lf 1153040261258608652) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731956875) (lf 1080943082922598416) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025198314593337364) (lf 109963377180726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164759) (lf 1062940781927301158) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662515) (lf 1153055654958497812) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615582834835) (lf 963869282075697204) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719513) (lf 9298167914032467279916) (lf 106115288719513) (lf 106115288719513)) (node (lf 761941) (lf 138005219033168) (lf 761941) (lf 761941)) (node (lf 14020088513050138345532) (lf 972868784883367974) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10773348923200854310916) (lf 6715389541134645952528) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197744825) (lf 91269867290632) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676901) (lf 1107967979624251400) (lf 15906676901) (lf 15906676901)) (node (lf 3375389) (lf 1098987168514834502) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617434119) (lf 3440993) (lf 2617434119) (lf 2617434119)) (node (lf 91276186993368266130636814) (lf 8855355973274968883224) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 122059348295822) (lf 747682760361295894) (lf 122059348295822) (lf 122059348295822)) (node (lf 13503521126143666995246) (lf 828740402130911246) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 44533509398543) (lf 11544059948) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002857885867424759956) (lf 112163608428616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401625) (lf 127553751547952) (lf 5973401625) (lf 5973401625)) (node (lf 138554908754100) (lf 1153030366324899862) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 48929945346069) (lf 963880277192015939) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548459) (lf 9298167918430513791028) (lf 1548459) (lf 1548459)) (node (lf 17114587351) (lf 1130538761970434152) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953199) (lf 140749836845104) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10847144907794593103878) (lf 9297978747454954586128) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13691846788) (lf 130852286480392) (lf 13691846788) (lf 13691846788)) (node (lf 16577798375) (lf 101160438923272) (lf 16577798375) (lf 16577798375)) (node (lf 3375405) (lf 1099005860212703312) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1006739467) (lf 3342703) (lf 1006739467) (lf 1006739467)) (node (lf 26941189365777) (lf 100067101294636) (lf 26941189365777) (lf 26941189365777)) (node (lf 12396716473473078755344) (lf 90170355744804) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 140203773452463) (lf 9002749779680795328532) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187980) (lf 688195) (lf 1187980) (lf 1187980)) (node (lf 93696104730989123407757334) (lf 16912449620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311374549144) (lf 972878684984377400) (lf 119311374549144) (lf 119311374549144)) (node (lf 140204310192311) (lf 828752495148138532) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 48932092846089) (lf 1144031964036055126) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575917) (lf 8265060184905422045248) (lf 4362575917) (lf 4362575917)) (node (lf 876645) (lf 140754334629998) (lf 876645) (lf 876645)) (node (lf 141304224555201) (lf 140753058463792) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15570616484) (lf 9298239956233342550032) (lf 15570616484) (lf 15570616484)) (node (lf 1646665) (lf 891797947766325260) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 135247849717768) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522869) (lf 9076861052532334362712) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 1335429) (lf 1335429)) (node (lf 90671650296583557193433100) (lf 8264916047727113371672) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772262603) (lf 891797947900542990) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091627) (lf 972854491231944716) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112711552835717) (lf 3539325) (lf 112711552835717) (lf 112711552835717)) (node (lf 8929043885775664726162) (lf 139649654702126) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151174) (lf 140748495478820) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192107241) (lf 1062930883168305172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 83572884127876) (lf 1080958479508570156) (lf 83572884127876) (lf 83572884127876)) (node (lf 31339772813337) (lf 9371756731943835041836) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056403) (lf 140750777180230) (lf 2056403) (lf 2056403)) (node (lf 1693418338057388088) (lf 140748494864420) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 794689) (lf 98965710602256) (lf 794689) (lf 794689)) (node (lf 4228309039) (lf 9298240000213807661152) (lf 4228309039) (lf 4228309039)) (node (lf 7315726437) (lf 891794094777597960) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 8707908139066776682552) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1155205) (lf 3359063) (lf 1155205) (lf 1155205)) (node (lf 1062952877763625100) (lf 7379517368183718068248) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906611405) (lf 85222083657748) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368016167116) (lf 1153051256375050252) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11745222795) (lf 10939990040) (lf 11745222795) (lf 11745222795)) (node (lf 99517816152213) (lf 123157516910646) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 1098969578946330662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9224480056519836713138) (lf 1153011674626949142) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782161559) (lf 864791194952532022) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622745) (lf 8264961095818015064110) (lf 12416622745) (lf 12416622745)) (node (lf 15101305037) (lf 1062968269717995608) (lf 15101305037) (lf 15101305037)) (node (lf 141304224719037) (lf 140748629082150) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15369347237) (lf 8264916043329066860560) (lf 15369347237) (lf 15369347237)) (node (lf 1153027620231151800) (lf 101165472088072) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 140748494503944) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 1153040265150922822) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 1008889885857841176) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395977) (lf 891797948437413910) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194347) (lf 1107963581578215438) (lf 16175194347) (lf 16175194347))) (node (node (lf 3288473613) (lf 12080144436) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 131954818023496) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 130852286480432) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 1107967979624726550) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301641) (lf 112155823800387) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564843) (lf 8265006136212335362102) (lf 1564843) (lf 1564843)) (node (lf 6510338129) (lf 1130534364192292972) (lf 6510338129) (lf 6510338129)) (node (lf 9445881521099734106302) (lf 140750776483888) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15503581351) (lf 9298023783451228373008) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 135250333057032) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 108857020432392) (lf 16040911047) (lf 16040911047)) (node (lf 3522861) (lf 1099008059235991632) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688721) (lf 11543412780) (lf 62125695688721) (lf 62125695688721)) (node (lf 16309215443) (lf 1130512369127571492) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 891794094777827348) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 15033172035) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 138552827412566) (lf 101717107859607) (lf 101717107859607)) (node (lf 761939) (lf 1130538758749208632) (lf 761939) (lf 761939)) (node (lf 1144050111280234678) (lf 1044925280483147812) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 119309428007061) (lf 1135039055815114819) (lf 119309428007061) (lf 119309428007061)) (node (lf 499765) (lf 8855401031261475225664) (lf 499765) (lf 499765)) (node (lf 876647) (lf 76969035268104) (lf 876647) (lf 876647)) (node (lf 1157564759124213952) (lf 140753326932016) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1400875) (lf 98966247473176) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 972862741059141644) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110461640) (lf 140751984590856) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3391803) (lf 8781713156148537688168) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 1153056760107286632) (lf 155653)) (node (lf 11611234443) (lf 10201235480) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 1071941932861472780) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 1108015258624950280) (lf 16040943787) (lf 16040943787))) (node (node (lf 3020038157) (lf 3424633) (lf 3020038157) (lf 3020038157)) (node (lf 11216124835161333678096) (lf 139649520484396) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12544308438262711230546) (lf 1130522264732368932) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 62129856913457) (lf 1071938082557001748) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7748434236364146507923) (lf 17046986878) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 138554572243056) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844770111562) (lf 972886381565771846) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 7986913337) (lf 140748494602276) (lf 7986913337) (lf 7986913337))) (node (node (lf 118759605084310) (lf 6346364587667236257808) (lf 118759605084310) (lf 118759605084310)) (node (lf 12953559221) (lf 9371909871923351961676) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 78068546912264) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 140753863868464) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3490125) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307602444) (lf 7379481339386699038744) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928820162635) (lf 1062934733740933134) (lf 59928820162635) (lf 59928820162635)) (node (lf 130307900154029) (lf 1153030365653811212) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828891447050372) (lf 3473791) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412517) (lf 12080283700) (lf 64324987412517) (lf 64324987412517)) (node (lf 122610110881991) (lf 1130512369261789222) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507124990184) (lf 8707908119275567382548) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1237015) (lf 819750794189783086) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 9371846803936382615596) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 138004279394384) (lf 1810525) (lf 1810525)) (node (lf 2089211) (lf 1153051257985663012) (lf 2089211) (lf 2089211))) (node (node (lf 1351843) (lf 9664364560) (lf 1351843) (lf 1351843)) (node (lf 17114341567) (lf 137998104625160) (lf 17114341567) (lf 17114341567)) (node (lf 7852564517) (lf 1098959680723648520) (lf 7852564517) (lf 7852564517)) (node (lf 3522827) (lf 9076861034940148318264) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060967) (lf 864774696976515096) (lf 61026184060967) (lf 61026184060967)) (node (lf 13624729743) (lf 1130531059751780372) (lf 13624729743) (lf 13624729743)) (node (lf 9298240007367613317292) (lf 747675608838094862) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 26939175854093) (lf 819744752580083736) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025301) (lf 112163071557696) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 101165472088112) (lf 1777753) (lf 1777753)) (node (lf 7852564533) (lf 972859988790083606) (lf 7852564533) (lf 7852564533))) (node (node (lf 7896026202252887867526) (lf 900825483422752832) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499755) (lf 8264961099116549947444) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 140754334449752) (lf 6510338135) (lf 6510338135)) (node (lf 9335178535360133824700) (lf 1153055656166457382) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125906229502117) (lf 7084360451406527102992) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 16844980232) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 118753161773064) (lf 7986864231) (lf 7986864231)) (node (lf 3309861) (lf 9003074066341757288518) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133852209159) (lf 3228009) (lf 40133852209159) (lf 40133852209159)) (node (lf 131403384938639) (lf 9371909843336049639448) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843418129) (lf 1071941933532561430) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114734831) (lf 7969669061156398088212) (lf 17114734831) (lf 17114734831))) (node (node (lf 44533509398537) (lf 12885450816) (lf 44533509398537) (lf 44533509398537)) (node (lf 30239992635415) (lf 123158993305676) (lf 30239992635415) (lf 30239992635415)) (node (lf 103971162662587912732344344) (lf 138005219033136) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986667575) (lf 1153049058022850582) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893717) (lf 117653516222531) (lf 5972893717) (lf 5972893717)) (node (lf 2056371) (lf 1144014369366638646) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942040) (lf 1130538762238869612) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304359002337) (lf 17180524592) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8486322024707295297670) (lf 8855355968876922372112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504384708614) (lf 698139315498287116) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 1107994367903711240) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 140753863868496) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3506497) (lf 1153056760375722092) (lf 155659)) (node (lf 8633859947400709554314) (lf 138548666662936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638012103) (lf 1107970729880502284) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930637) (lf 9076473701182937939980) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 92487031301390908245950482) (lf 109962840309806) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308438262509879316) (lf 1130533259848810532) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129722499121) (lf 7969822183543728963604) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3556974613) (lf 810742495423397932) (lf 3556974613) (lf 3556974613)) (node (lf 9076653869361651925158) (lf 8264925065921484406828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 1130533262130511942) (lf 2056413) (lf 2056413)) (node (lf 7852597337) (lf 1153030367264423972) (lf 7852597337) (lf 7852597337))) (node (node (lf 172045) (lf 7379382255796850196496) (lf 172045) (lf 172045)) (node (lf 16980091061) (lf 1008923970718318676) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 1044913185854963720) (lf 1990887) (lf 1990887)) (node (lf 3416479) (lf 1071957873766563896) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 3342673) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 7084360455804573614104) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249052440094493458444) (lf 1107970730014720014) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 139104396091597) (lf 140746884251660) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9961448974183116652550) (lf 774708755769425936) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64324987297813) (lf 138550545711156) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 1130522264866586662) (lf 135804250415255) (lf 135804250415255)) (node (lf 1990771) (lf 9003074038853966594068) (lf 1990771) (lf 1990771))) (node (node (lf 10256632912558071889926) (lf 1008901984982138926) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416639157) (lf 1008900880974118956) (lf 12416639157) (lf 12416639157)) (node (lf 794717) (lf 138004682096720) (lf 794717) (lf 794717)) (node (lf 14020088513050675347548) (lf 91264834207782) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1351717) (lf 138548129792016) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 137998775795720) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 972859988789870600) (lf 15638241445) (lf 15638241445)) (node (lf 3244303) (lf 972886377069412422) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543626759) (lf 3318163) (lf 1543626759) (lf 1543626759)) (node (lf 61026049810471) (lf 7896107267041817853976) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040648847) (lf 1130538756333289492) (lf 16040648847) (lf 16040648847)) (node (lf 69826438291503) (lf 1098956382188994574) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 44531361898505) (lf 1080947480969371672) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322458773) (lf 131954281152576) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603545) (lf 16844980272) (lf 48934106603545) (lf 48934106603545)) (node (lf 139104664461493) (lf 9076626829067826954262) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1677910037) (lf 1080969471201927232) (lf 1677910037) (lf 1677910037)) (node (lf 11585104751533025017898) (lf 9298077846437966217268) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1843423) (lf 1130534363923857512) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902398014) (lf 1071957873766367280) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 30239724199943) (lf 7084369458605781860368) (lf 30239724199943) (lf 30239724199943)) (node (lf 15369576581) (lf 138004279394312) (lf 15369576581) (lf 15369576581)) (node (lf 7986798631) (lf 134148203610120) (lf 7986798631) (lf 7986798631)) (node (lf 3260711) (lf 140751984590928) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205143286557491204) (lf 3244397) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071961176664260750) (lf 9372080980121890029592) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192721) (lf 140754333909014) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773485231) (lf 1153003977911222292) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9731948684) (lf 13691543628) (lf 9731948684) (lf 9731948684)) (node (lf 93696104730989123407855654) (lf 14362001492) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622395033) (lf 1130512370469748792) (lf 123709622395033) (lf 123709622395033)) (node (lf 135805995245751) (lf 9076897045045469675542) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3825410057) (lf 139646433132611) (lf 3825410057) (lf 3825410057)) (node (lf 9224227824150015983770) (lf 9371954895824997842998) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589668568) (lf 1108016360619688046) (lf 140752589668568) (lf 140752589668568)) (node (lf 141304358772929) (lf 140751984590896) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15637880997) (lf 8855401004873196158992) (lf 15637880997) (lf 15637880997)) (node (lf 15503909063) (lf 747682759690207244) (lf 15503909063) (lf 15503909063)) (node (lf 132506789404873) (lf 129749620490248) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391797) (lf 9076843038133824847960) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 1153056760912593012) (lf 1106053)) (node (lf 59926672416805) (lf 7084324427007554584600) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 747682759824424974) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630956) (lf 7969732107153134878732) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 95117487743109) (lf 3441021) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282388627) (lf 123156980039726) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 1130537657895387172) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510795824) (lf 891794095449096212) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 99516071190675) (lf 918828892922937388) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 8264952087519248678956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 1130537660177088582) (lf 2056415) (lf 2056415)) (node (lf 1693418338862825560) (lf 1071946878650286116) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 794649) (lf 9297843639466133225488) (lf 794649) (lf 794649)) (node (lf 4362592311) (lf 1135039055815114836) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 738671705165299720) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 9002983986652628320312) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3473749) (lf 2483200005) (lf 2483200005)) (node (lf 1062944631225090188) (lf 9297969744653746339864) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124504285802504204) (lf 738675560972320788) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104127590573) (lf 9003056020057410568204) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96216999387271) (lf 1080953530431176720) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025196665124454420) (lf 112162400469046) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068487) (lf 1130533259983028262) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880275) (lf 738672805482364950) (lf 16577880275) (lf 16577880275))) (node (node (lf 118207768879251) (lf 1008905283517022260) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639129) (lf 9371954890327439704108) (lf 12416639129) (lf 12416639129)) (node (lf 8389369933) (lf 17181139024) (lf 8389369933) (lf 8389369933)) (node (lf 114852565098911132447113276) (lf 1044926379995037734) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10773348927598900822020) (lf 7084324422609508073488) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197728441) (lf 137999849668616) (lf 141300197728441) (lf 141300197728441)) (node (lf 2007269) (lf 140747554865160) (lf 2007269) (lf 2007269)) (node (lf 3391773) (lf 1107994367903793222) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764917767) (lf 3473761) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943850287122169894) (lf 9298077831044803428376) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130855441318030) (lf 1130494776001740822) (lf 130855441318030) (lf 130855441318030)) (node (lf 13503584177088541573166) (lf 972855590743834638) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1140957193) (lf 11678277678) (lf 1140957193) (lf 1140957193)) (node (lf 9002839869819446395028) (lf 13422461000) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332425) (lf 138004279394352) (lf 53332287332425) (lf 53332287332425)) (node (lf 134706416615604) (lf 972859988790345750) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1677910025) (lf 1080973869248479299) (lf 1677910025) (lf 1677910025)) (node (lf 1548443) (lf 9371954894725486215220) (lf 1548443) (lf 1548443)) (node (lf 2089183) (lf 140753058881640) (lf 2089183) (lf 2089183)) (node (lf 141304358953183) (lf 1044943972181000240) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10847144912192639614982) (lf 9371765723749927010320) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125358017413252) (lf 138004682096648) (lf 125358017413252) (lf 125358017413252)) (node (lf 15638257863) (lf 972878680487821320) (lf 15638257863) (lf 15638257863)) (node (lf 3391789) (lf 1108013059601662032) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9814001136676590682123) (lf 3375473) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 62125695688749) (lf 105564659515436) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716473473078722576) (lf 137999715532836) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16040911023) (lf 1153011674492731412) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 14362632278) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 17046683732) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008925627905540248) (lf 1062950677531951160) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 135805189939383) (lf 891802890870849572) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 101715094462613) (lf 1144031961552699459) (lf 101715094462613) (lf 101715094462613)) (node (lf 532541) (lf 1008911876090396736) (lf 532541) (lf 532541)) (node (lf 942181) (lf 1130538762775740532) (lf 942181) (lf 942181)) (node (lf 141303419248833) (lf 1071986461069115440) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 127555698213028) (lf 9372080975723843518480) (lf 127555698213028) (lf 127555698213028)) (node (lf 48933703852103) (lf 1130512367516958732) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175145189) (lf 17180524552) (lf 16175145189) (lf 16175145189)) (node (lf 3359031) (lf 9076897081329353392216) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 8855211858086892765208) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 85221681266702) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873101) (lf 1098955282677366796) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 774698310208405636) (lf 3359103) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1482805) (lf 100067638165556) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 140754334023716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419363565) (lf 1071938082557263892) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 98966248267922) (lf 1080958476085649452) (lf 98966248267922) (lf 98966248267922)) (node (lf 3825655861) (lf 8264961094718503436332) (lf 3825655861) (lf 3825655861)) (node (lf 1728667) (lf 140754334302278) (lf 1728667) (lf 1728667)) (node (lf 1693417238545760312) (lf 8707836070477622345764) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 4362280977) (lf 100065222246416) (lf 4362280977) (lf 4362280977)) (node (lf 8523341879) (lf 9372026976508780085344) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 81369229328392) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 8781695115361749106744) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 7896026202248525037592) (lf 1433647) (lf 1433647)) (node (lf 14832738445) (lf 891797948303196180) (lf 14832738445) (lf 14832738445)) (node (lf 9298240007368016167084) (lf 1153056753933271052) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745222791) (lf 10201096216) (lf 11745222791) (lf 11745222791)) (node (lf 134702322573477) (lf 131953610063926) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061571222) (lf 1130537658029604902) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 747680004737122326) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145171) (lf 900819985864613942) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526425) (lf 8855256906177794457646) (lf 12953526425) (lf 12953526425)) (node (lf 16980386013) (lf 1130533263338471512) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131228) (lf 9003074048749571244070) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12148056197) (lf 8855211853688846254096) (lf 12148056197) (lf 12148056197)) (node (lf 140750441922748) (lf 138001057775624) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449944167) (lf 91264834125832) (lf 7449944167) (lf 7449944167)) (node (lf 3522845) (lf 8707908146763358076998) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3195235) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 1080947480969510936) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843418185) (lf 85222218137622) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090799) (lf 9076861011850404134926) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5435957261) (lf 12215148598) (lf 5435957261) (lf 5435957261)) (node (lf 31339772796967) (lf 138551887888456) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385241) (lf 138004682096688) (lf 5973385241) (lf 5973385241)) (node (lf 8523800691) (lf 140747555340310) (lf 8523800691) (lf 8523800691))) (node (node (lf 48929945346057) (lf 963882476215304259) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564827) (lf 9371810780636921724982) (lf 1564827) (lf 1564827)) (node (lf 6510288977) (lf 1099008061853302892) (lf 6510288977) (lf 6510288977)) (node (lf 9445881521099733975230) (lf 127550328799280) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12282290311) (lf 9371810759746200797200) (lf 12282290311) (lf 12282290311)) (node (lf 56630687899719) (lf 138005219033096) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911015) (lf 972886377069330440) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 1108015258624950352) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7453250302387237781643) (lf 3506545) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62126769446957) (lf 117659287601196) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134419) (lf 90170356006948) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 81369229557780) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161191059) (lf 16107462768) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 139652339056726) (lf 135802102669479) (lf 135802102669479)) (node (lf 761931) (lf 140749837656120) (lf 761931) (lf 761931)) (node (lf 1112522164304265398) (lf 1062939679261065252) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101165338640532) (lf 1144046255204073539) (lf 101165338640532) (lf 101165338640532)) (node (lf 8389107765) (lf 9371909865326282195008) (lf 8389107765) (lf 8389107765)) (node (lf 843843) (lf 891789696731021320) (lf 843843) (lf 843843)) (node (lf 9482770506746634698944) (lf 1099009158747635760) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 3154485291) (lf 100065759117336) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964745) (lf 1044920335097200652) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449976939) (lf 1062977062656868360) (lf 7449976939) (lf 7449976939)) (node (lf 3473723) (lf 9076861061328427384936) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 9076870070726705397868) (lf 286725)) (node (lf 15772000427) (lf 117657945423896) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745161) (lf 1130534357749841932) (lf 57730333745161) (lf 57730333745161)) (node (lf 15772246187) (lf 140753326931976) (lf 15772246187) (lf 15772246187))) (node (node (lf 5167521805) (lf 3449251) (lf 5167521805) (lf 5167521805)) (node (lf 11216124835161333661712) (lf 98967723868206) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12544200349672429731860) (lf 1044925283906158628) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 62129856716849) (lf 1098959680723877908) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 17046683715) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 139654083887216) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827037) (lf 1044943975603830854) (lf 1827037) (lf 1827037)) (node (lf 7986815065) (lf 828752496758816804) (lf 7986815065) (lf 7986815065))) (node (node (lf 118759605084308) (lf 6641512492847125954576) (lf 118759605084308) (lf 118759605084308)) (node (lf 12953559213) (lf 8855446073854818779212) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 828740400519954440) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 140753998102576) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 130303739125925) (lf 783709903683698712) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921869) (lf 1071941932995690510) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091621) (lf 972854491232206860) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918828891648401540) (lf 3506559) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638464533) (lf 117659824472116) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 91269867634726) (lf 122610110881943) (lf 122610110881943)) (node (lf 140753663541484) (lf 9003056024455457079316) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 47832447000599) (lf 864786796906020910) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 918828887621337132) (lf 3825639449) (lf 3825639449)) (node (lf 6510321749) (lf 129752774836304) (lf 6510321749) (lf 6510321749)) (node (lf 2056435) (lf 1153055656032239652) (lf 2056435) (lf 2056435))) (node (node (lf 1368227) (lf 117657408552976) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 85221680726024) (lf 12819292335) (lf 12819292335)) (node (lf 15906709733) (lf 140747420631048) (lf 15906709733) (lf 15906709733)) (node (lf 3195149) (lf 1153051259327840312) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 1543577607) (lf 1543577607)) (node (lf 61027123601455) (lf 8265006119719660945432) (lf 61027123601455) (lf 61027123601455)) (node (lf 16040681615) (lf 1062934734143586324) (lf 16040681615) (lf 16040681615)) (node (lf 1957999) (lf 828740400520232974) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898509) (lf 918817891968114712) (lf 44531361898509) (lf 44531361898509)) (node (lf 103915996881045) (lf 12885590080) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348821) (lf 108862053597232) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852433461) (lf 1107967979624464406) (lf 7852433461) (lf 7852433461))) (node (node (lf 963870386017198214) (lf 918839882200670272) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 516147) (lf 864790090139303988) (lf 516147) (lf 516147)) (node (lf 8523620447) (lf 1062977065811017832) (lf 8523620447) (lf 8523620447)) (node (lf 2089087) (lf 101160438923312) (lf 2089087) (lf 2089087))) (node (node (lf 125905692565637) (lf 810727103401459728) (lf 125905692565637) (lf 125905692565637)) (node (lf 680003) (lf 118757658394632) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 127550328537096) (lf 7449927751) (lf 7449927751)) (node (lf 3162407) (lf 9076861042636729712710) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9739988966106397196292) (lf 3309929) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 855780147877691534) (lf 9298167903037351002136) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62128917192777) (lf 1130534358420930582) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735727) (lf 8707538824106122330132) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5436219409) (lf 13422362659) (lf 5436219409) (lf 5436219409)) (node (lf 65424633258023) (lf 131955086458956) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709622509769) (lf 17181138992) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975031351) (lf 9076861016248450646038) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31337759285257) (lf 131948912214083) (lf 31337759285257) (lf 31337759285257)) (node (lf 1400987) (lf 8265105215404137693238) (lf 1400987) (lf 1400987)) (node (lf 123709958095064) (lf 140753327054956) (lf 123709958095064) (lf 123709958095064)) (node (lf 141304359002305) (lf 1062968266563715120) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 12416508069) (lf 9298077826646756917264) (lf 12416508069) (lf 12416508069)) (node (lf 14430052551) (lf 698140415009931276) (lf 14430052551) (lf 14430052551)) (node (lf 7584161893) (lf 140750776483848) (lf 7584161893) (lf 7584161893)) (node (lf 3309873) (lf 140753998102608) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 9076897093423981297774) (lf 286739)) (node (lf 1417261) (lf 139648178307096) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 1130538755796418572) (lf 128107668906183) (lf 128107668906183)) (node (lf 68727060930605) (lf 738667307924226060) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95117487743115) (lf 3375485) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282405043) (lf 112161863598126) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262711230484) (lf 1071946881670430756) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 62129454063665) (lf 8707691946493453205524) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5704458261) (lf 819749701120606252) (lf 5704458261) (lf 5704458261)) (node (lf 9076653869361651925142) (lf 8855220876281263800364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 1071965573368102982) (lf 1810587) (lf 1810587)) (node (lf 7852597305) (lf 972867685371740196) (lf 7852597305) (lf 7852597305))) (node (node (lf 1279072875734794252) (lf 7526956208386795044880) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 16980091053) (lf 1080981565829988436) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 1098956382188716040) (lf 1892515) (lf 1892515)) (node (lf 3449251) (lf 1098979471933440056) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3375445) (lf 1409359877) (lf 1409359877)) (node (lf 130304812884109) (lf 7379508360984463310872) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124497688531386380) (lf 1130538755930636302) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139104396091565) (lf 8707836057283482812428) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1215997189231337478) (lf 774698305241579536) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 93089501971846011145191444) (lf 139650057355316) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116164807) (lf 1044926383417786406) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577896691) (lf 9076861015148939018260) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256777027746147745798) (lf 864790095440904244) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101717107974297) (lf 8265105209906579554348) (lf 101717107974297) (lf 101717107974297)) (node (lf 6241820749) (lf 134150821412944) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050675347516) (lf 1107976775717486630) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10773132750418740527108) (lf 139647641436176) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362543153) (lf 90170355646472) (lf 4362543153) (lf 4362543153)) (node (lf 16443613413) (lf 1062931982679457800) (lf 16443613413) (lf 16443613413)) (node (lf 3162391) (lf 1044943972181082182) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 2617368583) (lf 2617368583)) (node (lf 34637770711055) (lf 918817892505059352) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040845455) (lf 738675561106538518) (lf 16040845455) (lf 16040845455)) (node (lf 13503584177088541573222) (lf 1107963581577953294) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 3288473615) (lf 1134996726496591896) (lf 3288473615) (lf 3288473615)) (node (lf 6936804533563976614036) (lf 138551351017536) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288983) (lf 118757658394672) (lf 6510288983) (lf 6510288983)) (node (lf 138554908754148) (lf 891795194960723990) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13745439023113) (lf 1135012670153392192) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 963869282075836468) (lf 1564861) (lf 1564861)) (node (lf 17114603743) (lf 1099005862830047336) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544365527102) (lf 1098979471933243440) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 56628540203047) (lf 7379517363785671557136) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369609349) (lf 129752774836232) (lf 15369609349) (lf 15369609349)) (node (lf 6912794663) (lf 135247849455624) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 1062977062656868432) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205143287027277830) (lf 3162479) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1071961176664227982) (lf 95669054717996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396644407632368042000) (lf 747687708499165220) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040943791) (lf 738671705970737172) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731948684) (lf 13690830915) (lf 9731948684) (lf 9731948684)) (node (lf 93696104730989123407855638) (lf 15033172052) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866687688) (lf 101165472284728) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310323415) (lf 747687701318516772) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 5972893705) (lf 1080981565829988419) (lf 5972893705) (lf 5972893705)) (node (lf 1548349) (lf 9372026953419035902006) (lf 1548349) (lf 1548349)) (node (lf 140752589652184) (lf 1130538762373087342) (lf 140752589652184) (lf 140752589652184)) (node (lf 141304224686305) (lf 1062977062656868400) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 12349391012) (lf 8855446040869469945872) (lf 12349391012) (lf 12349391012)) (node (lf 14430036103) (lf 85221546786828) (lf 14430036103) (lf 14430036103)) (node (lf 16175145191) (lf 130849266335752) (lf 16175145191) (lf 16175145191)) (node (lf 3424565) (lf 1153049062452035672) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 1138821) (lf 1138821)) (node (lf 59926672416781) (lf 7527046284777389129752) (lf 59926672416781) (lf 59926672416781)) (node (lf 5167996939) (lf 85221681004558) (lf 5167996939) (lf 5167996939)) (node (lf 110016382146554406048989228) (lf 891789696731316236) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112709673787525) (lf 3473789) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308953267) (lf 131953073193006) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254295) (lf 1107975678689460260) (lf 65426915254295) (lf 65426915254295)) (node (lf 13577312605488242360368) (lf 9002902902068126203924) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 99516071190661) (lf 94568939421740) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515577) (lf 8855247897879028072492) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 1107994370387132486) (lf 1826971) (lf 1826971)) (node (lf 1693418338862825528) (lf 1098968476817162276) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 532497) (lf 94567664025616) (lf 532497) (lf 532497)) (node (lf 4362592303) (lf 9371954913417183887446) (lf 4362592303) (lf 4362592303)) (node (lf 1089999768121016482) (lf 81367081844744) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3383707) (lf 9076770962947600744504) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 3490133) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763674252) (lf 9371756720948718764056) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15906480331) (lf 747682760227078164) (lf 15906480331) (lf 15906480331)) (node (lf 130307497500845) (lf 9003074034455920082956) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9731956871) (lf 1134996725959720976) (lf 9731956871) (lf 9731956871)) (node (lf 93091568025198314593222676) (lf 12214501430) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116066455) (lf 1071947981182058534) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880243) (lf 738672807629848598) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615582834823) (lf 1135006073083625524) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526453) (lf 8264952088618760306734) (lf 12953526453) (lf 12953526453)) (node (lf 761933) (lf 17181925456) (lf 761933) (lf 761933)) (node (lf 141304224719085) (lf 1071947978161913894) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12148121765) (lf 7379472327789397770256) (lf 12148121765) (lf 12148121765)) (node (lf 106115624304824) (lf 10402267144) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547813) (lf 90163174998024) (lf 16443547813) (lf 16443547813)) (node (lf 3440925) (lf 140750776565830) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943850287122169870) (lf 9371864807339775852568) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130856783528078) (lf 85222217875478) (lf 130856783528078) (lf 130856783528078)) (node (lf 13503584177088541540398) (lf 1044913185855504398) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 26939175837705) (lf 11677491246) (lf 26939175837705) (lf 26939175837705)) (node (lf 9002857884217955877012) (lf 117661166649416) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288981) (lf 129752774836272) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513980596) (lf 1044917583902015510) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3825410071) (lf 1144024267454660680) (lf 3825410071) (lf 3825410071)) (node (lf 2056381) (lf 9298239976024551850036) (lf 2056381) (lf 2056381)) (node (lf 1843297) (lf 140754334580840) (lf 1843297) (lf 1843297)) (node (lf 140204310388927) (lf 1062958370958917680) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12282355879) (lf 864770298930003984) (lf 12282355879) (lf 12282355879)) (node (lf 15302459524) (lf 134150821412872) (lf 15302459524) (lf 15302459524)) (node (lf 15638257831) (lf 1062950674377408520) (lf 15638257831) (lf 15638257831)) (node (lf 3457325) (lf 140753058463824) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 35737416622097) (lf 109962706092076) (lf 35737416622097) (lf 35737416622097)) (node (lf 101553901350691461164236816) (lf 828752501791981604) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114718383) (lf 747678907372978196) (lf 17114718383) (lf 17114718383))) (node (node (lf 1543675923) (lf 14362001475) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 123159664394326) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866572952) (lf 1098979474550980664) (lf 123159866572952) (lf 123159866572952)) (node (lf 1144050111280365782) (lf 90165322580004) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 119307280507029) (lf 1135030262339436640) (lf 119307280507029) (lf 119307280507029)) (node (lf 8389140541) (lf 1080969471202066496) (lf 8389140541) (lf 8389140541)) (node (lf 827459) (lf 140754334679156) (lf 827459) (lf 827459)) (node (lf 1157564759124345056) (lf 1099008059235991600) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 15570763942) (lf 94568200896536) (lf 15570763942) (lf 15570763942)) (node (lf 57729796874311) (lf 85221547048972) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241481) (lf 1044953867785797640) (lf 15638241481) (lf 15638241481)) (node (lf 3424567) (lf 1153055659521900632) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 1204359) (lf 1204359)) (node (lf 90673421184014633310388236) (lf 9297933715856727310360) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1925323) (lf 137998239399950) (lf 1925323) (lf 1925323)) (node (lf 132507057873069) (lf 1107962482066325516) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918813498284261508) (lf 3383707) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638579237) (lf 105565196386356) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748167) (lf 91269867372582) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303419363561) (lf 1098959680724140052) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 810731505810817156) (lf 1135001675037114412) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543159) (lf 8855301941074556616748) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 118757658394704) (lf 2056395) (lf 2056395)) (node (lf 1024123) (lf 8707908128071660404772) (lf 1024123) (lf 1024123))) (node (node (lf 6510092313) (lf 105562780467216) (lf 6510092313) (lf 6510092313)) (node (lf 8523341871) (lf 9372081019704308629600) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 972858889278226440) (lf 7047258149) (lf 7047258149)) (node (lf 3260681) (lf 9003056044246666379320) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1220741) (lf 3424599) (lf 1220741) (lf 1220741)) (node (lf 26941189349415) (lf 8264961083723387158552) (lf 26941189349415) (lf 26941189349415)) (node (lf 15906480269) (lf 85222083919892) (lf 15906480269) (lf 15906480269)) (node (lf 8855504637150434525356) (lf 9076473702282449567758) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 783705509597364358) (lf 774708756306296856) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916265447589) (lf 138550679928886) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 1130538757541249062) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852679221) (lf 9076545764274534137878) (lf 7852679221) (lf 7852679221))) (node (node (lf 819738705199775878) (lf 100066497560630) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 864792845495992472) (lf 9371765740242601426990) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980353229) (lf 1071975468972752984) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131196) (lf 9076861025044543668262) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15369412773) (lf 9297933711458680799248) (lf 15369412773) (lf 15369412773)) (node (lf 140750441922744) (lf 108862053597192) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986815079) (lf 1098969576328445960) (lf 7986815079) (lf 7986815079)) (node (lf 3178789) (lf 9003056051943247773766) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 1134990677303263256) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388905489) (lf 137998776270870) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735783) (lf 675621311187435540) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 44533509398541) (lf 12214362166) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339772698647) (lf 139651399532616) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288969) (lf 134150821412912) (lf 6510288969) (lf 6510288969)) (node (lf 8523800679) (lf 9076770944255903072278) (lf 8523800679) (lf 8523800679))) (node (node (lf 48932092846103) (lf 1080976068271767619) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056383) (lf 9371846809433940754486) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517712) (lf 1130537662727225452) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099197104318) (lf 129749620490288) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15503646887) (lf 7527172381168909221904) (lf 15503646887) (lf 15503646887)) (node (lf 12027664485213765386246) (lf 17181138952) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577781959) (lf 1044943972181000200) (lf 16577781959) (lf 16577781959)) (node (lf 3457327) (lf 140753326932048) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 62125695672337) (lf 123156845821996) (lf 62125695672337) (lf 62125695672337)) (node (lf 16309182611) (lf 90168208523300) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946257) (lf 972858889278455828) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013723795) (lf 16107044931) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 131956428636256) (lf 135802102669463) (lf 135802102669463)) (node (lf 778323) (lf 140754334187576) (lf 778323) (lf 778323)) (node (lf 1144050110474928310) (lf 1071946878650023972) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 118757524684948) (lf 1144052854756982908) (lf 118757524684948) (lf 118757524684948)) (node (lf 499757) (lf 9298167925027583557696) (lf 499757) (lf 499757)) (node (lf 876579) (lf 76971182751752) (lf 876579) (lf 876579)) (node (lf 1157564758318907584) (lf 1108016358136594480) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 3154468875) (lf 105563317338136) (lf 3154468875) (lf 3154468875)) (node (lf 57729259986953) (lf 1130531059214909452) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 1099005860212703240) (lf 16040960235) (lf 16040960235)) (node (lf 3506491) (lf 1153051262549065832) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p35784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x466e3888f1689831be43368596897f12fc28884c0a3331abc2da8596a32f13dc1f384f0a32b011c098800500d9464e0aa806ca3230ba48bd518f806200b47094a4d82ba1254526518d8b9612641f14313909a1e82188c31106b20c4a8c5c04d025d462602680730025432e0d090caa2f7068c8bd5187874a40828c2c7cb230721fc3d6518189560fc28bfc019002a04fa8bec015028145ee2e1805303a945e609891778f9a0b6643887b085ab0b641a882d4a2eb15441f384b8a2e7152c2b351718a9a15aa847c5550cca1d6236cc3ab211d051e286850707521d720a1c147003e050a369c41908a5191636c85870da5190632285850c8145be29e876f0ad5022638f85350112430c309822122db225c3ebc87b0fad1f6e40887daa2d707f412b51698b7207228b3c077013945963238450a2c70e9c18551618b2a00a28afc0fb02813e362c185850cf119f67c48f8d0cfa3e2a818c2570e4240c28aec80310d1456e2d89078a2b31e1443041b3834200cc10c81b2a2af01dc05f51558aa2148a050c0770141454e39287230ef51bfe35786d48df71bec2c686fea2a33d7c7b0867d1eb9453e2d8914d887e0f628a5c1a7229317840f251478a76433a8a2c1911415450e1d19092a27f141c89f51418a9a159c89fc50b08a144de29d83d88adf066489b456d8ade141c2b6480191520d344088800a27b0bbc45187f7910e1fda520c6e50dc2290289dc5d90ea61be289cc5b507b144de0c88a08a26b19943bd4a478332291a899c197032227fa898c077013d44be0c5809ea25b06a41028028a2573ea487e806ea203012c8805129a0460cf408c512787460eda892c0b701e1448e0258031220144863cc87858f0a204c7d44ff58b9e3ea61e183e09f2f3ea4387870d1f2d3ea67d487131fe9447e28b8452a23b0f0c02b83e2a23703446c64f938e0a1c0c7c95119807e046a88bc1a70bba165a88ac1a302aa0ba4033911383aa444681b8798a21f04042518480a21b0fe487d444f889e148a4e4d10d13921b044e3510d8d861b1c4f4510b80d61f063e0888d0f351f9643f87e4a21317ac0e99107a06e2182415c84d1055441644587e0a1f743b487d806aa207437c413510187860f8487fc06b21fb204c87dc88b0f31227644e889f105d43e63808d32a1ef10141fb8bc0a1eb080c13350f3890a43c644a8833910e20ca877c5970e4e1ad429150ed8786068c3e3881303aa1b941f150eb882217ea874c03f07ad1ace35986cea1cf0e5c1d850e5912a221638c878f8f1e2212871c3770e5d4386295872ca1bf222c40950dd834206ca86dc19703222922397c71f0e5d436606a80e301c23862396c71f0e59435e02d90d0986330c45d5814d175130c60b081551861435638f837d0e5d434e2e885faa1a3018c22950cd8e4e4332867c54d0acd43363588522a1970a9c2cf803503694326101807b017d029e07d811a8147028c00b80a6a18f1c942a986f30eb9431639086e10e91430e1c086130e651d0e39283a50a9e1db43ae85d9071214f43a190bf8bfe048a21ac54f217d10be21784fd0869430629384d50abd40b629a860d205942fe392876d217b0e943af4a478322065c52343c18a7e1d0a091c7230e821d0c35785af0b2d047608e801902450efe1e0834f077d42ee01f83d28f13004c3c48786a173409c42750af896e42ba85bc3ab0ec142d62d583d0a167167c0d9475b87521d6a858c4a907e142be184909aa15b177c35782ff0df942ae14b836ca1530a3c18650a7804605020a2c0fb02891d863928760a14b06940208028a14716c421d83d0a143080c118486f911621ba613cc29184e148a84fc5b900820f5284ec88d0f81426e35786fc80fb062c03e484390e2210a84cc1a703c9425e07f813ea12b16443685093840609b2848c33d20d5423e39285550cee1d7a846c1a70bc607923d4c87f0f51422e1c483bc90db21fc43647f38d5e1b3a3cac7950fe5422629e838d210f1c8c3a1483b913e20ea842c7b510a11f5644987d4a10740a442850819076227c447484190b2210283fc78f107d41f63f788870f6d1d6e392875aa0f71b0c1be8730a0f317fc31e487990f21a5283bc7ef110e225283ac20304d141ce2e985fa8c6f080c31b81bb046541c62c186f8a0df1e4c44c48918bb21be23c6c8910c1e1e3443b869890f3227444f88748f231e4443c504d86fe4132836d027111d41ae1c383b6a0bb0dec82e502186724082834c3250761419e0d481ab06d941961018236a0c71074291506186a609a282fc723071e18e43a2503d8e3e40f23cbc7970fea0bba82ec71f0a721b0c3985041872a41023dac8930f69416e82383b0a0b306dc1c582308fdb224c3f6505785160aca82ac4cb08f21222829c479093941468158698a09f183c110504d8a72183c399504b851e080c1c5836ca0931c7c19286c307621cbc823d029100d41162408522a087065c4d0504185160bba81fc335030940f629c8730a07716d41eb50398f7e40de44587c6a06b22a41d8880f8f2a203a42dc78510b61602818d0310e9d40ce12b9031914a1f7e43d87de8fbb227c3ee502f81f600a2816c6950e6640ae43b902991262242813c89f113940961a8830ca0470cdc810c385076d407e1c58232a03b227444f8804a0370d2411047938f261eea80cc60906ce148a80bc41f08a1) (ReplayFast.packedGroup 6 0x171c7d4400f9e22130400751e78a7a433a8ecd1bd1e25475687e806ea34f012c7d450fb809646b23aac23d05b607922d0c5550ec1130626091bd0b3216842ea91e48cab15c488045a19e12130402585990b4201ac015918f087e469c1ea45a18ae24482260c5990af215c478985a11e2e13042ea840d07e243ec78786551e321d5402491d51de11d563aa87a1109a1f3c8ea91d91de147560f5870b1e0d19562ea840d07e215442fd8f13190231f435784b7095e3adc02387550f461e84401884d10e61f3c8d28ef103aa0b6c37c86551ded469635781a72332107c32d852323aa1a9a87dc491081a474425584a907ae42d47388eb71e3200ec20c8047239a053c07b84410f3214fc29d888b0c8a13dc3d7833b02620b8c78344c18ae23c2402584c10bae174c7788f19234a472c87d44c180963c4c2d08f170b32479c78791bf0f46200c40c91ad1e321abc26051bf82de01ba260c5770ae21e8c3d08803109a20643e783e3237e124424a84c11de1479e20891d107ae39c401d818d1c252176446885d0b01475e00180aca3770b1436a401180460292007cf11001e46ec0088f1923ae3c1c0f58ef1034601242e687550f4221343e791d8a3af475c78780110af71c2c78c406f80de000403840118baa169c0088ef100921d543d187a11006213443987cf081a17ec33d869b1e2a3bdc2e4857b048a194a8f2c40d0bf5004600891d71e1e169c3888f1b23b63c5a8ebc5d5081e169c8eb51e182ea05128ddcf112376003a8ebd1bd0bf5470603f80f2a3773c2402591c11e0e07ac77881a30b9e47848e381d305b6478c8e591a50ba63c6c35091bb23ad478e2e79100a3c3012c1e187d10f8e200c44588190f320f8c037806b09a6477e8e58f0ea383012c8e08f0f239601ac3d18803103243b48e08f0f0bae169c8de90eaa3bb467c31d51db8d5e1cdc36751bd8d423c6a260c6fd06123ada007cf110982003c7788049237a1d52165c2cb048a3c528dec7a1109a1f3c20685d5237947660e982cb23af3c541228ef6a37b01240d185ab0bf63bdc78d869f1e2a17248d146558cf61d1c3328f150bfa091432a475580d61cee015840d0c0f16ac1eb44b583aa07442e48f150597113472182431ded003e00881a71e260b2c007908c860f02e4078400f9e26003c78785d519021c2c3888f1b1e323c5c2d486af2276165c105841f0c110c0e22680f085970b6c0078f0f02e6069c2ea870b0e223c6c78c8f1706120c0c18385a90d5e3adc2cb804700de1e6444587af059646f409842cb8d5e320463e80f501ee39c48ea8755095e12d4291860706da0b2c39d86d08eab1abc37b8755083e41128eac7390d9d46f62ea8491081a0fc2007c5d5081e0fc425584a91d6e3c6402391cd0f361e8c3d08799111a200c426888b10ba21cc3e787af001e3bc42e5c1a30b9a0ba40ea400f8baa103c1f884a91e3212ac75b800f05c60042007c5d5081e0fc42548f1909563adc248800f002307ac783400f808e056c38281311e2e3c6c008800f0b5217ec33d869f1e2a17f42e2864f0dba1602260cf131e223c248de8f110096472c03587a1109a1f3c26082db238e3bc42eb87a3100620641e185cb1d6e463478c91d50b8e3c5478d87530d3e075c1e186790b220f7c24886f6a3ab3c448e59100a3a300fc8e445cb8096472c03587a1109a1f3c26082db238e3bc43d1880310e6473c78c85cb2201471e0d185cf03a9130602591cb00d61e8c401887310320f0c2608eb7231a3c648e890ec89831e8442687e70f46200c439879b111a21743cc888b09823c1c8db91c6a1db3fd477844c1a3aa3c642e590ed0e0a3bc478b85a91dee0ebc2eb81a71dee079411e82850cf613042fd51d58786174c8e784ad1de21bec37e81a30b9e1ab42c085fd1e2a474e3a98f1aa3a3175c0d383c303ca08f477b8f1b23a2171c78a87530df612441ef51d187860f8c24886fb0e8e1d4c78a85fd0d0219428e7c5d7034e0c2425681e50df608f43a38ef71e361d4c78a85fd0d02171c32851cd80d6472e01585ab239310441eb51138346056c16f911300dd46f67848f0f23823c1c8de91c783d63bc28decf0f237a3c228e2c69f1e35470e12181d2a383012c1e181730e161c440378f1b1e323c5c3d187a10ba61abc401884d10321f3c8df8ef123820c248d78eb6a3830f0c37e913b09223c542e383e2a37f0f0c0d185cf03aa0f8c16d84910df946f6025816f237146967848f0f00963c648d6881311161e648d251bb8ea6173c0d183c322761bec2c884910cf20f8c11e88172352074a8dcc06f236f1e8c8dac80310323fd28d9cf091e1e46c61e191af892a0f7a8d6c3c30b96124c1f1519da33a1f428bbc1a302ae0b7c096917703a946ae07b8e70a35321343e7512b8b2219e2253c05f1de2018478485cf1b720ff402c8e43008605bc064912a8947129c25185228013437c430400780be3bc40308f090b9e01647218001000e002412181d30fa2200c40c83e30922124c0a182ff1e31469e2088f0f07e615fc8d2c16f00dd15fe0708ef68af715fc2bd91a3848a074a8d0c63d233f164436744c19dee36e41f9840d08223c24787804b02e6130478a85c701c244aa8cec80310323ea2260cdb91e1e05cc0258ef7034e099472180cb00de1e8c40188191b72012c1e183df1e1e124c78c84c10d5e)) (q (ReplayFast.packedGroup 6 0x3adc1468f0f02ba12d402e8e43048607443e387cb0f9a222c43f88710f321eb43d88ef0896b00141f9800f1e2217548cd8eb7001a068c3d587b110e21f3425a428d801a01240d1800f1e2242c4057805d051a07428cdc061096e0fc2778c00d0092003c0ae87ab00ba390c065824323ae019a3d5cf11001e175400283f307e212442bdc13121d246aa057c7cb10fe1eb400680491e22003c858805d1c86032c12180ae801b3c4477881eb00190a361218e42801b00340f741e5a3ea384a006cf071b720034787857b1e1e003c788800507e631f464085d500c60fc42a8812f095e466c2d581a7234a466430e90b4801b3bdc788800f00c63c1c8588f19051a00141f98f11001e17542fd8f0700c6460475b804721623c64171873b23f60fc424881e51c86032c033879911161eac3d78131001a02b4124920483cb00141f98f11001e17547838063230242c478c83f1093e15446408c7d088a11342919209034e320463e91cd03ca098412d90b71e36158c39c86450d661dec1c2836ca39b3c6c2b187390d660c3c1d083a90ef5003e00780051e220fcc2d5886b802a0f5a3fcc88d10d51166070806688ab1064291428588aa144c22c400f9e12001400787f9050a3c3a8e2c0ad11161eaa3fccef71e2236e402591cb0eaa39c43fc85bb0bae17447788f15034609140e987c711161e6407091c382c2019a63fc04b029e03dc63f47f99b723bdc0708ef71b723c4400283f30b5607ac77885cf034617ec3aa8e712396012c0b087f8a37b4414141517982f247fa63fc2e9093245e48e347f980ce1e8442687cf03a6091490247e98346481a007c00f1e111d562d591d08c3300ec1eb45758ed2129e2a7856a801f07bc2538f0f001e012c6dc44a7800a0a161fe8db8801f3bdc7888f07001e129c78c8285051b16a490442859e223c1c6dc828502ce474473842859e2200141f985d71b72472c2fd867b034e3c1c1eb90b50076108c70980d700ce1e6c3d0888d109a21ac3d387e90fce0ebc14287550e0a19ec63f8f1b0d421a7c7898f150bfa085c30b86190506023414385750af20e0c1238241207a0034192888f051a15fe44f87f90699129e78885d7000a0fcc25683090dfa161c2fd8db9239603842538067029613ca253c7a3100621cc8e791d8801f3bdc75b8f110bae069c783800507e636e48e5815b0b5643ac33d80e100ce1e843cc884d11161f9c3d783d723a200ec709800f05b6079411e91bd241e0a0a007ceb71ce203dc7838db902b600141f98131092205f427940059e22003c002805d1c8636e40308eb700c63bc40218ef7094e3c3c0ae80cb00de1e8442687cf21da172478a91c5025d129e77b840f034617540658243239a1e8442687cf21da07442e685c905b63c6478a84a90df61bf433285870bf504be2ea91e4800f0e943b583bc800b3c4400780051b7204bc7788f090b9e129c2bf80071ded46de1c582d6800f01647218043019643b43e3888b0f3201ac8e580071e1d46ce2fe8f12a1db068c8e1457f9b723adc0aa812f1d6e3c2477885cf1b72010c8768f0f092a15fa8d7c0e100dd15fe1e183e31026222c3cc857ea1db36e48e5804300da1e8c401881921d946b635786f6a1db010c784812f21d9129e0a58f091b72001402184a700b205e409c813702ea390c7878e71019200bc03487a3100620648d684c11e323c548e986fa894f3c240978ef10b9e36e41e180431d6e129c787849507c6204c4458799029615fe2bf806e894f052c8e591b6825f07ac002cf071e12010c6dc91af025e3c3c0028ef123663adc2538f0ea36712548ef40059b72485c7848db9235e04bc787805f1d6e125402d8e431e0e05cc8d9800523161ec4438879f00dd46ce7848db9235e04bc787805f1d6e3c1c0b9804300d21e8c4018819236504be7838043025e017c77891cb02da46da097d1cb1e0e010c75b920d025e3bc2906c15b243104be7838eb702b6472c0218015003e016c72180c900d2046c09751b98b4e0f7e2ff869b0c7d04be1e180430f461e64401888b10321ebc8c68f19082204ba155c3c307bd04be73880f70bae010c15586af03ba1bf4248812ea35f3c2402191af00be01647788db91c86052c06491b8a3bf0f0c90651af9e12484c75b814b1b723c1c1e18043235e485c77885cf242a1f443e38803111620643cc83e300da12548ef51af9d6e052c6dc83c3008601bc3d18803103210448d78f0ea427484c784521980da444490a5213a4260612906c5cf241a485290bc05b1c86032c77b52139d6e052c6dc8f070086472c03687a1109a1f3c90a8ef100b6390c77b80cb00863c1c75b814b1b72472c03687a1109a1f3c90a92131de1485616f91c6a427016c07889a0801f003c6dc5211874a408a8dac057238e46d43e84a2f870e08c2155ce711e0e3c5c16a82ab145d483e10b8f12a41b46a41f1520b8a32144c25c52098e0a3c5a903c1d3050a441688287c6a40b471478a520391161eba007c57f001d480628c84b8a3d700ec8f551ff895a0bfc0a151b7a36e01b28fec41908ad47ee0ad81731d6e460478751f989221bea8fbc0f7026146062ea840f230147d62d5803b23e710341eb51f18b1e00a28f7c3c305d246348e391a9a352205a8f6c5a7007610348f5c43f07a947a621e84390a4547962d591e4a163174c20790b08983) (q (ReplayFast.packedGroup 6 0x1d2241bc71f2099204638f907a8e631c7c39843e587860f92399c71f0e651d3e390874e80eb204403a47bd90221ef23fdc8590ff520a642c8856904b216441b480390b220923d1c8030f451e2e426878a902f213440b482390f6208a40ec87b10391fbe44387ee8f4b224c3d2478391261e0a40fc893103d141644f85048feb227c3fa47fd90fe20a23d3c88d0f4d004e44580128b03217c2c04505908a14123fdc84b0a091e964238504869b1ff41a647838ff60d3203ac7a500e9004e3c180128f171e2c00950a38e6e16bc8d0508f8b2218f2260c0510981423602b91c6a0bf0ff487d504b834a45a20d9c5a3036540f6392908e9feb015c7fa43c18e460f0278dc3a320d53c6639290bc820b062408246bb8e4e1aea106c1a904191d6639287588ebb1c943ae475f8e4a1d7a0e4c1a50391182639486088e831c8c3a0473f8e461cfa39ec7230e790a6e0d5829a8e8b1c8c3a24f17870640f222cc55508b13c562ef919a9e270ea48634f1180c64232787c53f20bd3c261b0835b06193c1e2b98652847712dc8564235846a0d4c11d4ef78a16115a778c6690d493ade117836c9ce301cc0564e4380460272709c0b901dd36e62ff863a9903141c63ec50b08a529362d891ea8fff0e9c82547bb8f760d3442c87fe8fa3200c3e84a43883a110251dc2f506d9289620c844085971764165487383460914342910890e3441c2f548698b824672424c5c122b1002600485ea907f1064228483190a2204e44988308f5b0f0c3d647c78bc20bf484d47b1a19a148c3d7c10109011eae89586f683ab068c0ea46518b824482165c7530ded09de061806a83cb017c0d38309229100160028ef680e316bc8ed400d8b823ea2002c7ab1b720034038849103ca3c2400285e503e609dc75b84b70f5e001213bc005080e05748d780050f5e12440f28f0900c6001420387a3100609dc846823d10e621a42f180050e1a3c5c78d86af22761be478a87470b7a1a1432885730bd509de13b800483cb001420383c30b82012c1f1816f03c909de17e87ae80e31eac13b80051b72003420385e503e6018c3d88eb705f60b2c40187a323c239c4017816901c201c2165c2cb00091ec60318005080e05748d787a310060b2e16587af8e0e3c62165c873059502ee05d802884ef00146dc800d098a179478484130f5607cc02580050b820f0c20387af1ce205a413b47af800a101c3d78a4d1d6e017c17d81448f5f012c00285c10786101c0a5817503ca3adc3d6c49507c51eae002800d0e263c1a3d0c1a323451e1e24d8505107e221c424473b8b8643b2006c00d1e1d195e06b806a892f1abc1f0c5b52375003600285e503f207cc0068eb702f20bec1f084ab02850f8600285e503f2003475b81791b723c241f081611ce200fc05343e1809600141ff85c1078609de0f283e0801b36e40aa800d081609da165c1a7000a0bf48a486fb047a19dc3a38f150b7a1a1432b4277801a0fcc6dc8047000a17940fc81f31e120f0c2e081e5231a0f8c78c84910bc20bf437e909b0df6161c35a8f170b3a0b2c00285c1078607941f18491190231f40bd803f09e20f642a791370a4610e421b918f1e2601b4345800f8f4645742f5400d9b7200142f281f903e6003416d82771e12018c2f1908d07e2154411e849f001e39c401780f7092d15f68ae87a2892f00142548f190b7e127c2488551008e320463e80e100ce1e8c3cc8803111621cc3d7918b1c86111422685231e2a428c34291b30ca5003e6408c7d02f6003a22cc677216d09de0238005078617041ff81e5231a0f8c78c84910bc2426c37d8f170b3a09dc165ce71005e01b43d188031e3621a43a985eb0d0a3c5213bc17b09e5079600283ff1026222c3cc91ae815f1a2c2f5400d808e0034738802f01ee02bc78480630bc60fc424881310f6221c43cf8458815f003473880f7005e011c00283ff00da1e6444587af025900360bd800d1e12018c2f1817b190231f41f88551093e003e85d84f70a761152006c047000a0f0c1ff8a3b05fa0cc40eb8f19148628948c6827723a900166dc800d0092068c788800f0baa00141f980af1d6e01848cd83f10e76460478c855109623c3c2e685ab21d239c477b81690596125c0e981d1a222019a057cf11000a0fcc2d5886b1e22003c00281d1001a0ba478c80af1e1e3bdc2d5815d0092068c2ea83f307e21cec2a884af21d239c407b82cb092e019c3cd87a1111a21343c387cf03a615f42e48f15089a390c8c481e4892f3c442d5800f000a0fcc6408c7d0f550b2e00682cb001d02be0e882db001a01240d18f11001e175400283f3216212a402e86fd0df6390c2c385fb0cca3bdc0578f15048617240e941d19e223bdc2d581d0851b01848c041d1801a01240d18f11001e175400283f3190231f40e88f190b9a07543e3888b0f320a3478784971d6e01841f8873b0aa212c48748e7102d2019c3d5c0cb01ae390c70984450076148c2bdc43d07a9125e002800d034601242e681d50f9a21c43d883f3092e05742bd44b58896148a146c00d034601240e88f190b9a07543e3888b0f323c4400791cb051a018402e8eb71c86032c033814f0eaa39c2146c00d034601240e88f190b9a0754788800f23023adc0aa8f1123961f1c4458799001a012422c41d1800a0fcc788800f0baa003402481a32336) (ReplayFast.packedGroup 6 0x3d603a8e5d200e13047fe85bd0f320c4c43788671ef21a142f58573235101d603a92151f8e42dc7578f79200e13047fe8fdd0d06381407286a513c20f9c4f680f508163fca07ac0e50d0605a4037879d0ffa133c23a4075807248547e381a500ba01dc01480a9216e3abc056807f200e13047fe85bd1c0a35946b080c11fba3de4341816100de0c4c43385eb0b3201d40238ee70202466a03ad00709823ff434185bd1c0a3abc0b0806f0626219c2f585790aee15cc3ce87fd0f3221bc3cd80f500ea1e22120c1e71f4901d6329847108ea193c1238241082e156c3a68075115142de01c81a5015a48547e3900709823ff42de8e05216e397403b805d005203ec7738047248a01ac189886724963f7434185eb0b3a48f4804524b9c0a00e490a8fc7034a42dc72e805d00ee00a407d8ee7008e02b4922806b0f3a1ff42608ffd200e3f743418471084644c2922d24b1fb942de01c80ad1ef23814022900709823ff42de86850492032c035879d06261f9443382830bd6083c2ce904b059a4022056d2151f8e38146b28d61000200ac0018031005e3c8c7578fdd248a492c9268e5d200e13047fe8fdd0d0616f47028f790d4a092485b89e1015a3cfc205918303ce3fcc3ce8fa502e601ba926c5b900ee017485280fd2337466c25a524b81c63812922cfdd09823ff40158e0500623c8c0178eaf247a40242ce80c1242a3f1c80385bd0d0617ac43287fd08e211d4211909f081615747f9523d8b720b341ec80990391485601d9214a4331a147bc52159fba3814025900709823ff42de86830012038c7d48599102a1ff4891c47108460f62004c5bd001113067028f7901c213047e39215200e13047e38f79224642b479f5123a00e13047e385c71c0a07a48918f22a3a300fc81d44c19ef2401c7028fdd0d0e130402380491dce3cfc14692191fe6100c922806e89833de480384c11fba1a1c02e85d51c0a48f4757802f243a019c3cc879d206e480c3f287a11e7e492c1f991d1080612447f9828d0b563b9c07b813105b60f5c84c803b008208f471c8f2304260a0a925d0071ef2381491e8eaf005e48740338fdd0d0e4912924c1e91e45491e0f58fa4a48b1e743fe8fdd081a11c4921c423216948f67ee8e05248248f401580311e4616b48f952419c0a100c3aa8ff2a47b3de48038fdd0d0e3814035879d0ffa00fc2388423247716ac90b44b5888a12d23d0c5c90f4113067bc90071c0a39742608fa5247a40dc91d81eb1e7d48fe3fe879ca47b13047d291f51c0a3de406580450f3201ac0338e05242a3f1c90e8eaf0eaa48f47f951f59c0a00c40f68f22898338147bc80cb200e1304001802f1d5e1d547f9817323ea1e64037923d88063f728face050196092402291c4898338147bc80cb200e011491b879921be13048fa8fc689834854260523b8b9221fa91ac2a9246948e62d485faa3eb48e48fa8e38a47338147bc80cb200e0924022802d00e6486c91bce0500ce05cc0b38ff30eaa3aba91ac5a5036948ce2e39231805a0364880441b88361822917c28f061d48b61468186a45705bc7f952298076181a913c059017d4896071806aa447172402480cd04a24886035921fa222074a90ece05029e05a4773828d1fe5486e8e28798a43338140f5828d1f4a05cc7f95217881a0f52907c5c7009600b406c920f1f514856702921387f23f72907d0fd00d1483634783f70bd548261d09022a40f0ebc14352058066084c86e51ffa2b240328fdc135020947be84e88630bd547ae02b85cf0f41462634791890bd5479633d85faa2b317448ac51e18d1e3f728efc387076e0d6c11b51db90021d2a8ecc55123f9475e2a884b8a3ab1c4c7f951d38e1a40228e6c2fb239a3c428e8c3f3080a40b47fe50ad8b9e015c12290aca2bb17041fb8fa9102a437c3fe886122b9473e13285dd213147360eb8142825b03dc0a8812c8f5b01543d651cb86660eda114c2290c02468a8e3c4230c7546ee1d083b8a3671f5c1a6420b8416165a881d1031f5146ae28b852108a546a61248652a34b162c31d51a380f208328d0c3a5077946761d4836ca33710f41ec518d8a7a1cf28c5c6b5059500267d486830011462643090df1fe9440e8818470a30b1abc1655181a06e07528aec4710bd6108c8ae51778b560f528b4c5130ad542de12190b6a2bb16641ea51598d3e17ea8a4c5d3235944ee0d38028a22b144c2b3510d8b62289220ec41d00f91cee63c8c7b0a4513d62a684f4809f013c39d51098b86074a883c5db07e143ee8818474a1d746a484650b380a242ca856d0ad1fe9431e2d883d49e3f1a3c3468f1e8a23144428c8452a18b108401450c38eea0efa85ec53b0ad542de056918503a542ce7fa85cf048642b640c87d103a541ee867854d1ded413e2a686d2a09b169c2fd50418bc60fc2816c5d507e131f6867854d18f940662e6910c9f27011c88a489f8b8645da449c71f205921ce2e18872815f166c05747ab8bb21eaa044c38101112236394901891170e048274887808a1cea43fc04921d921ee02b91ee90bf0f0c8c648598e023e4a42bc1a12165213638f90c28e871d0c21a484b8a924312423c5ab21d51cd638f8734836306840d841af834206ba0dac1a10369211618c904087c70f0c1f141d38346074a3a5c7210e951d4639087508e9b1c843a647498e42)))) (q (q (ReplayFast.packedGroup 6 0x30e2218ffd048e00fc224903b201216747028e5d018600b402283d70b723c8c413879b0159209e702802d213a48d40da8fa5053a05ec08e444987e6097479f8e051cba110c7fe85c304ee1e6481b887f1ef1110e72e8e05018600b4123825d1e7e1d547f984431f8e173c1fe91008887091c2d5803f23e5091e12e8f3f1c0a397402280751aca3584757802f048e3e940b388270182019c0968ee7131a173c2e18fc71ffa01842d5840d220e112422184b10a4603b42bdc03b0af5263672e8e05008a097479f8eaf005e091c7d28167104e030487648279d5e38141238fa502ce097479f802f1cba01147ee80cd00ce1e6481b88271cba3814022825d1e7e3abc01782471f4a059c7ee80cd00ce04b477385cf0b863f1c7fe828d1fe6100c4c6412d8f32480c16f812c931b432c7fe8e051d5e00bc12e8f3f048e3e9472e804502ce3f7406680670f32437c7fa8fc7081a26349168fa51e7e3b9c18882df139d432e7028eaf005e097479f82471f4a397402281671fba0334033879921be1e6c84e840521963fd47918fc70b72010491e50ed80ce1e6481b8827a1da3de2327c2a7035d091e75782471ffa3de412e8f3f1c0a00bc72e80450196013c3e78313015b02b403542479c0a00bc12e8f3f1cba0114123921d1f8e173c7bc80cb21da1f3c189921300d5091e702802f1cba0114327824700cd193e12e8f3f1c0a07b4791802f1cba01143cc90371ef2032c876841d0b9e40247e385a900ea10348ff4605819238122bbc7cf07e60c4c035425d8c9e3ff412e9246883b1694156806705031f040da425d84ba193c7fe85771c0a39747bc80750bba0a0479186051dce056c20e829d054e047475746059c0a05b43278ffd1c0a3de41408f231cba032c12e857700ea177420e829d054e3abc07d86b11c7208d410980ed13090a0632781e91ff909763278ffd0aee39747bc80750bba052c12e8ee703d63e949248e050b56032c0228031083a0a9c91b8eaf0f321d5401f90df1fe60f5c1f9840d23623f1a12ec14b0c9e3ff42bb8e051cba3de406580750bba011402f81eb1f4a097484c81e9047a3c8c01880670f3a1f9420e829d054e3abc07d83af0502084c413441d9c0a00c4065804500ce1e6c84e9235201216a43cc90df036a15c42fd8e05008a107212ece051ef2193c7fe814b0aee397406580750bba09749248e05008a00c4033879b0f32427486f81b50ae216642fd841d881a0fcc8d4425d86020c147028f790c9e3ff40f58fa5029615dc72e80cb00ea17740228d651ac210741b6825d03d23c8c01882a900ce40243cd87992472427486f83f30c0a15c47d4840d1f8d1816702803100ea181486e9205041e468c71c441d86a60a74099864f1ffa07ac7d2805f034e16ac0f48f23054e3abc01f86b1005210741ec48279c721ac601b81208c9f01d43588fc700c6193c2bb8e051cba3de406580451aca35848f088271fe6102c82089e1088615cc0769123887a440e01d83d2904f193c702882700d647843ce87fd0f364274389870d1f4a40240f38f23201a38e47ee803b0b6a448a413ce05005600c479181e70b724912358ce051ef2397406591e1104d15de7028e5d1ef2032c022867b0aee1ac47e388279c0a01142608f230b820ffc803842322063f72358d1931c7200ec35888271fe6102c1e948278d62464c71c803b0e1a44e480446b1a32638e43278423087210f47ee88270792102c7f980751aca3584224865b0a46445c35891d2904f018c33d80751c0a35946b09041089219a4248857308e2148c7888ff3104e20b425882db24061e8c773815d2329464e327867b1ef23814016806b23261e7421187fd08e23f728c9ce05005a01ac3cd909d201a3c8c0f3909f1f4a102c8ea500d8b3e4812803c5b900820f622bcc3a1204115de03a8ffd0d3e4032260c5c107fe00c42cf800e841b181410642418b22161436a4075a00e13047fe857904823c8c03a859f0b7a15da03ad1931dce15e403a8e391c0a219c18982771cba01649158e0500ea38e42bc8867062647328f7c59f0b7a1a148f7920484ef00b402282768483401c2608ffd24320902918c0fb0582047a120c2411fe6492c18988670af201d471c900709823ff42de8e050bd616647ee8041246248547e34241a4961e6481b90071c0a090479f80490f423de2120c4c11ffa1c4c120524ba3263b9c2bc80751c72381492580432457012406a804b1e7e01bc7e3922b249b12ac2059040a49715e470280751c724736016919b81aa01aa8c9c5791c0a01d471c802d008e464c8cd8f231c0a011c2bc80751c72401c2608ffd0b7a3f7491890b71f8e166402091cd248b3e9491ec7131fe6485620583d6a39b466c7918e05200e011c3cc903703ce3de43d08f3ea3533ea47e3519b9c0a011c2bc80751c72401c2608ffd0b3e3f7485bc02d0b7a0364341800f801e01aa329c5b900820f5a327c0ad1c0915e670284c1015a3ff22b9c4a5093e148a03ac4c11ffa381403a80ad880a3f7203ad00709823ff42de8e0500ea3c8c2cf80ad1ef21a142f58867062646ba056c4c11ffa01d4791859f200e16f42b980ad0626219c2bbd2190bd515ce0a592151f8e381402380491dce3cfc0b7816d1fe63e9425591cc815b02b407ace05248a01aa03ac0ad1c0a01d472e804501ea01ac123c0cb1ef1) (ReplayFast.packedGroup 6 0xa2c18e81cd0f060bb436286bf0402073c11f885d1b821e6c03752d59586179c56c8195212228028f0c1cb25bd472e1d091ca8bcf4b3456f8ac3070e478456e877324e614f456d87410d7a179c55992d387420ef22f3d25d151a192c8df872111d6239c10786e30e96228445187f70f1e073455081ff866e0efa0e6c7ed06f60a2c18e878305620acc176871703fe00d408581cd0bce004c3df90dca3c32b0c96a853907064b3456f838725a63c6c1db90c3151a46fc1d08adb0c962acc371874b114240a4399860b23c202648ef52d395864b4c970c33115654b7626e8ad4a5a70c5c56192cd15be4b4c96e8a00a5bf02e413352dda35e4b6e19b8aa0a5b3226c81751af8a7246ba96bc6c325014b569668adf158626840c88a0125a74b4492b8adaa5a30e1c19e8f1b076e2a348df83a10c962acc371874b114240a4967d02f15a94b365618387259a432c56c52cd95860e941c381950a5a28041de83b720421d9c18b833315422b7455986c305164b2e93492c982262b52963d2091ef22aca909c8790d2a14049098876a58b0cc41db52c385160c7493452c18c96224a95fc1b705220b3a95ec5471ef14aee23c84cb0dc2122444e874ca573153c3b2856aa56f041c0be527f8a7a0e3c2a787650752421c3ae875f0c4649fa957c38b255d4ad61c79272a56714ec2b352a7812a4a9a958c203017219dc1d5826ca54b07e495281eea55f0a3c956c1b7059d49ae147926aa557175c2fd52a98c961d3a953c08f00514a962eb82030bf6169c11952a3816601f2950c1b703dd4a7e2898440a53b15b42b3854f0ef14a6e10183a703ae07bc0fb82690376434a94cc5b107ad416e82d8730a52f0acc94ac79510714a4e14592918d9249a271cc5310e3238e4398528f8c1a4a361d890470e6535966b2842aa517026407952898ed215b2943c54f0eca15a2942c793250747040c75281851649a61be9268a4e714f4939527f8bb2048a93ec13b097949ee3348268a4f3078405a8266a4ef1ef441c5275901e2222939c76f245949c63b7856ca4df1b843a6526d911e2042935d25f036e07e40f785d7247149a615987ef24cf22543985265867a0eea931c1b724be498639b8232a4bf06dc168525d870e3f7292dc6c70e3149660db8232a4af0cf486152558a12433a929c0a901e1494688a8440a49f13a4867524b8a6a1834924c3830e65491e19e8f1aa48b016c01452418c9621e291ec4e907de04e425f523788ca224a916c62f210d48ae44c88290abd43867bc86c1114240a48705225813208da90ec53110214866162864490f321e43a74c6997b205546345213903e10c28ffc77522e147d656191f3832628028f0cadb0c1a2b4a8eac60f106e474e8b6821ca39b1f7c12a4ff38e421b9c1458ff2a37f0e7c54651b187123f728d7c28b06fa1b0c408810d235341dc15951a3914240a4408519585ae464e1b08232a2430edc1ad8232a1db01fc11a50cb874a1db41de50c78a621b04398502f8d823c5a804c7191ffb1e3c4514ff390021d427eec3a307793f1e1d1826c9f4b1b9c3a64f79873a3cfe371874c9e470a2c2bf4ee786f214bc0458eaf8226063a72ec33d077d38e63c78894908321044534e058db61d326b2c8031131358e44a878f0e39273e01f90c6931b41f415b487f81162a02413c1d704cd03d61d083330775030e02280cb00cd01d602c902e8007209c07a8e05000600ac0188f230b5a0f5a001c87f00ea000c2268fc71c0a3f741fc80c3244921fe03a8003104e11347e38e051fba0fe406180f50f361e6484e90df1fea3ea479f857103d207ac7bc8f231f4a48140189235036a38e480482a71d5e00dc81d4827818603d40018e0507e610342088fc71fe6209c3cd8799213a437c7fa8fa905563cfc2b88495034e016c0f481eb1dce3de47918fa5240a00c40da8e39054e01dc01d902f1d5d209e7ee83f30186381491280f51fba10447f983f31c0a47d47d281731ef20394037444f80b203ec8524247a40a035c88540c380ea000c0618e0481eb000c03a8e0501ea030e02580c281eb000c03a80c31ffa170470283ff01ea00ac0178eaf005a38e47d482471e4638147fe83ff10321e8c22782c11ef20474702814b235d113e1238f23000601d46b28d6103ee016c03b81a5005203f4803843d0872113a07ace051ffa0ffc2e0912101e91816106836c8887016c8e7425d8b3e00c43cd8799213a40dc42b81b522120de40fe825c848f38147fe84431f8e0ffc2e08031048d112601880d722164032221c003089a01d21a6c0d500dd09762e1804922120754145839b04ae1f7c1a6424f8b86167c34785ea848f3f740719100818711347e340ad807203ca055c5910da9000e123825d1e7e381472e80451ac6030c2218ff30eaa3ff40018f23006202ac30280ac8157167c01885c3008a1e6c3cc909d206e215c0da88872212075414583790496093c2bf87d30441000e12e8f3f048e00fc2218ff30eaa3ff42e18e051cba01142dc921507ae3f1c1f98fdd1fea033440a91012306000c0554443848e397470284491ffa3f740669241088511267028e5d080e0324221c443237e3812221c25d1e7e381472e8799206e110c7fe88871ef1110e3cc90df048e00fc12e8f3f0b563f749208ff523e63f1a061c247007e110c7fe844920764024061870d1fe5)) (q (ReplayFast.packedGroup 6 0x75c0d68ab30b430a2c18e82b0856b096456183bf0eda2b640e68a77070a2a8479f8add0d8620dc44b87d7112a1fbc30783810b4217940fc81ad043a08941a5818d0569168679f8add04b22b0c1c28aa10d86073453b8837112e1e4444a878f069e183c34986990c8e157438a86db0b41499644b87d724fd3cfe0e68a7706fe3cfa821c771077d3cfe12c8ac30712073453b90430ee61dc43b38ad915b62b7c0ca8a01259a2a8419c92650e420edc904839307462acc5468f3f03fa192c45088a50f061f7c12a81cb05ba07bc0fb8f4d037e4562966c2591586410c3b98ad9032a28043b38adf0712073453b833d25994b5629384d70abd4b3639083b723960e4c1d18ab3151a3cfc14581fd1001499613a83b707462a32821c25915860e249668ad9032a28048218adf074a4992821c25915860e249668ad9032a280407a8ab320862a84968c339077d410e12c8ac307120e7414590431fba2a32821c1cd14ee07f49668ad9208609645618389078218b456d87210a8e4b3e32588010e9d4b36821853f22e1410e12c8ad320862b6456192cb8ee64a9629e9170a087410c42888a104b22b0c1c4852915aa4a9456f854709ae157c2308adb0ee23f741de91bf07423cfc55952ad8c960952952c259158646861c4876723413cfe2a38f3ea087073453b808b20860964561877315b21dc456d86110faa49fc54687b515aa096456183a3039a29dc0ca8ee714024084550529b89ae122293fc1fd04ea088293ece5d1401410e0e68a7704b22b0c8218ad904b22b0c1df833d032a2802821c7b50ee6022c29b818f077e0cf4500810f15a9096612c9042a4df184c29a8734a3e714d442646c5a18e2b5212cc2590d891afe19a81ee893b19a405c845684b3073453b837304b214ec569808b0a4a14f456e884d11321e4c0c78107112e1f5c44a878f111e20ec3098ad523e61b0493784c509d2158c56b86bf093a1c642a483af15be088436c81fd15191afe37086bf15bd49be0e68a7706e6096429d8ad30116149429e8add109a22643c9818f020e2b547738aa123e649ae19d818684b345c48f981cd14ee0dcc12c8adf0a9e1d942b38add098a13a456a8ad708f21b0429891f5a1e6431a24ec47920d2127418b812502f909661b987210732153486784c509d22b5456b84790a921b843a688a111462294454902920fe1f7c407849b07b6431c56e876f15b609f41d8831f236a14cc3d2841508a6114405480b90c8e0964546506989961b0438c48e988f2132c24e42018ede45c20e6c1cd075a47d40e69043039a080436248e789fe12222f3c54f0ec108060e6837504020c5c19a833b15664a2c550828b0bce479c26284e915aa2b5c08986c70dca22261598719101b1e5444445e795a614dc100831715ba1b0c9654201839a179c4738add24fa066c56c880d071e23a410080f2939f20cc24448e9864a49ac550420195b614f404c8ad30a6e01fc9378375040209e4546929b156623a44e78aa125920e3c0c787b70fde0acc15786bd035a1d140fc81ef0c6a4aaa474c805100e1fd43da818f020e061c0be84e9024a2b5c37282ee840349bc1ba83b11ea620144038765204e20ec3da8adf0402063c26284e9020e2b5456b817d08f215243708125093920360e688e715ba49f40cd8ad9071e179c474927f254a01fc04c92a715a614dc1a1834705122b6c9568aa105162acc099929b02fa2a340838279031e1e4c4069068a55b045495652a581e649f2951c421254549fe1a18289071e49fc559828b1542273c4038813254a017c95052a582fa061408384c509d22b5456b853308f2122435e925ea4ff005400f834305122b6c474927f026e2b7c0be9273030a2a34274864b02422b5c4e7901d109549f682181cca4e707848b1526f91d20e641ca8adf24fe2aca473c1cd06ee179c4738ad5205e226c40789cf87162b6c93589cf04f22a340db92a4a4d70c7c9358ab2939f0ec48738399072a2a3456f8ab30e4a33143ff48e7839a179c56d8aa10d860c9429c872b15aa19140898f4f24d209e41458a8d25362aca2f3c8e70bce2b72473c1cd071e49cc362c19b15b1179e0e69043039a23a40cd8ad911ce2a843628ad50d8240bc4478895204e1e3c2f38adf25121da426284e915ae1afc38c8715075e0c7c2f28f8715661aac37586f10c3f18ac30f85968d7f1b6c37281471565179e28585070a1223a41cc89cf0a922b5c27486bf0e96191c22b80b70bce0a4408a91fa8d7f141c28486db0dc61afa4e7c74d1ef21b6c3708ab315ae13a493e46c595aa40bc4479027139e13a456b86c50ad61da456f923d873241ee2a4926e8d8b150c2a786c515bd273e944856715be150c2a583990e9a1b8456b48e7839a14e41bb872b064a4174361889511321fbc3c9829d15aa19140898e91056e063c0d6807f046a18c44e746c58dc20e643a646bf897a04ec559420191d21534867850904021d3c3a585490db62b5c91e84bd026a179e95380f28403191c325907b01722a320e6d2cd15be2b0c1c385e715b2065450091cb15660e742a386e30e9a228481481cd15b60cf40e7c3bf0ee24b3c56e41cd8bce2b649668adf15860e1c0ca8a010332472c5598547041e4b4456e92d506b20d6c1d18a8d067a0efc0e69263154107361ce86e30e9a228c3c787f711421c8447588e706f6) (q (ReplayFast.packedGroup 6 0x20c03283f3081a47bc6914065923a0c4c59190410d5a287408480650f151ab60a5813b00ce011c62e464d8bc630fc28785170a421474446835506ba0d8c35281eb0b5617e48168cef059e165c15381670dda4b1c50945c586aa0d9c11b8629267e44ec995850f0a2e148428e888d00562fa45d185a321ba1efc81b85c517da01243d045c58bfa1a045f485a30056437484e88630f7e480c99a8bfd0bae07ac84c8bf117d2068400d835506c600fc2d58be5059e165c15386ad121a2c2c42d85c50c9a30343758b1aa66b16f42f583f307fe101c5f98bfb007e49348208f1117ca2f9c24882db23ef011c0a791f6a66309240628282a277301401f913aa65b043c50b513b831a3122882c2450b920124141910503a518a60c4818b214a18a41aa8367046e06241ae818b26624cdc996913b04d14cb6995818903164cb499a93391ab2091489d8cb2a6734cb499d8189031610a469582452276329a99ad32d0312062c602824522762fb2995d3352656300299ac213042e322a613cc270492090c65b4c278a42145c287851d182a0914613533186aa0d9c11b85210a1e335c9988bee8c530d541b382370a42143c3148cd717de4cfc998c44118e6086499d8429199518a60c4818b214a06240c580290c524cc42c485210a2e4cd42294629a6720d541b38237266214842878441089a06240c58629042e4cec21490a5194e340401480050b9e015c2c481b307aa1efc3c2c3f30f0918a60c4818b17ee1a3499f8be9042a00a42ca85890b1e164c48d862907a94cfe0c4818b21494cf6888806aa67706240c5891500514ce61aa8367046e4cc40c4818b196600a40d28589266a342c2e78c01034a322c10980330b124cdc48a83d5010e0fcc8808bcea66f14842878440a66b1484287933308820f52999c40d03e54cc60c4818b22754cbe2e09100a65b06240c5890900514cae10a8be8a653075c993c33503ed18a62fc81f3034a00a40e085968c3b187431485968c071ca43018522a64b151c390852d0f494c461669310a647082413653218c4e186c2cb43458d961b342cb42258b1a160c36a421f844a0d1410f531f8a8e2b4298ec199133d4c6e0eb826aa63302dc1f78284a62f15cc2295315a2220752266c479099a1222984c37304e24c22989c833091d42562d790950c794c462db81c8a61f07640f7530d866a07740f7426f8a06121a135c26f06b609aa985c0b90cd209b2426c52924562132984c1fd04414c1e3b493058cce4bea981c6f3258d4c060eb8f0904d1496e2d681c89ffb1d347fe832524b54bfe1d486fca5fb1b8447452fb87561d7a97cc83d205240ba95cc53d2571080629e8200a2e714ec8b952f78eea15b256ec53d15b94bd632381cb074609a2979c52b10214bc622180f0811307f41398088a5db1b2415952eb88fa0412973c55107de1b4a970c1d706214b761c2833907754b2613a81fd0c22022c11049cf939e2252963c13b061d49f60be810725050bae14582eaa4df01fc05480eaa4830e941db51bf874a1d9c1dd512b867a449a43cc46110f13cfe1d1902095bf0dfc77386c90f7a226c93740ab8ee61d0484385af015618fa56ec773210d2b6e2c6912a95b314d439948018e421b8c14588010e992ace35a848094ef09d49204889870a0eea362d0e51e2d129e38c8ffd0e990ad63b684a684b30e8496241cf8aaa3c620e6c25915860ad456d81cd062e073c9708a00839f073418b82b515b6096456181cf25b90ade29d9170839f073415a8adb1e7e2b7412c8ac30a560c5c1df876b15be151c15b8aa1258e228481481ce856f0c5c408831d111e2acc81383a123960d441a992ed0e9a1d248df864725c9073615a8adb039a29dc79f8add07021c7c12c8ac3111228049758ad90a560cf493e876b15be151c362888f112a226481387ef0f263de455983a1076e40841a98aa10d8606644d092e725920ada973c1ad03de075c8df80f325ce01fc977c2a3031d4bb636d86e1061e04ec56b46c5839a29dc79f8add07021b1293ec2591586222493e5077a0ee0ac2975d2571401222615a8adb04b22b0c44492e1832a4b768618ad8a5b7199421a52ada4de41bc0c750578a7615d2444c25915864b8412c8ac3056a2b6c96e81cd14ee3cfc56e838120ae4b6c95686c30516222282bc6db0dca1b8c56b8adf0aa60e943b5875c856b073453b8f3f15ba096456182b520ae4b6a966c8a3112a3de427c8732a0af0c5c30783810d861cbc44a87ef067a0cc45008ab320ae4ab60888ad4a03710c4280855e856b3cfc56e81cd14ee096456182b5076e0e8c1d083a515662b7c80d88a1205220da80dc6e325d50ad615a8adf039a29dc79f8add106e225c3eb888f0fba409c1a9834f06a2183c1c092cd15664ab418686db25d6209c13480b90c8e26843a5827f010a406a975ca8d237e4ba6325874aa55b072c0eb8a8d237e07f413a92aca5cf409c2bf874f03fa191c54692e583ae09a2966c2b515be096456181cd14ee3cfc56e8837112a1e3c3f7888f0fea0e14550838105160e74361831d0dc60ac438b82ed035a17940e581f0856b096456183bf039a29dc79f8add106e22543c787ef070a2a841c0876d15b206543618a01056a09d454692cd0bca4b8c559828b063a0acc38e8107098a061a971c353069e0d440eb82690ea60c32966c1f703f2) (ReplayFast.packedGroup 6 0x16c48528231175e47bc5e985ff0e1a2f5c5ef87370d3a18f23d6c065001606240c587130e1a1c1c85288170f5a302467b8c93089247bc02480451ad232ec61582fd239d205e6068c97089247bc02580451ada345c2268c2c8f5b062c0c490a500e2304464d844923de01243d645c580de0d342e247ad8b5e1abc0388d7119821bb62ff911687bf062408d406587be0194669800b0e0e338c38687ac87bf019466983df176e10146654629831212ac0a043df80ca334c1ef885b0c5200ac6678bef00162edc37688172335216e2cf804118e5205e3cd909d102e338c0158041007e31cc61d81b5053a0ab437f8cde902f0c4c43385bf0bd619ec3808cdf19ce1cdc1b38355214619140e182308f5b337c0388ce68ddb06240258049008e331c64f8c570956052418482fb19c61c2466246298b62002a1f2c189031645821efc0650316062401480d7834a069c0f940658312062c06b806500510f36025817300d901960328ccf01ae002c2d391c880cb2fbc0d28c730066069c06b83cd001601941f98ccb2666331c5db804b07be03643cc806a80cb169c03243df834e327c02b85cf031240dc86f87ad07c6315c248814905b642321e6c189031647c20d9c58b0c85035e00585a717de0d9c1aa8041007e08c406b84110366019603285fa836730ec5db85bb0bae17542e98c9f198e338c0248c7f18ae06cc24881ef02f245fc16d908d0f9e205c1f241b383120d741b18141029205e418640d7807e30ec5db8ccf02d2035c5db85a707e60f2c2068ccb198e483c1ef8cda81af2edc6678ccb011b100c0e640658d42339a005c62900ca335c5f780d7008231cc10c8bb7005606cc3e187c50f520c4c1e68cd3199610a406c8405011a002c03543cd8822148428784412169035e5db8ccf01ae100c66541098f82019a06bcbb7007e30ec6678169008231cc37681b280cb01943148c010056010401f932b19162f3c62380d702120f3442d8d3b10da318c4578d4710ae1efc81b890d069a019c1ff80491a164934659490d8312052c0b3917f028233d416d84ab05f6342c8468cb2915f00ac4368c63051a342c02591c290db011c0a7806690b705a41a684031a4d0f363cd909d21ba1664290850f08820f42084cbcf01ae0104645803f188e00ac1e681090f361e6484e90df21ba06bc80685a5053a351c6ae840d0822342c69d905f0daa1abc6b0410987e601bc0358169009634ec2058d0a818b0d541b18b2702264cb4588833b059d030e03980c5011901961aa8367046e01945d182170a42143c2208bc30852037c35640658312062c852810917ee0394346886d17e60194314802b26562fa42d1885b0f861f143f28313050e11345f18193018521b60848629005617140078bfd17ee0fe4025806b22021e6c2b885cf213a2fb40f4885ba65643745f445c581ca2fda007c04b0d16166c1ff85c1001d042608480d7042e0194314802b06aa0d9c11b85210a1e11042e2886d0852348c6808041000a068480687bf0f8a0c4c22680ed183a011442d80c290db1484287844101ae085c1aa8367046e1ab23d3c405089a341a376c7c506260d322e2c5210a1e110408480d7042e18a41aa8367046e1714356c0f31371171602580d70852348c020868b09820012084c0d7042e0194314802b06aa0d9c11b85210a1e0d8c2e281ad0342168c90287bf0f8a0c4c37684410d5a0f0c025824700ce0fe4697803f05ae30fc1568b110106042400946ad8a42143c22086ed0b4648143e283130f861ea43df81a10ba2035c10b802b06aa0d9c11b86ad00ce216c076844d0f4e1a7c68d485b805626e44578429010600fc0098109187d1ab60058045011a10a435647a786aa085c1b38237108e344c0d6835506c6341401f82d7187a0ab42418b128ddb168c90287c30f52035c10b802b0dda0234005824707e616a406b821706aa0d9c11b85210a1e11044dc80ed089a456469a83f91a351bb62d1802b0852490c1f9840d048e012c68046ad983a113468045c580ca06240c590a5042e0d541b382370d5a14842878441000a1a34595869f19350196032823d0c521714376878b9746037c5e146ed97a62e8c340821705061f8c84e81b30c9b01045d745c586ce0d740328269047a18a4015933f265617142d190dd0f861f9430b82830d021a34695461781ca035c5fb45c580564cac5f48c8f01ae1a0414187e30fce1e9c189803f186a1714033800b0d5a02322e2c1890296059c0a78c77189e0bec09f40658c524cfc995913b0d0217140328baf01ae185c8828c6e8c2f4cfc03285c5175e035c1aa8367046e18a489d8681265600ac32690990c2e07ac63b86ed0f3a1f9490346ed81ae00ac29085170a1e1474376806b069a012c02381730e76313c1468c828ddb035c995802b0a42145c287851d07e61bb4033804b008e1cec6279041027611040028429142d1bb60b386ec8c2f00ac5d780d703f2321c17d8c4f008e185c033814f0ddb00fc61a46178b361a042fe879b0ff2185c356c429000919362dd85e30bae31e4643804b0b360ffc00740658b461714314933f22761a042fe932b03661f0c436861708522f0c2e28629267e44ec2fe932b0d02168c0d987c310da185c21487e50f8a035c1418245194e035c0d0932b0c5200ac00d835506ce08dc2908517007e30fc2288f110c9a))))) (q (q (q (ReplayFast.packedGroup 6 0x478c65381e9030600123f0c03300ca0204123800b0f5b0fcc326473b8312062c8528628818b03142118065010200cc123800b0a420d9c0c483550a2e062c85282310f5903160c4818b018a1cec8528bae8e770d541b381ad04620314032800b010200cc12385a703121cec5d488af0d3646e43f0803f023604843f1c33b03dd1cee01985210a2e11441aa8367035a08c45d180650426002c0408033048e169c0c4818b0bfe1a6c2e891b90c7a17ec20883cb178e00a448b848317be1cdc5eb464d8b4e1cea062c00b00ca020401982470b4e03141f983f90c9a343c39dc69b21a51936290851722c903160328617010200cc12380c517e606240c5864d214a2fa2326c04b0016169c032836706aa06b4018823100d61e643ce90df0ffa193c602869b23721f847fa8bec818b1934032873b06aa0d9c0d682310c2e00cc437933b007e03143f18c3c90df0d541b381ad0462019430b8189031621bc01480f3115921be1aa8367035a08c4032802d0c2e00cc01f83cb16421f8c61e810f022601bc3e081ae8fc700b402581828e7701940408033048e002c290836706aa145c287851d267e08c439d804b005a185c2d3923300d6323c3cc869b2372437c3f1464f8d0e11c2326c64d0f32437c0328213041e002c0408033048e169c3279233267e323c34d91b90fc71f847fa8c6e8fc317440c4818b034e00a41e585fa8f5b46e4228464f842606240c590a518f119360328213010200cc123864d0096012465181e918f11936032802d0c2e01aa123cbfd1796348c683861700960fe401681890316429464381838caa091a019c0810066060c5fe818b0312069c014803f031a310a0c1c00b102e060a0e8c16d00dd060e20681cd00ca002c019835506ce062c0c490a50462074430b840d208212440d38029007e00ac0c18bf717ca100c5fd90b1051a30345f3804701ee053c4368799240604c40f582e317e1060e28b8521081a115c820818b0312069c014803f214a00ac1aa83630306001461f82130c9e347c0b4864d03d60b3c67782a71362284c05c813b1e21193e146864d98ba21b43cd909d0c9e07ac6774183881a41040c58189034e00a401f90a506aa0d8c201864d1e2207ac16787ad19063104679821302ce0a9c509813b03051eb61ae836321620a34187464d881a062c0c481a7005200fc85285a70bc602e43d68c8f0426479432647ad881a062c0c481a7005200fc85285a70bc61a1c326821319361a842fd464d937a1a841aa835d06c607ac0eb82cf077226cc4d889b5063233f20e8c18b0312069c014803f214a2e8c5e18bd30c9a1a1c1098ba906aa0d8c0f58bbb059e0a9c58b80838d422f7a019c0650312062c0418ba317862ecc06f890d17a609142e48687214a2ebc019821305061f8c3f0909d10de3c1c86e408383a2020c5f6804900ca185c0c4818b214a24343148c050b7f01ac88887a083a3020c5f68bf700ca185c3d681890316100c5fd90a5121a1d541468629180a2f945f3814f0215020e03286170f5a175400585a70312062c016808307e642940e88ca718de100c1098cab0eaa0a3461b8c53008e053c436841d0f3632ec84e9239035e0f4414e862d0c890746032861701061eb4486802d0092074469584031a7e16fc858828d00ce35b463287990b9a0ba48c0490d8f5a205c00545bf9a7e1d541468c49029e31920e8c3670316148428b835d0c8e09a42df8456821701240e887a08107019430b87ad0baa002c1b3818906aa062c852840d0462205c04180490215020e0c58189214a169c041810b994e32dc637868704262c8c3508cc0810700b4035879d0ffa1e6481b879b213a062c0c490a503461e846478213035e244c4888029007e31242fd810b0cf61e2404184711a55205e34d812e8f5b06240c590a503e51ea60c4803d058205ec08c463f86aa0d741db45c78b8e4402314c031005a2fa21a6c03d2621030e02590ff20bd0206005834d01020fcc0328189031616c4852862917462ebc5e18213006640341fb87c3177e1ea42268ba70186108c1e8462986aa0d9c0c5818901024294118834d00ca10141ff861717ee00146808213089a03b44cb434d8312062c852808100ca062c1a68ba317a62ebc5e186850426403406f87c30fca4cc41418ba7047a16fe07980be869b06240c58407080a0ffc30b8d1f17ee463c69580051a021a14109900d0f861f143f283130506091465381a7249a00a462e803f10da30fa040c0650c7e1eb430b808117f62fdc34785be810306240c590a500ca18fc30b87ad123a205c040834d0c510206032863f0c2e247440b87ad0102320a40bc5e50a42145c287851d0e7611248f78049008a011c6878ca31836316c8e782fb03f118a622491ef008a34fc2268c208103102c0e640138102004a2e2c5910c850d36806844923de1f14022804706260d340a5862918ca113460945bf921a4cfc5f4859f0062171418988670bd616f42df840b180a205c25491068b8b1714035814b008e18a45f3490d8312062c852890c923b00b4997490d97d22fcc260c04b098122be290851708a121ce02b887290b71134076463f97460194005836703120d540c590a504622ebc10991ef17a617fc31f869d17bd18fe2d88189031618fc5e1868f1646246c1e580288f5b0194005836703120d540c587ad1746) (ReplayFast.packedGroup 6 0x26d488440138066010c30b83c300262ff4657802d0b9e4882009c0330086185c58d89b52212327c5f68c5308921a3c0168c6f1166278403581f708261e643ce87a90fca30dc14180f7002526d601980430c2e1f3c189806b00de00b44da4b1b97ee329c016933d22111e9e3d38d2307fe340243dcbfd17ce2fb460683ff10f527b6005869d00662c2c02c805b018a010c30b8d1b13da00b4017862917fa2f9c5f68be507fe17048898bf10f522c4e20981cc93db185c01980c51616016c005869d1a362c4c4f691e3195d147628b835d06c6147435d87370eb92c4e2e083ff0c2e4402585c0c52355284e2ff87530d3a19e2443c88707fe27b61fc8d22910f341c2028d00818b00cc03180c503e509de2e487a103a6094460b40c58066018c0fb805d002a185c07689ed018a0fcc94c800a818b0174031804304ee2ff461180c5110d09de021806300c2017403985210a2e284c22b4073983a2fdc653827700e6090c90d4a138042002c2ff85b30bb6165c02e806100c6010c3478a13182a304c5f185c3005a01ac3cc8313206e219c8c885eb185a16743578c2a9427018403185170a1e09dc3cc9037009e314c0e681550816260c2b3833d01d109de0378277136927b61ae803300ba0d9c031826700c200840058c9f182e334c5f78c571996170c0168405244609dc66d8799062617fc2ed903710ce4644671919919be16742f5867b0cf21d4c67349b582aa2f9a4d9c5b107a126c60cc80e8923b44cc4c141838312062c0c149138312062c2c98028921b0fcc035488784ee01cc90d412d8b9a3e4a063d03921b9002e693812d018e002c600836706aa08cc078825c8fc306240c581a700c600a2127d10b21b904b666b80c71916002c600836703120d540c5823304ba03045e78031025a01744438029034e32cc12787e1089a318c3c58d58849f01240638c8b0062002c600836706aa08cc12e80c1039a01ac20683131a8e219c1274887801600ec600412d801630040c4818b1a1604b465981a700b600ec014412d801630041b380c706aa08cc096825d831600ec04e412d818e322c0608bcf00620fe48f140c78312062c85280c718c6221c66b40c799ae2f3c0638cb304ba342c09680e510f63584489890d0399244e0aa806e921b031c659825d1a1604b48568d590bb2173c0218799062640dc86f886703aa0f8c48682db0922351c84d868f0bd616746ae488784ba342c09680c7196601648598c2484bb018402e8bcf008630940668c63025a031c659800b180200e412e8d470b86444c67a8cd70486221c34787cb0f9e1f94189828300d6083c017904b0582311a12ecc63184a32cc1b3835d06c610340f68cd704ce33d4185824305be2ce2096c0c719664cfc0218bcf07f2101420187e11a16351c69d8c6300ba1d546128c47019a00bc0f6886d025a33d2063c5210a2e435c99f400b80161484287807f0882401a005cbcf005a03640638ba11916244c6a384050b3e002c6598049216e01ac224825c8017031c612807f00b6002a489c0c7184a01fc4898cb300b600ca489c9130a42143c03f844107e642d2489cbcf009200b406c806b0f32437c0e6890d881a3fd468548ad809201aa063cbcf0152148403f8517018e4344019486f807e0482063c07f018e1484287844107f210146858d470b56485c00a800a818f01cc0638045196609dc3cc91c50486335a3f0c3f9080a100c6858d47051a34ea3d3c3f90f4d091e2cd85ea81d303a412347ad8a7249223c5c15502151cee3eb880a81d3066c4d4408387f248ca040c033176e02045d3805b01d20d541b38083046e010c30b8bcf1746085c39d878b17462f3c10b85210a1e2f0c220868d08522caa3c5c69f17bd1cee5d98bb717a61ab6340873a81072edc04186ad17a61a1c5e146ad8bfe03a42e880830cf6169c0198081174e01645d5805b176601745df802106ce0d54287878b03da08c431e85fb07e621ec5ed86ad02451e2e02c8bab00b62ecc02e8bbf17760b7c3d691b48d5b1d4c05e8678810703a40198081174e01745df805b176601645d58ba3176e145c1ae83630a3a1e2c1098baf03da2eec18582df01061a6c3568bc7097612545b4408397662edc1b3835d17a609a4122808316791e2e074803301022e9c02c8bab00b62ecc02e8bbf176e185c02185170a3a1cec5e9869b0d5a2f1c25d8495016e27b2356c0e90c9a0fcc356473b848a46f43d046ad81d200cc0408ba700b22eac02d8bb300ba2efc5db887b215a2f6c5e985d30d36211a074c03301022e9c02e8bbf00b62ecc2e7805917562e8c5db861700422f2c074824517a62f0c1fb887b17b6176435685ff23322f5c2ce91888d5b2f0c5db8ba30c2e14841b383550a1e08dc5e78441042e10a435640e9974e016c5db8bcb03ee2e9c02d8bb3008601745df85cf03a61f2c3f2873b179e1f2484e900d175e16cc00a80e9041e0724160818d175103a65d3805b1766010c02e8bbf0b9e074c3e587e505061a3c5e14081806602045df8bb700c62ecc121835d01520d9c13380e88e77085c3458282810302a404040e98152185c07489988c2f185c5f780d5176d185e070878a848f4c744ec41838b1200a2062cc23048632ba040c52107b6447a032c3db115d00ce0628bc300663404025873b00ca185c5fb8081048e148428b84510fc2)) (q (ReplayFast.packedGroup 6 0x284a627c6310469146628c84ba989317a438e4c478db61d82621c41f0cd61822620c3a9187f19946134c3d839602a41294c3b822e0b3a1e0c62d078112fe1f3828487d704e41f584be986f06b416a4c018356300261ac507253d30b6394820706d90b9e17382549857183c0fe821c984f15543af424d8696093417640bb817a02ea612c4eb0309308e26281849843070c08b82d4983b1b0426e8e3898371f5c3dc4c178d9e0b4260ac6cf05a52f8e2fc8be292270e5c54a42f38bfe08ca11cc5dd034e0bcc2cb820706da08e401b891298270c7c55d420b86c20d4c1b3820a98230d841a982d0981b04540144c0985261aea594c60f1651301620f860898030a440144be58de22f9228cc51908a11486287852104ba1102105d06704160db25fec39515752fee01c916696770e5c59d4bf7836e07ca5f9d0c922ae416259dc39516752fc62c385830df92f0e5e182d697df0db483382070b2d2fb601d83d897d31ad42cb42b985720db25f3c6730b2d2f96375859697c7075c0fb4bdb840e106a5ebc7d726112f4e0db87a9059d2f3e306846520a22b663068ad8979706fc0fc4bc78c8e09525e1c36104712efe32d86610b2d2eee0db81f8976f154422b4663840608ca32ec65d0cc6165a53bc39f14ed2ece1c191d4883b00d420e487b8a9a21ea123c5c3048d13f627e826e879b0ff41e640c387fa030a5d7c52725352eae2a390e080130fdc0044ba98b82483244fc053113d209e1cf92a88b4b151441342778b4a09da5d3c3a9260521b6017886c97470e2c92f49a1873a26825d0c54d23f922be2a688ae967314ec51249b18aae26c2593c389237d2c8629e928690bf00fc90a405580aa217a58dc37720912c2e7cb87010e121c1c7ca45718b6615c21f2c5b507c92b761c48adc9427018c82049ed8082412a4e1d09f149a08c24dac1d722c526862a48fa4930f153c1d4875c895f177c25783f091671e0436c48af8a761592173d0270e960b9c2bf488786b60d3c119487b88ae142c2b2487384f2439a438c7712115209e2639052902f0e9c41347a986c20d4492c47a784d209b403b92448cab0e2c8c982d08c9b0ddc863462980b6452a2dfc5bf08ad185e31c83c08b7f455c02e84508ae300e411681c8889310dc21d852285e716bc37642f185e60d1c1784011806e004435843e5807e0f62166c4a90df50ab62d791dc80e3145c1ae875f00e21d8213bc2ad0369074e43881d2824701640a440c5867a07ba040c9b111f101ce04c863a8027004c224808080cb18c404f40138016004c03283f30c9a22bc009800b0a42145c13b803300ba01cc22b406584ee0192039c5d50b4e1a6c1f485fa80cb0f942df80c500ca00cc30b8073059a010c010800b0026169c5f9802d00d61e6481b91ab00b6328c3d08d0f0bfe1a6c2e8863b0246165a1f2c5bf018a0194019861700e60b3400580130b4e485a039c0431a021f84030805d00e50b3621180330c2e03142df800b00260d9c1ae83e5059a1f8402e826701da270c40b8c26859b00cc021861700ca0314009800b17e61934016806b0f3a1ff416643e5884600cc021861700ca0314009800b081a2fcc016806b0f321e7481b87fd059a17448d5805b00b2328c62d8d1b10e6172c68b42cd8c9e343a032c5bf00260624032802d005e09dc3148be50eaa07b45fd8bf102420b343888c0884ef002c00985bf0b4e4532032c0650caa002c00985a70bfe1a6c13b843f0c7509de2df86550016004c1f2804b018201ac3cd909d07b609dc2d3818b23c644042b887a7087e02923d3c00b0bfe083c11690dd222e31ba1f2c18b013e18e404e42778ba21a6c2ff859507ca048e13b85ff06aa143c28e875302451956019801307b607348d5805900b6012c30b806b0f32437c02591e30556314c24a8411195509de29085170caa19e2062c7a900261044665800b04ee331c3d38013199e0314019861717de00b491980c319b6338c2e88ce710e7148428b8a130cab02f422940c5801616fc13b8cc70f4e012c0c580c5087e0294897820f045a0304639806b0f36427432a90dc8f5309dc66381cd0f4f0fe466542778f520fcc3d3805d182e16fc3f08c9f0092004c005864d19b609dc12887cb230647b430b8e7117dd1ea63d3805d0f52185c07683e913411ea600991ed00151e9e009800b23da00ca2dfc015007600ca24bc113021e261a238c5b100764532009c013089300ec8a7800a87bf1a3c260428380760292062c18b005600c4639843f045a0292009c033018a2c2c02d8013110e0a0c5f68ca3196e48cc653428380662c2c02d8013018a221c14180590086185c2e183df005a00bc5f78bf317ce21ec6028be510e6444c2ce8bf1092e30221efc5c30066010c30b806b0f3240dc88483df048a440466343df8b86185c8808d0e850700cc021861719a62ff46578d4b005a16fa009c0331616016c06286170f4e004c6838bfd195e00b48f14013818a2c2c3d380330086005430b80130f9e0c4c035806f005a00bc0a583df17c9004e0628b0b13da1e9c009800b0bfe00cc02c805b0086008430b83550a1e0a0c2e091011f5200b440a85b117de2fdc43d87fd0d1e17645098123238e11c2141c0c5161627b43d38013001600cc02c805b1946316c8c88d170bb2284c68d40138066016402d8043047a02d40098d071946) (q (ReplayFast.packedGroup 6 0x162460b534d8676061c0fb828d02f94d2e4cb846314f1386e70d82191df14d261f88450a68f135c4d24f49899e2b2273fc4d715c1067e2ab8a471306067c4cf416782d237140b38e7e94b3135c52c4989863e26220b4cf491b8205a473c53458bf242d260acd6118294d0e2a2849aa6830c844e64d0188ba340281ac399206a41ea8c0d18124fd4cf61cc8b029ab3022c6ac4fa59f4a229299cc8a1199546be19983bea30346043e9508ba116447e18b83bea1172aa472e9339074a447c84591aea6732aa41df831706620cf499c533b904e41b456c5339960646bc1c483bd1fba0e4c57f8a0915762a541bd86e31996435c3638aeea35f282455d91af160142ce36190b2a5bf075c96f533785162cc299ac4991d694cc6322921b1f091ee61d287b8a65f17a40e652218b6e1b4290dd21b24422d4a90dc6c32435048e98d81228c0b008c14a8604a65b1a247b2532b85fe0cfa06dd0d91afe036c6e1531d874a470a98dc023003e02fa5f4cbe90a451bfe37f875ca6230cf459352fb8aa64bea981c33b037a07ba943c0e11c153abe1bd85331d5d49b6943926ca58f4b1c976425f8266097a84ad0951fc94bb60cb8acaa5d340d44d052d9a08e439a963ce5d0add4b168b6821e9fe71c24349488983fa3fca3dcc33711110a863dc82a1031d425e02f90968e5f183c39752a986e20aca94fc60f16354a6e90e8b2ca5230ddc399528786fa0932939d1a9054943be23e810506ca148a5cdc5df21dd2e2619e9042966307f41bc87828e5f1b0c39742a586fa1cd210ec7d50f060a9410e4b29a0f217fc8e445918b222e245998611173516462c8860d165116462c88b308c2f0e3c30b521583724852934c38f06d9497e0808522a49b06ec11a52498b6a1b5216ec5f505b9491611885ff0b6618ea921c3a90aaa485c3358760a4671b9426587189e470e6c79152218d8e2e4290dc6c116a1485e2aa859717ca19c43b05215813608c28c1d21523062d2290ac325063a2d6a909c2970619483e14582b09def141c77b520d83ae0e9c83a520788fe1aea5b3c6e316cd4816393829906d947c60118019013d04463648531022249a28f7c6470e9147b63bb925c849b0a2c12651e587ce104a8eec37d15b1476e0dc81f8a3ab06940d381f0a16f044c85b51cf8372026c11a51bf8dc646fa8e4c5830cf1471e1c392c4a38b0a54187510580fe06b445091050461470e1c383bc849b1c84371824ca37f19547c3473d8c5a1cf28ded02720f546e62fc86aaa367182c349519b914241ea8c9c6af0df131761d48c5ca323044c36382b2a31f17542cb4d1f8a7e18b468f518988f2121a8c1c31f16894606813882685430a9c15091b30435459e01b8e430d611ee61bc87b8a2cb1abc11286f8a2c3077c0fa42a38546086a8a7d2e3076d4536134833506c226d289dc6692635097e14a89b4841b097c106511f86620efa7f9c39b0c9615247f947b98f661ee42bf87d706953d2e7a790951e95221644a832711090d2e1a5829f0435444e14a836ca223223c82e510ba0ba4426836907aa20b07ec3c151018b5a08d287fc11325d9438629c81132521435e14588a111461fb43fb878f05660bbc0a98718a1a706b43058232a1a3160c36850c98b521b421dcc3a3077142de83e82b2a16714e4934509b804a006c04f5053807200dc1674b97972e2d9c5b64b978dc61b945cb50518ece1b62825c3a310e141261b9821c97cf19b45f350418bf207e281cc373044130ee29f8a24970f06f461d46fd8cd247f22c8c613170d162e2c8858b0df940ce0d481a704d13e963c886929f2f154c3b04223a2da088a33ac5b30c7919be33786750b2d3e562c5863c9f2700dc01c82d49e0f14fc3168a24841b01ec1064b8d89ba2e32738c5f90d5138e635790710d9d35c6420849a9adb11f42914bc783962f1a6b4d06d1905358616785b705a5357628184849ab30e04110916d0e69352e1908c1c9a8f14d430687349a7f1214281842a9a7714fc316874499bf14dc0438cde9a5f16cc83c4cfd99fa1cca173c39f0fba0b9a695c059027d09361cd90270fea09342bf4ce7874a339a693c5d7213130de0838c369a3f289468bc03b22cd344e1d2876b25b9343e8ab801522cd342e3b883ba9a0f192c1cf9033104d34161cf864b04ad239e3d987b7204e20cc473874e9a0317a434c4cfd89f21d3a66bccd7043533de1cd839f16d933d63c988a699e70e943b583b899df0e7c5814ce78ed630fa671c4ff1026122266fc46504f60e7c3259212997719ac65d4cdba2ae00548984cd7835a325a669c13724e50af61b082bd0465333e371871899970e6c62b44cd821e1332663c3d9200e00ec1184cc58bba19e2660c5550ebe1d743358be4997719c41a24cb787161b3431a873e996707c435083be995f187c602cc050b2d32ae3bb83be96cf1b845b34ca7851e0c2a032c0650461328e447902713410b762f7859684970b741254c9f87ce326e2a884508a33154428c4c97820e0b3a649c5d30df1323e3de92d8988f191c6234c8b88d6321e2f4869699070e7c83d42bb85760db2125c39b05c2092c8ed46558bb22b6c37c42f18fee0bc20e2c1c50ca931e62a4882698ef15441d486f318b531be371874a98cb0a4407d82ce98c70ddc3984c5d8de61d8262dc6650ec1315e37192e8849b09343a54c538aa2) (ReplayFast.packedGroup 6 0x46a359c6b326d6028415f85570ef618b47e446b3a6d610842ab877109ee13c464f84190d654dae35284210aae17e427b534b81e60282210c4210cb6198434f869d01420afc2ab8e5b01660cec8ea81f7177607e422181bd0af24d2a9aac34f061d4d2e3bd80f3014a14fc86c51979562268456850c58336238a72dc0f101412fce00e8015014910862ab82bf08421dec1c680a117e603cc72d828f065e061c8298115218a18b48cb50c5851e028407880b701e601dc2ab82bf0ef60e3486293629cb702842ab82bf08421dec0798e5b0c5a025c8cbc6a51e9316ac2fc83d69cb7028407880b701e6155c15f84210ef60e3472d8c151e924316317819f254d3d265f980a101e603c403b80a5006e49aa72dcbf3014203c405b833b26d5305608a8f4897e7155c15f84210ef60e3405080f301e201dc5f98c15051e0cbc9b1862f033e1a942f792631746081c39c90d8982b155c15f84210ef602845f980f101e601dc60a87370c5e029419d8f92982b108405080f101720afc2ab877b17e602dc07980770d4a17bc84c937297e718b429f8a250d4a396c914442181420e143b8833901e603c403b80b70842061c60b8c0c88430e1405080f306720edc1ac80f1016e01dc9048f3f0ee2155c60a8419182e108484c8bf30aa213ac2288c0d26a92fce2778bf31cb710443524c15870a02840798339076e0d6482980f1016e01dc9048f3f0ee2029421090992541108660b858d181a3052142c5470a8a2bf2050d37d057e0a1434e84211cb6155c050877a9cb7106432d8661071a14fc9a583cb08824364012819f013902862108419050a1984334869f0d3a028419c9209204207dc9bf9099190211045dd93889b23038c0688d90884310844d84d7b8a8e26ba210c77106720a1434f8421098a0afc9048199177635ea5dbcdf30192396a142cbb7084202842ab919705092ede9c789b1176e07dc0508385076e4dfc1424bb7884202842ab938d051a103c9c990c502fa045c08a84ef26d22eda9c9c33b218b1084050938d081e155c27b4bb7976e0fbc86253918a2a147c22b538f867226c29c6c69f05093a662a884ba88434df474c8187022a045c0c280a1271a108433489b1070a1dc48e58c1717564e3c2a88139218a114a9c7c18526d6017c0fb4421a6fa3a640c38115022e06140508420a71b4df474c8187022a045c0c280a10d3e1086142806113620e143b891cb182e10849b5538b80c20fc29c4c01d002a02729bcc5e30b2d1ace2d8900707b21acc9bc535380760f5272ac3b726fe07da210c02908422eda602c361052630126c5d3531caa03946c54bc397860f4a657c597040e32ba72ad3531ca94e1e2c183f0a70b0e343a2538386b20d3c168534b871a196c330853f1a7616d49a583d6833f06940cf40a19d32028434f89b126bf48249abc44303ed49661e485969d330cdc9ab4d1f8a2a147c2284c21870a449a5d5cf1103ed0af674c818d1c51028615e805b014226c419b8bab17e71a840fb4bab87160cdc1db835b24b10af605089b1057a0cdc78d42bd97e602820e1c38b0386308415e82ce833f06a411940a197560afc2ab819f0142347c3bd83852256005c9af92990d494e063058012814302843b889b09e9311f47a440a18aae0afc3bd8385033e0cec5d580a12412036c0e684df1af54d162f1861c9c5708541098e2a833f067c5d582bf0aae4d1468f877b070a482481183590746005c98d811b26be30540fb858d00b642629a2d34513661a928cfc5ef21311ace2d7919f0c85028635980a0833f0cdc0cf5379807e0b525d5c5f90d4a182c15f93790ee20cdc0fc9007087e482406d89af135a26945d5899ca6f317e435282bf0aae1dec9bc81bd26ae07e29bfc3a107463c425e1c04117854df62ab856f032a260a9bdc4cf09ae2bb215ec38b05794d2e00d90d9871a0d143a24d7b935e151c4d1934b132e21344d640db81b6436406e80e71af5411614890448b8b161c2e253798c4e18b41ec504586ca0a4c822534ba69626944ce89af134626b43098baaa6ef079425c537186b20b5a9b4c1a526e14d8e82980a4a69b025c01451fb8b12164c3214f49852247ea0d9c58303652fbe0cd8f48802f005c00a80be893b0e2c5f742bf8ed619942aa9369057e10648fe849d08a202dc059937726c64de49b6833b269a07bc0d28c0ca6f303cc9b45377a6d2199415f85f901e610fc3525375826605f29b5c187030a04540a442bfa6d203c42aa866526d21dac2ab80b701664dac9b680f306764dcc0d38c0d030e0afc0be84ef0ec204d41ac834f20a600a2606c03718194d8e9b18f10a6e74c0c3f180a4a6e3069c0f7536ba6d219942fc86a51f934dac0794fad9f5a3f241ff8de8a6df066c562519587164652900d20108a14db60cd819513fd4dae2d88beca4270ea4375921289c3138452c53698ed626c252cc4cf14b14d9e04589a2857f061c0be84ad09dd0ae615f82b8a33b1c94147919ca6cb16d43674bc3871600ec01f8bc2a6c719942aa8c7707520fc43788760a6c31ea419d8ba2a6bf17d41eb535d87e21634240535b8d821b129acc5f90d49329e02c805b194d4d5e19d819ea6ab061c0be84ab09dd4d4e06580d31bd11ace8298f930d6616bc2d486a4a6a316342c186ce982f06940d58c16a69f138426b8a048fc706dc3f14c178b2a)))) (q (q (ReplayFast.packedGroup 6 0x1c9c39285e105fa1be2123c70319c107462b7937d135102be87b8bc507fe340a02ad3b1015e091c68181a500aa15f42db80af03ce07a469293b919e102be123805503ce07a40d280af0b6e15f46768d09272a17849d040af80aa02bc2f19394815f113c305857106d6091c02a81e703d233b46848cc9015e03940e8444f848e01540f381a5089e16e42f841d190ce0c4c0e845f1a75615f6394872726f1113e123805503d21ca439381a51a1235242f1844e8ae316ec9ca444f8b66165a1b5c24700aa079c0f487290e4e06945e68bbd1782178c1b58596848f091c02a81e9179a079c5de87270e46113c38786cf17b1113e02a81e9048e2f340f38bbd06d716dc9da4247a76201540f4824719aa1ca439385b9222e35341b588150ffa349480380e50846193a1b5d3950b76469a123c055272a1784123870f0e124edc6ba424780aa4e542f081e719f233ea0a2c7270e4a15f202ac1450be2113c02a8ca50a2a06942dc850d0e52147c1b58b9b197e091c3808cbc80ab05145da85f11942113c6548247197a16741ff804b272a01040048ba901ca32e443088670bb2437c1898cbf00aa01ac0378c55005e052c9188c38859b15c407941458cae218481b85f1028a2ee4227824717b21c043868bdd17920b3416d82ff22f62eb2166c7270e4a0b344488bc123d62f5232bc5f1028a2ee422785c30e52147c1b585150a1a06942dc8657048e2f642ce87010bd62f745cd90f71789195e3478bc48ca32f142008bc88afb177c25486f6828b113c0a2857d07fe0124434457d828a40dc430844f0b8617c439387230afa1f2c9ca85b90e52147c1b585150a1a0694328859d1a2a350c5cd87071ae915f60a2903710c21f3c189844f0b8617c40d282470b724e5432880490b3616742be8ce11a2a357c20286570816293460546518ca210142f5868f27391946394851f06d614542868d031a622e6c87c41458092113c0a2840507fe013e666804f0f4234b4681844d183d15f62ce8d30828b113c2f887290a3e1c9c1b585150a1a1c8c0d285b9028a15f45cd8ce50e021f2c670457da72a0124664857d048e33822bec59d0e0233942ec8cdd00123332123c5b90e4e1c8c16186d6828b012422785c30be21e840a28d2d0d1e039412382c3058235ac625859d005e17ac2be88ac848f01243d0804f185216e42e181d505b61ca428f836b0a2a143439281a50fd235bc5cd8d111092195c0378c070ae2356c123886121be27840938c6700b21942424c79921be47e44f047e980921e8439387230e023112328c0490ae201dc6ad90a5048e03ec4338c4b062600bc0354145889e013c9ca85c3009207542f887270e46176463086510cae051442487e90e02303c61785712442302a617c7270e4648846af4c0f8b721ca439182c3036e357c605843f0c85212622785f10092212463041458092195c16d8c2f1a66303c34780e500d601bc017814b189a0b042b88003048e218486f89e10922049c6358059028931869ca85d90bb61c9c3918d190e021f2c68a4c45a44235aa3f4c68b048d1f2e1619220889f4ec42f881ed179a32c40248cd50e4e1c9469280e5277a1f2c6a6844d1a1246d48f182db005a00bc4488bff188a354c03b82e9089e31823e5c7230e4a172412287a10d0e1fa43e583ad0ffa11d42ab877b1aad4ef628f85152722114c2ed9394a1d70b6c87545f183ee4e542f88652a7771b846bc50eba1d627828c7c7290e4e463a9dcc70f1a614ede2dc87270e461b3a9dac70f17b14ece2ea81f699f31c8c380935119f14ec61f98652a75f0d5c1af87230e4a4eb61db877899271c9c3928c92a75733b43878d14a75326c497689a8a74f4db450493a583262b2a9d1ccff0e1235e29d0c7091a314e7e35e860b0e594e763418cc90bb633729cac7290e4e06942dc8596815f02bc3878d5e9c2b0e249ca49f3842a43724f3c2151c2927964f389f30c2627924f3c6110c1e279a9cdc5d10bba07ca0e9c5c303a5447681b908c8caf00b432b4b83806201aa4f0c5cf223911a623489e108b62792234c46908c62e0a9ccca53011628724efc46708da277a9cbc09904694e563b98740a72714e42af90831e2d4e3e1c4877307794e3619c902127170efc1d2877698c74394631537f870e472a9b9c27d07614dae1c4877107814d2e338855508a14c5e1929034a59f1d9c78952bb8e4207f496749cfa43a1b244e75207866a2f8a1e6c0310799097e19a825e84ef00d413b42998532481a931c3670026182c1aa8236a06700c400240ab8a7a02aa3d3d0330f4d48162a89316a033152495d4801873a20027fec38b24c5396e02b9018980b0e647fe40a188424db419b80a08d67062490240a181421dc460240a1857e155c3bd80a10d66396c05c80b7269617bc950920921314d660ca8a0ea6972eec35941c58b520712359c6b30d3a4d2c32d86610142396c05980f3050614fc9b490d8a6971acc05082bf0aae03c43bd869f26bd4806255938a9f9315449004e559f920292359c6b3180b10849b646b3870a30143508e550d654d160d393448d67301435080a10d66104c7a4ca4d01e530169ac86a51e9217541c28c04a1d306544fe4c058d4a4da42fa90e9180a194c1674f498d4a44fc9a58a2500763d228e8c2d123a20b3a9a5c0a11cb602cc1c2934b076e0d649b14fc98046) (ReplayFast.packedGroup 6 0x215a0d1c0e701be015425e85150d1e068c02e844d0d4a26f40f985e30dda02e419890988347037c25e85150346091c9c887290e4e445c2da844e83471a3c20280e5164626dc18186a481bf037c28a8055191234946a48bcd0d1a168c072803121ba1f0c3f287fd050e0eb4881842308e6155c8a940df8a2a12f428f850d0882068406f8d251a922f345ff868d0852039459589b910b61a9206fc5150342143428f8441097a01540d1851b17a22e9421480df122a16d42be81f28a371a3c20280e50a35037e34781a100aa037c28d8405089d068602a8571034232322b8c2150426300a28dc84910b626da0d1c3db00aa00145e28bf9201a013e3df9037009e32a40d3857d0b6a068a027c049009d145625e80550e521c9c39185b10c7a190c9a281f2897b01541b483570462293472543cd8d3a2ca20d1cd310e02068a123c05503e506c620281cc834734cc1b58ca882bb07ac0ae41a1842e2faa0aec2a90e520da41af872513c205742ea844d0d3e099c33c415d834201541b483570a2a0d7c28687230e4a0f34134823302ba068c5ea8d411a5a356c2f884030d1a24445f08b22834701540d881a3190a32b45e485711a7906c602a8005195234a410a82450d0206c20d1c0550d0e068c5da8bb117a2091410a81b1961e24245f041a380aa100c07281a3196a323412285c90092487c5c141a3834616ac8c741a380aa24444948215048a31c20aec0550e4a33446508ccd18ea33745dc8cd90b92012420180310bfa168c9118c1900ba40b40ae8f1519ca06c40d187030dc633844ab85a9231d068e0d181d5127a2d7c3e486dd10b906c63938723065a4324123415d80aa31d4018804919a2145428d84bd18b2324c0ae82db262a01b20d0c05506d20d7c0a2828d04d206846508ccd18ea339462c8bb90062038c09641a186ca0d7c14683150e4e31440d08ca9197231545da868701ce011c018815500ce1e6c2d5812f10be42743508c39196a09dc2fe8215036232f20d0c581034234cc6b78bdd01ce00c43c54581851a319c62f8bad01ce00c408581610b56217c61941a1834216045ea8d2d01ca00c409645818b9a014c17481d50fa21c94122892512462cfc8c786dd0b3217d42c08649167931461b2835f062a0154648800518e2326462882450d0e0ba44918b3d17c317d48c74571842a15c24f0c2a90a3e145422888ad8b5645622f8c055192208546ad43cd8d42159c3bb42a98be234741548be107f234da154c3cd1aae0aa44f083cd1aae22b439487270e4a31b46b985d10b56165c4ab84910e4e1c946304c6d8be234748568cea93c307ac66148ad879a355c2f88d1d0552015464e81eb19862f8467589e1006220643d188ad01ca34da30ac3ff039917c63948727079a355c2ea85ab0b2e006c1eb43cd839a34dc2028be085530aa467f83cd192635e438293951aed0f3667f87230e4a355c38793a31c7235da154c3cd0552347450986151aae17c49d184a91a8918561e681a7055234742d5857c85530f340d387290e4e0aa46ab85d70b56165a154ccff00aa32745f0803107fe167c8a48c6d0c2a1e6c84e82a9036945261e6830927450f3616d8cff00aa32745f0803106be1c941b28cc3061a0c2c78a8d1d211a1f243e7909d062648d41e68d771a8a0aa425681b52292167c6ab53958e4e1c8c2d486ce8553015464e8723053a0aa43228d76a6f3160c37b4f97874a3e5a956c38301164ab29a6c36106a60b3a918d23114fd1bb639187250ef10246048934c8b6716cc376517d803245f295dd21317cd4a169b78ae4a463066c53a522f832a27da602c6e118092ebe3638baea45b20cc41052218d8214c480c51f98efe185a8f5c46723c7312c41351c98a1a14542b551bb8706063a8d3c7771cb90cae1d0832aa01f151c4134f83874641d27a1d00f1e8609147c1517b98964af278cc7671e310cae195922ea17342e496a50f9873e4aea87bc811099e48aa852c6c327250b5e1c290a505ad3d7e10c82131ebd29de3088a76a1eb015400282151999392e1b48e4a89fb13f428250a586b2408267cc38519f1422e0508e5ca10b1554369505b870e432a7abc27f0d29392e02a82329c2f1ddc7ee4e1580aa0da41ab823293bf0ddc56c446988d211844ef4d8b857e30fa620c763188135d62998d6b8d8e41526b2c38f0c5e1cfa6a6c38f2459350e2f2871c9a2b1d9c8454d11a50a226267dc62f0cc52ece0fe8275176533e619591ba994b0e146524cf195b2183444b8823085d33b63bf92c6997f0cf40c34cb186ee416a3d4c7a917453296147832b05a531ae147832b07420c2a16bc2d702f60b42630c6f727753136428855e989742e42af4c459eae3bd410c8e16985f0e8c87a4c29870e001a60fc2131c5d303e2a98522980f15342914bd98a7235943d64bbd836e08d251dc6c1272527ce3db8833090d0bde7b584991d8901ae17b8a3a808b0114066840500d518560238614849f012c018824e8ff3167c2f546158062056c03641b18b461fe484e861503621cac14e86d090d3362c72580c91b891cce1c0860f0a561cca424c6a5046a2c8a3f4c5a313e51f2e22d936e8f4342142af46d7877e0edc1c487768d5b167c5d446578bfe472431d464f8a7a38522f8ccff0e26355a2b8c04901ca1ab2227cbd90e021c345ee814517910146028800c86d7)) (q (ReplayFast.packedGroup 6 0x66c47c402591760c341ba85930b12165448088cf0a72493c29d88f10d9e40bc36088990f26009432191c103560694757818f11b2041c8db402591da006c012863b11a60294309808b1c6d18ee0d481a5203e08d446c807f1d5d0c3645d8901061a153c2c4801b121623d431d84ed07ad18ee47e85930b1216542b386cf11e214ec36084cb0c7623b43068ff0922b17a47ff490f88ba0732485c7690b1e165481e92ff187d22ee0c988ba919f065c455430d919e16542c786f7034e06ac4858317064a0c341a78c1711b1242e480890511ea1b8442d88f0919f233c18f88dc919f233c4bf897312861b9442d896a919f0e64467907b11e9233e4509029120240bc47848c58dc62312465c54f260d232636d917490b714c436084cb18c5215e1458110849309441248f2c9093151c3a742e78e4207f432582e6897b17ec0f9410b82160cdc9b442df90920b7c25e8ec085bf0ba416f8f2a90933d4416f8ec68c1316541d283a10b1e1be40d386e3202a3d0c1d9869f23a9042e304810b07460e841d2839311a6236448288dd11aa07f41458379018a22ec18d88570fd6212242bc7210afd212608682b28f770ecc9b4463d8f763b9a304c60912161b1c48b46098c12042c35e864f07460e841d288f91092151c46c83790d8e24ac31e893e909324e4363896a8e6b1b0c46c463d83fa2002085c5890b2a042c39190230da218f43048723034a32546708213042a302c6af843f23f518f681185890b2a042c39186d10b26216c6708d770e6a1dd431e891b1abe1a346984735a04616242ca810b0e461b4442d891f0e4a24846bb8001121624643bb852b0a8e17e440891d5111e0cc48138f79121d042e08583890e6a0cdc1db4735821606a40d5838906da143c009860b0e8a16242ca86d48c3738740c68e868217042c30d8849077e0e142c4801b004e16540d280c522521b4439a885b10ae232473a82151d112326464821502c236ea464c1611ba11cd60d28f851e4e1cd475948498c360ef239ac2151091186e0d481ab0c360db430d83b70036008401380c5066244a409f8c311175042e0099067124a042c30dc3b526d1042e06283850216009c00d8119077e0c5c1b7833111b2186c4678857118a14e439a828b112a1fbc87f88c88c37186c15b91fa8c3704342c485950da2186c756410b834e06940f983bf062e0e141b785890b2a1b4419888cb125206542c98589034e06947048f8520163c9c7a28031021618f434d9010919724d4465891512ee25040868539051649ca494c19510ad03160d381a50189249600d80250182027406d4923835206ac1c3819f27020db248ac9350d8625da488d0c511f105c6488816502de05c46cc4911922237540b18d9e922305b40b08e8c92132424488815502c23992488c9091b3e05346d6490982ca05bc0ac8d9280cb0e1c00d81a9034a0094032819e8693225c44d87d7101e40e41a483b09187065c47148bf8a764942431d0e1129121763bf90868c13186c30489368c371b0c30d485b92161b0c48f485791861b0c46748499216043445f47f9824205f230dc6c712d1182636089308a27186c3fc875f0a0e144c84383530c111fe61a7835b210e142c304475b97ca1d6a377c6ef0ae11f460dc81ee8f9327944dc89bd0c1a26fa3d3c4d71475027e02a83691c9608c434e87a6803b007400a809e8f8715441f386d28f170a3c19782d284df09bc21646e98a5e123a36fc371262d1b7613890e68d6f14bc21946ad8d8e4062328c5a90fe5192633b91428bfb0e8c81145f186d61d722edc6c70911172637786e90b2d16ce1f38e988b03080c849826720ca16cc118457d8a9e1db41d2875c8ae3154c3ac451f8eca0e343a0451b8a9e14f43ae836b0ebd1456361832518c508ae338866b0b2d031e0188049018e0752113c22704560db2171c5d30d6e165a16fc2e305be3cba25ecec705c23af2227c51122e90f7e03b803700e90dae2ec90bf210d0b762ff85db0b2d0aa66c88bb6848f04cc09b80908347155420f866b08ad01461fb90fb00a10686884864c82bb11e40a2c531139d02be05781451622183458b41458c26183c5a540af969a2c643088b568003000405740dfa6d20b72000c723055200041ab835f0e4a037c2fa93ac81bf0154394872726d2165c2eb81ee815f000402a81f8809f2af43078abe805748bc53f400d866e1912000c1cd02ba000466a800102ba0034666840119a10036006814519ca00ac393872326c900ae3808ce0801f194420284071a41003666a8ccd07ee3322000c4bd02ba0aa402a804f01be068400080051e3e32246468bb118f60394025800f00564572000c0550e4a068c0578b2503e6091c4318861213a437c42b8001006200345e04247848e34a4681868b049f17043fc42478d1e1ab43fc86df06d634620d1cd251a922f3468480e50b460fe412741a1897a1ca439185b10c7a1a7468f40df897a0154394872301be16c4526863d0cf61a740d08005176231ec5f58083192106861098bff17f22e945fa80e50981037e02a80df048e03940d08c8d1a920f7c68641a1848e03940d0803b00aa08543468c8918f6012c8ae404f82ba0aa402a8515009e091c0d18c89042a3522123c055176208545e841a38552057428a804f0362037e87a8d28809f0f6c02a80df034600145e28031009e) (q (ReplayFast.packedGroup 6 0x241c47b8973099623ca4bfc4e7119e15b44bcc53d0ef110ce2a78977127e0f1c1e292b9120623cc29889110c9a1b042628895112e4acc419882311de1234306818d086523460c988d092ef25dc49f88ff11e625e447b84cb1222064c48188bd09da2c824bcc4e7251125de47f890712ee240c2a6893f11e6244426284cb0ada159c47b850b07ce327c34f841292ef24fc1cc853d119e49c447b84c512d125ce1cc8969878e0f0c4b4496b8dc235c483d49698dc241ec2a48d7092af0a3c1978ba6929f1e948cd49498a1216ca49fc93f120614e447283c711e61b0481784fb112a131426e8833117a12340838113030e0ce446d49438eea470a4a0d0c711e524fe96588e492770f9c9058c9e925f327c3a9917489f70f1c360853109f524863068bd892230f1c482c6c10a6243cc32648fd8eda15b247ac6c10a62121227dc48510662254817448b891613ec24748ed8aaa316a471c1bb0bea07e246ec3a72601236602e902c91a714f43a248c19c56248245dc7cb039922de1b9937290c714ac8d192bc907f0e844da92e103ae0d8436d91ef04d11d6e2a38af48e87199431786a68b130e941c4853f0b111cf61d590748dfb21d443b9027205233f20f0c54d107d006e00d81e084cf006c1334589803616222f8c01b0be11ab600d86ac8da3006c36843df80360f7a37cc01b0eb5091e00d824685bb006c16e422b803608aa2e4c01b0b910dae00d836a861b006c18640918036024235fc01b257501d600d80748cdf006c8c7465d803623b230fc01b21b1187600d92588b97006c5f44597803630322cac01b1735163e00d88b68767006c921435f803619ba1a2c01b17cd084600d8cba8353006c5df41a780361bf205dc01b0175069600d8be4827f006c30f412d8036197208cc01b2641042e00d861c818b006c1a2409f80364a9a040c01b233101ce00d874280cb006c2cb4029803600a2029c0530b95009e29f873c804b0e7c81840218bf207ca00dc0250036027c08588e2803706a40d2801b0102042c49f8387046610fc84d401b804a069c0d2801b129e22ec35f81ef067624ec18b892f0516218a00dc1a7035206940858387046601cc659810b070e01cc10888c11852069410780c50182163c0d3801b0042009c2ca8331066e1be409f8119076601947c38f051e623a247648dd1006a04b2108c1a5021606a41c38233034e0d7c1de86a103e500961d68025075a1afc04f8375075a163c0d38595034a234c48888dd117614f418f81ef0676236495c924f120a1be447a86e30a9240d4400827d042223f43b78f288d7f069c0d286bf117524fe0d481a5145e042a3afc1fd1a090d761ae85170ebd00960128910927b0e048f9861323a524e6295922b243924de1c5919c926b0c941bb8b1b21aa0d1c8d44931864a32c2496c1bb0cc524ae35485ff0d5524a6182830106d9249e39b82ac924b0a5497543ff892247da127c3ff049d248e29586c321ca20422c0c3330df50bd617d82f50209099e0c492a724c507861d3820304ce0784391838f0b024a9c0c491128b030e3c39183a70406498c855858092433d7c70c422780aa089a48fc5372559246e0898d7491570e9c96f451384ea22aa171c7630a2506ae0d582e284170d6c10546258c4a2f6a485c05518e908761bc821c85430dfc1504251863a435a125c251049502ae1c480aa8c0b0624302488986f222220e1c117038524064d98bc291db2efc65748d586c64112397c3790e5d22e613e929e916f0ea490b48b5870643fa1a5c343069522ae1c08c2a838b169c0e242b980aa0ae23ddc19925d91cd619d8b868dfb0ea4660420b86d2082a368c5530b921d7235dc3a110e11ab62a985f187120e942c44593852e1aea2c4c7670be23c6228dc5510df912f63b183c0861b1d9428d419f871e18e4912406591a6019404fc30d0979019603288d3034e06a42c9809f069e0e1c93d8588813f027c0cf8910813f006c01388d51fba0e8c04f88ec8b27019446986ad00e602042c988d48d5b069c0d4834f070e162413380b901011626493819b004a24b2186c38f1215035e04c8c4e80cb234c06b80650d5a02060cf808081af019445d891101ae4ad40cfc02511c5035e06b84bd00e5035e1b7838f07160094186894f20ba22549b487ef062e0cd449d828b21fe2522032c387033e01942c486a101ad16261c3819f00ca18bc3058013116e0ef41d0858911b91826274856c8b1307fc48085890b2a1b4448287350c1101961c3819f0c16004c45b87bb00e601943d6888f204e22d412c88aa916b09ec47e48ab916a22ac45c48b7835206ac39283a506d9019603288b704f625e248cc72324d1164e0d3801b035206944768387185e3854118843f226101ce2c98589035206941188073033d23e627690ce897b1eec48888bb0a7a433c2c78589034e069427684bc918b441c36948bb9176238a458c4ed0ad91eee45887bb0e462306491810a91630e241de83a523620e842c9858f0cf223f448283930b2a39740ff83bf0df20c5c458819511f2235446e88d90c9e315c371837b0d7a435a458c8c1118a192c80948ab999622c2356c6ad1155245e18c828b2551242e317819e91e30e3c67d48ed8746248a356c6ad033223e2227c3e7089d233e27390ce9187443c29146ada54a1dcc461463b82261ab2186c92f004a) (ReplayFast.packedGroup 6 0x25443b9894492cf4d3493082d492cb06dc82c82350e6e30424b1c4e1171a298a4b0c4db0d8e1c724afc01f07e11ebe312806485471f541b8839703fa0a8c59846b58d6a1eba311c6350c46019247dc38f065a0a3c5d18c2d0d9a1b2c2c74435920e269c4a2895f24ae269c21a88fb15f209fc53e495f832e2b224aecb7d0dc62d624adc3a725c923ee4838951070e44ac4a28435120e25444d3925711f525665cc86e316d1255667a874c92971da433291710d523bdc89f85f911b123ee549827b15f110d621a8afa85e30bc4451443592a210d41d18907134e23ec810894b1e2e29f45538aed113202143c98eae9263161c84748fb92a210d49238906886b25144a884350a7647fc21a8951128a241c47989a70a7623e4498902b11f5254e14590e0924313b49594435928a241c4a884350eea254c490838701ea1bec4758f86924324844d34953886a251496d8950886b25444a289a7086a2be44a9846515c510d621a864707062b8c91b8af892a70e0c57e8a9325822b8a4a8cac9032e269a4a6c31f10e5252e36186c1169d251e2fa9328928b24ec57b4941906e222e8b6888a927706644d349338ed64c12498d02f15d923ae4758afc92432a4c571808914f9244604e88f6918b1c9c8554789918a2e821e1c3c30f11241e47a8a069207390c0a048ff8bd21c6a47dca9315f22bf456b827b0c96322a47bd299167123d60c889a691e71db415b48ef8ed230fa10ed0290e3e087487148eb8dc62ae2472c4dd0d82358c81748df8d8624c246dc08b1c79235e29a8c6291a320dc82388b6919b1b2429892c2917b431c32ed06d257917b66b2862f196e1b2c0d4865d0bda1a8a3fdc76d0db1156636d832a89930ddc13c8892891b1d8c6a643c787521bcc32743c58b6a0f421e1c48d078614b41e383c5120e1c842a387fb113223ac1e18195117a066c472848d120e0f1c1e2932511424af446f833307420e241dd91270ee2235c80788fe891b0f0c0ca819b11ca22f41d288cd0a8a23dc26489030ece4b3c96e88f311be123446d44c98786066c47288cd0ab20e940ca88bd204213223c6c78d106d233646683c30a5a0f1c1e287fb11322344475c90307062502468c3c30336468447248cd8786066c4728195117a1c7c9888902918f19ac368482f80fe182c5124821811649fa32cc47b18111236299837b05161b1c18e8113252e1232171c65905c50f0e1e188fa891b0f1c089848c90370f9c20c8c9a8c9f1554327436b8ea60daa3dcc74d0e9e1b6c323893a8f0f07f401244c991b61324479464f8eba1d8433287808be302a43e14589a3e609c496c44fb8aaa17c2264c53112a910ce3708786885715542c443c391e6233421984c912a6136c26488cd118e0f0c4ba807312e223cc299881b09f60f1c1e282b719ce25744b7860d085620843dc88331266044c24344c988661324475450589e615b2264c8f309920f0c27d88c7120e01cc48188f5106a339c40e892111fd0f0e21981cd0a0a23cc29984c9078514164798533119a10cc4a987211036231c1e383c509b624444b8853d0c9e1af4242882f0a0a150c2b5481b918e23cc46684330ee6206c4a28952903713ec40d88f30a66251a40dc8c70eda1dcc47988cd086625d44ac898111a21324817881b124113ee46388f309f614c44778773120523be27d852522e113ee46388f3119a10cc47787730eda252c4ba89591302132427d494b919a23dc479894789960f0a477c43311d645c447988cd0a7a23bc4a2c91112e123be2b684c5078614ec477845d120e231c67388fe903740a440d4787864e1c621e1c721078e0f0c1e285490dc21e1a466c8f3119a13144a289470a9614f42b54947919a231c3b984c5128b13ec481442d885a48b42434921878626d247ac3c711e9231e46388e491a31dd43b6897c919b233449092f7259625ec219856d0eea259c46884fa9243152c4638433128a25344b689511296244626d84fa919b451c4638433119a25144a390cf08ba14f449089508ad314f43b98568919b451c21992cb11de07344bb8902918f25844888973136e23344b1895f073225a44ae854b118e25b44ad491192e626dc46689110a7a25844b1839912d2257446390ce92c325844b9890692c325848a384c5137925868a384e912c9244633d8973136e23341d68779139e244415b8960939f19ec1d689730ef20adc4e7495b92b625824b9c8cd12e6278495c896093c325cc46689b712b7256c488c4db1221231e46684e9118d25ce4b984c5228d25ce4b992b91205231e0c988c6939f23344ad49bf807640ea4b4c4d112d125b629e896c92ab0f1c90e86c921e5233646688f3086624fe26d81cc91a3136c4aa48cd927e23fc4798911119a23424b6c76f0ad123469388902919b233449f88d112fa13144b6891104022602468c8d1137e14f42ba49bf898a240c4b9c91111e525960c988bc91a324fc47f48cd898a259427488f3127e152c466916f122223424b2c4c5127e25cc4b78965122208044b84965898a25924dec97311ed26e61e983d1002a4e1a466c193119925964b98964936f10cc0e6487d900621f249fc4230866064c45e893f120614f486784c509d24ae447b8973120d26d62f4840892430f1449049778c1a0f1422e8bd8927f0f1447588ef08ba2482219c93f075a25dc33d843312fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x80c1d3891898db29140898a2c930b021c045898498a327f4089920913f52f761c58c50978f1b9449146f98ec60b8c5f385830df10c561d48761178e0c5208cc6eb034a04645ee46f98cbe1be2633c0371ca931868da82548f2b1e5415948fb875223ea62fc46124553176093899c83bf0a3c1d4832d1746031437881df215131561d48d8a98a306dc8504c19836e325a499c9a112652f6e3728ac09267320c544426b817219a477881e904d5224e1228bda837b06f40fc483f866220fa122d36d032a31440ca88931832154c1228a0d0cee3c62122c195112630644998a0b18aa27dc30884610e66022c44c82451005315644992b11833065460c8c518332260a60cc195141e314460c819514160e244499127032a4d3c230852917920cc44fe4c19832a314462a8641141a282c230860d18313156449855723d93146449904b112606545068a0f18a227dc8f9888f204e151c7bc8c5513f9316e5408613160912fe0458996848b12fc1224c59816202d401444bf8cee02e425f4c578172006a499c5531265315605c913a909b11844264c518746080c9854c4f9ac62042449c89317b70654501489398662f6c9b691a11125312e1bf808b187f184461f4893832a4db44498bda974b34040e64893874a339c44989fd141a282c1c18461204627ec145831d21660634678489399ce0e942ab8ba50c8e28345058461112530fe23088030fb249fa449c893238e00aa61cc38111792f6e0ca8a0317b630ca60cc5570eee3f7a401c5291052200c80d4bdb9832065450785470a52282c2308bdb201d306660c8c33832a27e260cc19526da30643b883bf10e20d6c61685570056283c0fe887107421dc42a389fd06fe20040ff89fa985b1dc41c4862f046607b43554c2b941a27ec56f8a049833065460c8a05141a283c32ec9fd0cba40ba60cc19526da482450289fb141a4d3c60bc6c10226487444a8833091530462a38c4b0e91303e1c48006981b32dc36581a90d4d302e1cf8721266d13661ad887084932f24544424589be1362121c243049239241228e44981348443bb4c038c1a184450f46238c1a184454141c7813e188c11b8235040e44b40e38064897712ec25c4bff9f1a45625fcc39f13f1090e7b08f37048639625fac76726392d3e230846313252b4e573846715a525a60c490ee918f0e744b442dd95b60b72163c68d169d073e46381ce85770b1c15d4beb87164afa3afc2750ebd1d0e3b1874297d30c0484b45c78406205a15ccf1b04060e8c93183870571092e390824a86930dcc1a4451187f2171a227c4bf0a22176422746278ec60b8c1c68be7018a142439f8627023217246044be7871a03143a04be58c1a4a425f0c5290a4e293a50ec27114392f761c686cd0e7d2d1e0878b4697b7229c414934f0abd2f6618f92bd17ab407436ec3730db916261bb858891270e0413a889297a7027c82c463d86fe0a2c31e4bc98a8e45ea16ecf8d05b9076e2fc81da977f3c445df8e98978b175425c49c1873a27025e1c6a103f12f065858fea93830e7c4e0441d808e053c20e4bbf9e224dda4e1c38704b12496275818685e706dc1798cc48a230f9c8d585108c07427c4e182328a230f9c2a884bf124a14443014bb99bea3b740a78ea0976f1c9c09f8e148b6725d42d946798bfe174434d867885e7081c17948c7874a231a31bc38725a5076e19e81f682d3080c31b921503b605a405d4bb58d8e2bca15cc2b904612ec63928c0e975b169c8804bab86c204148964ba58aa631725cdc47b08912e662c390708197394c7a380cb1ba528be2a88c5d0de628bc11544bb83ca12ea5c6c1b712cd2e0e7888b82970f103c5d5492587ce32022fbc413007617dc1ec413d827a2492500d09914012e0e9d98a0183ee28040f74b6983ee07bc2d6915896bf07cc9cd909896b32044579416b80b607da0b4c6b300c9059e0b3816902e605ac6cb4b578b0646920afcdc502be36a2342d151169e3f3c3428fd8969f1a043458fd0969b06dc60890588ddf14ac2948a548c07180c33c45b389d616ca338c6710ddd12761ad8367040e127488b8f0896970e2c5e94b3f8bbe174c209490187a216d4480451987ce146256ac399072a2b0230fc53f0c3d28062d685fa89b32b5426c8a00967b48e47f24b31831235b2595c5091449125e24b8991021a271a592c4130b560f624c4c98913152c8e1949340963313ac2fc91e4962f06dc80f46f5934a267c32689ac893b0a3c37a849c96231b0424442bb80aa0aea587c4b51d31298e25a84c294770cec0db930e945f11ec8ba4975827225d24f2c6692419246614a891893c3135c56349cf8a4e14a457043eb89d60faa4dec3a5212126de19c89bc936b155c9d481d1067a155c9d489b5074a41aa4dac557275207441c3912b0aae07449d4833d0332155c9d481d1136a26b44db899b137b408c72e835906b63ff24dbc9af136e26ac4cc900f11461fdc325839f1af60dec9bf899d0dc62004145831d05de0bb409281cb047e0b7c32ac6551e9926d64d78557275207441c389b4936f0e1c61489af136a2e244d649b5a396267495e88a1205240bc4d24981a30e1cac4bec557234d25ee32386db1f2d25de22d90c092eb04d401449738d8e25c695e86e3063a40224b7d0b9201d25b627f814490af0c6c42b49698dc644f495e4945886a) (ReplayFast.packedGroup 6 0x5f410886cb0d9a309c887858f21461ce4131442f88ba10ba448c32510e522361f384eb193e405c209920b0b56172241fc115022e00a241dc6c7122d1cb651d8bd28cb319ac108822b0b921962152c2052545098e20f888c84730d6c1ac833b1ff9077e19d8f52839f077c14782071ff904165048239015e280c0e781050eea281410092f7141a139c0e686c11306117c7f28b4d0c8a24044c241059406073c082883b140a260c152883f141a1834396925d04c520fe2a581c0854b20ec0828773141a18344c182630bfa0a9241dc105141e01cc3b68a0d0c1a4c7439647fb84f60092297c31d24d914262a486e111d2420486341cf8a124bdc262852f039e241c8618317140a1b849ad452f8a12080450645098a12280a152c52f13f6021c36482a520de3aba284c50902091b162a486e125f223a2284d2cb086a1b14284472d8c82028c4c28e3a8a134b2c28491710a4a10d45078a05141a15f4360860d0db61cb444a878f223e41a2284c435020a1424362c549140a14bc3708a0d0c1a1b04396888f204e20ec64189a111d227e44fe8125107d14263b68a0e820b45144c940af8472282405781050eea15b42738c74820b282411c80af259604143628a02820b1dd489291710a12250c1ac83a101e6050c04f810503fe0472362c77503fe2e8a35bc91b24ee3b9a0e7cce7141d02be0578a0a838314f43b9856a815f280c0e080af047228249658307039e183450642cba20603ca0e7ca0d13f21d1c1cf864b140a0e0c36086fd039e0b2c0e644bb87ce44fc46741c1815e08e450492cb0382416c1838a5714d629b453085350c1a1b041c18d47112a225c4198823039e073426d86b70777063424541cf8a9612441f984e707ce233c89f85091f1a2b6c32b917509761b3c4488f3d21d63f120e0d2cb0382294c5358a690eda1b642b69399098a0eea0e0d2cb0c82070452b8a1714aa293c3b68295039e183c360900b039a16a448a41c1a59619040e083a30ff6408c51b41c1a596300c2a580c10d8a15f43b68295039e0ad486583bf0ada07342858351070a45e4254845d023a191489292eb08a63a6c76c8fdb016600a40e08005083a37b2362cc0314da288451582750a6a29845108a2b0d8207f46ac40af847228240578a03060e282c9658a0d140e24bc4fc40af84722824057905b141d02be504823925961b145298a5114ae285c52a83a50afa1db441b85390db615b444a8a4f098a20cc0578a27831a2c42362d2cb17ae1b145358a211806022c1c18837112e1f5c93f830714551b163b6856d098a4b2c36c91c107770eec52e8a19144e300c925838324c90eee2be86db0eda0e94057c6c10c821b14817831711320eec3c983851d5e1914057900a97af4b2c5064b1188f22c425a6d1031c591ade26d8d5d0d6d08e64ff8239123906861cc81a08473280c5048239169a2ef45078399256a283429a8a050d8219344478895204e20cc83d8a0717ae1314242848b09fe041c7bc874f13fa191c09e931918012f5e5de8a0f256a28341cc8a050c9a223c813907b140e22543c788330d822f941d7912517ae073426d871909161b8c08389fd027a300604f80f297cb2f5c0e684db1ed224043224bd787ce2f562fb80f2977b1da42ba92890cca40f477b913f0d5202dc8584b4d84722d3450448218c2620848f94a3d8dc628f25d1cc2b13ed2d366488201141a27dc524c61323e6022c410cbd7112d08e65048239104124be1c185492675239e403889d9026246a24ecadb09010b4683d889d0d6508e648e8a0b047227fa14ac8cf09ce1424285892f0ad908e611c8a03052a1cac3bc837715b2225c3c888950f1e223c813860d0ada13145078a05073241ec3608a0712fe07342f48d01075e1c7214ac54f06ee2b6444d880f111e1f7430685350e564ac44fc8279072e21cc46f8317063e27f4892801301e6027c4fd8295071624dc0db8ba3177631940fd8651062908e611c89fe859711742f486908473283450192b9192208e4305838f0a7a234c35e8397219e131429b8375141e192c1658317063e0c944fe89fb051e06dc1678bbd140a041c03f88e7031d0b2e13c90e7206a2024503878f119e4cbc38e423984f21c8c1c7853d254a0b4439b8375141e29243258317063e0c944fe89fb051e06dc36582cf0d9a3ff48928f75110e08e424e82cb1e110b461ba8a0f14920c5c19289fb169a06dc1688f93224a023c6004a4984f240d464a90e6942b332c18f8bd48e771cec93f4821923a280c50589ff14921cac60188210a6a2f9444b87d713ee27e413e808b20720d240fd831f115627f2410ca0b0e56300c4108a150702022c93f87d7112e20da410c53517ca225c3eb83770e56300c41089f6949324745048a4919230c1c4fc4a4994063244506853d1926287664d8a1d1491326e13c82751429326640386dc992f494c3af4c93941627fc4fb83730c22022c8c0927f0a921f54503887719251cee39d86dc992b202c50387911927233c5d24c919922283a186c38d0619324664892a5141932463b28a0c991b06dc19b9023110e4e7c9c14c8999ae063a642c8d908ad32062628d4298f70cc48614a37944229b451b8adf14c131d64d990b50d55253e3908479129d31c61bd88008d67132c8c4426399be27e20ecc20303b2098c359809e925b0e3c31a892c9233)) (q (ReplayFast.packedGroup 6 0x1c8c5818a950c9607f40df8aa915de03e457b851d0fa621d4197838d0a7e09f41d6877f210e182c310869320922f9c2f281ad22c103e61c681fd1606192c99e827d075a152463c90f911462294454907f0f1e1f7c407825507622c0c2a4877f0e821b8497e84cb0d7a03e444f8714837f2a540fe8b03267a0eb40da827d06ea06fc57b851d100a224228eca951606192c99e90270fba1d3c12b854301520d2e20c851c837f07f4390827d0a9231e487c88a111521f5440783b1037e20bc1a54319875a4e9a144c3ad036a1654144429792364a543c14289875a06d414b830b06ea09f45048a9503fa0a5c1448abb15520a2c18c894d100e1fb418ac78315dd0a262a9839702761bcc4ab8aa915de0c944488805100e1f743f6831505121e0a14bca9503fa0e5c50483ad036a14fc13e837515ee0a5c55d857118261b944a68805100e20243ee87d50f1e2bbc26592330e361af42f293850c160cec39d904900fe06b40758c3d03e9172626888fe8ae30a5c54a8abb15520c641cb8571116d0a5e50483ad036a0a5c5548a95072e1e2c5548571900e204c48b8af68a3b2cc41d9c55123b21b4c16e83ef07650c2e1c685530a7e1c8c20c81a3166202cc05b809100522894886803f0c42010432c85c90ae21d8439b93708347154c29f8723083247f43698b3103460fbc0488441221a08ac2e4847b0a3a2ec214bc38d051e1cd419783a9052e329c0598029107e4dd214bc33501d6091c18582968b2b155405c892e861710642aa845303460cd42aa841906aa0d441d4853f06160c3c50983c90b2918ce1f980688c0b188431981a48767024451242978aaa10641d4853f0e4647f4229836b0c0a0c441878063052e024488683b28c3f18cc30f492f8cee47f248cc3ad27491d760a593a68e770dcc39d420786d61d72102c62f15520cbc58b81b716964c34102883e81bf2eec10386cb01bd1f166068d648c77189c0da863b0f8a090448c8b0284830a746b28241071e18bc55d8aef1076078c3f8807f104a08d411b891b0b6e0d6c3688af68f8b18ec0da87c512330a748c1837115762a54577824d0fd620ea3e2c763160518ee14e81b50c4e18bc3e28d4d1aca0904577863b1e26051c57b8915834a19cc2db90ec8f8b06d43b1863a8efb1b848048c828c77041458183350a6e041431d813b020a06140be84eb217518ee1cc8af70c762bba313c3070c4d1be619a81d7265207bc2fa86a3815a0722313ca95246204140da86f90d46189c5818aa918260e34045853703fa09c41ba8721072e1b7419d8805100e15fc3da87d505123222351d2310df20e5c0da862704e207f429b808b0d462db404581e317251be608281b50c4e1be4554838d065e0a3c3acc0f301e202cc9b1473f907e05f237cca7f0a6e0e5c13881fd01162c0c351c72105423264151c27106ea1ed4151818e8caf1d8c1c682e3210e1cfc28380c50eb2174c3514627952a310432b8a7f1826189c3b1838d0dba201c40487d50f1e022c984860b0e7e1af455d8aef24662bda32bcaa90ec631041ba8b3b14fe09c40fe85370116195c40386dd19d20a8232bc2710f6a063c67482a28c4f1d8c338862682330b8c3b186f9028e1bc408c42f3900a25320dad28515960c1c57f81b50e8e0bcc3be8b010c1a2a543a382790f8a195c7bd41c78676071a462c0b70051071e0e3811517d50bce1798aca90fb0e6497442f3836a04141838aff10fa0e3c3a3877f152a1d1c13c87c505e60cd48df8aba85e73d4c19282f315512276929802485e70bcc950487d95fe0dd41cc8a9514fe09e43258611011649fc3e987d5204e201c43b874b1fe622da3e8d18124de00923e2c64b04f23e020dac1b515951e0e1bd91908e7b0cec0db873983f224540f7472d86f63abc36390b68ce73abc93b891a8b132274441442f840e310a14fcd0110fa10ba0efc83312362dd20dac10503be06d414f8aff0c1a2c0214fc29f160513260eb825f0b8e0cd4339429f95fe4ac414f87811ef609e454a429f8f022a5413c8b010a6a0ddc14f8b3b18264a3214fc335152a2c041cb81a71636169c5dd8aa8836b077c3208591036a2e743be8b3504fa3dea140c2811ef506d60da8afe85030ebc7d341b583be22cc0ef85910c8206d408241bf86e21f543c1829f209106d606087811ace381c0da81bf05020cec6098fa6837f2cec14e9183037e2c344688b42836b0cd454a923116020e5c45c81b485032d4c58a91830b122cda0dfc37104f2439c403902915b22ccc99b8b6a836b3e9c1d783a9184e069c3238599050206fc7928031036a1f14189806f08ba3f7a140cb53162a2cdc26481fd08ba24f403780310501077e57f873903be2c0a339c0b501621f4401441dfa562077a0f1c83b20fa3aba0e3c2030e59006e1d58203071e006c05a8267123223140e381e30ce61cf248ac5d7224a42620efca95020a2454497827915762aa418f81de8a3313ac28c492f866a24bc0e78aa8925f0e3c0d3863503761cfc2d481f89077044c41d491792362bba48aca9506ea224440387b515de165e8e08eae83bf0e3c19d81df171a259404791250b2d241e09a813918011ce639c8afe8fb3203c3c5c325116d1ce61838b0306ea14dc0829231152a022c30893090fb21f543c98807031e041c2aa889110e62aa418b831f071a061c55d83a90f16) (q (ReplayFast.packedGroup 6 0xeec2f941e3958a278421085f30116078c53a45f3912617cc45d8b4c8be70f9c27584131c6617cc5f644218842224a338d3570d5111b6236855b83362b2225ec38d097911b62ab89b108c64e9a227c4d714f50b5622780b70166401c41f82d486171cdc4d8819b06150f2e9a8923886172b34564830b13c20f2a231cc150a390f2e2ab8781159e4db4231931f0ab60f1c33887410796073456385e90d822cf47eb4463870614ac2ab846d250a1184231446da6da0f2c0e684670f4e2b1a185c9e126da155c236931f0616255c3a0d28518961cf453a446da6da14b42ab846d250a11842af884f10a2409c3ea900f0a862b4453a89570e7911b60d1830b08da02a4568873b14ea192c3c343cb982a0d2e3e180b701660f2a0d1c5510e4614fc0d1834a838b4a840e28bba88db0c2c236473b8e7609e41388a808e772b3413a8a748e6f0ecc54346ff805e121a1e5c3cb00510ece61983b30e6e1bfa39cc52b0e66119c9154737a116260237cc10712490ece61986ff1532188419c8b27070a1be454d8a970a5a06644cc83b323962a248108bc906b611840cf8a8e876729bc1bf819913320ce459383850766096454443b395222a6c2a3852d152e4af45e488a11146118423387b520fe2a3c546853f07662a4c97e812524f90ece60a83b309d602dc059883f030d1c6e09d817c8dff066c54546f989ae2a420e2c1c525551bce19b8cf28d9b09f450843c1871a0f02365cc5f24951ae62308bc88cbf1bec7fc458d8b1a434214dc6b905351966370895c85cb34ec35e862684ab0b9412a451784ea145a32bc6e513a919561908cce8c7346f442741199e1e18e408c93968c771b945b845b7821e27aa242c6e109090fee18f83fa8a2f151c325861110f1035e32980d689b32e143728b60890b192c2308c1088db14fc31c81be88c748ac56c43fb8dca216a1eac46d08c6294a1aec6bd09090ac615882b3035a041c0fc8c81030d076e0eb8e5d22560d4c19e83a303b62da413443198a721c7c1bc808b044647cc44788990afe1e4c97742e7841609a2111c6130116088c8f942e392621202157c1332389087610e88068523006400a814884d7375c0b08e8e840f37ac7d683fb1bb506d601f83d481f301840a040afa4363eaa00dc0f9040a06d405781ff015e06d407c801b0296046e1c781b7066e25944b38095040e0a4408d4207866e3ff41ad902283b3143c28b820706b906d605781b501f20e3c49680b9228630bc1af81d901e506d6057826b036a2aa43b880f91aca006c0a58c2922ca047418c801b01f22c0c0868abb0dc60b8c74941b5955206d413580f900360e3c1738319152a33dc086837b0e422aec572828b049a14dc57f87b30fd6332c0c79105055d0b9e0da8b028547052c173426b81f202bc1c78258836b03e45fa80ae818b4c4c3db40af8eba006e07c801b0c5e031400d80af171203e400d80af01be06d2120d2b7031d078e31787c481bf18bc58b833b01be1ea20dac0f9003618bc0da826b11e104de09b8133013d06d60da80f300fe0904942863b155106d600d80af01f20cd447180f3012a0f6208cc2c30dad006e07c820501f20e3c00d80af225603e400d80af01e60464848888703760d6c07c838f198d046607c838f239608b419e87388037006c3a380f923f206d200dc1e3003603e408c82a317020c563b883bf05c7136461642a38e8603e2120cb5b16ea460c1518b48846f08d411b85b706b61bfa08cc119015e03e40da89b7234203cc03f8b6d16aa0a2c18e872d1725051e3c1880d12c1046607c80af00360e3c8e58b81036a0b8c08c862f0ec62dd45a48d651a9a3c4c0a3891516f1031604c8c3a803703e4102801b16060eb40da80f90ec63594171862f04822aa4062865f0cad006e07c801b040b026431c8c3a803703e4102801b1605081605783ad036a03e4572863b0409078e29f80f9013218e451240f9862a03e49b58acb01f20c549b581e3071a12f458193a71a761b2c36686bd0732195460a8f0703524c64048465595de2bdc2998627899611e483d88a110261212310c77125a10c560f180f9062a1dc40ff4315862a2b2a18dc4790996126a18ad3a702960c6a0f1c31503c62e2407c41e383c648c21a1c0b12645078e18a80f91712078a151c28b0e59078e5548acb05462aec57791c103c50a8e55482a3062a03e437c8a9485470d0c58182a3159515c6598809085471c845778533064a1b7440391c105450c6e3139284862b00ac2b880f9274e4dac1c48771181e2c0c554839d0e4204141bc831b05163f7454a81fd0afe1fac18a4571957603e435d93a68687310407ccaff01f215c41c4912b068515c61a180f9067a2c9c5818a7f07122a5412c8abb199622943ef8c9686870d0c07c85fd005603e41a18337164e15c458186551411092e12a824b0c41195655d83210dc62a5413a864b0c4319547a8431986360c621a1c307068515c607c838904b10d0e2b880f914fe2aa454a8b03071209641a1425184a21d322b8cd1501f1154e0fe82750fa103e607c8aca8a870dfc964451d81e6449404843439576302c99c4319864e2d12179c3430f2d0b9e26989628513473445240f995fe03e41d6923081f3246407c41bf871a217207cc307051203e413e837516062a5455d82e705e503e618c8289075a06d429f827d06ea) (ReplayFast.packedGroup 6 0x12442ab923118964dbc19d8071030a061c08a814900c201648424071800e155c918829d101a0ecc0f180a110ba16ec417812909461514625936f0e7601c403441298e66146444a8833144d01c629f838d08f21b9439284910aaa106446a8129024a05dc47482d3107a08443d8881300e20d72094c4190aaa187c29f838d02fa217c22886d306d60b7a034c129065e001c14e880d03c6216c1d98069073e320c451907f0dc212442ab882f09de16940928245030104a60348007053a20340f185450142205c45388290abe22ec450902910ba216c1d981cd23d616ec1cf855724622f64417878b09460e341724069800e216c14e880d03c60284034832f105e0a7440683b303c6320c451907f1142204c3708007014211e42d2812502fa041c24340a189222fba034c29d101a078c2a28007102e229c414855f037e228c83f88a12052216c42e86e705e20fcc39084910766155c91880c102961bec41784790b4a04ac094806901420886251819b0f1502869b780a1078101a640987d50142382c37f87a500d2105c21284270f364c2447083c2837f001c14e880d03c6205c45287df114240a43ea885b07660e7c2ab923103fa0bc42dd873b0ebe1ccc28b80a909464dbc075853f00fe06fc305837f044121760cd8ab090b7066c568482f83362b1a40bc19b232d203618382f090131b845ed47d183364c7a3d4cfcd0c43066c4f045bb83362b32251c19b159d0bc600389b085a30bc44d04007800e0a743e84007a116260400340f58332265a003c339000e02841df4007a422001c14e8f3f03c60b4407a862085a312449bd40f585a22bc41c2825901e90ee6305835c85a30e1412c829d1e7e078c2a283b301ea2c1c3708933073e228c83f88e9024a1ea4122c10705a103d614e8f3f076609d40f181fd067215140a5824509221bec060855715821b947b58dcf09de2e1c1f98f5900de012c3cc90df1f523fd489285bb21323cba003c62106720e1414e84a3164e001c1dc877126d6078c07a80a309221bec0cc89af13461b8446d4007800e09560cc89a4800f1bcc19c8b271012135c003893b08f217f41d981fd04ea095416d8199135e1b841cf88270c9647ac45188a520fe1f7c630934284ab09d40fe8199135e26744e0837f0dc21d3432590f91146229483f87df04aa23a2003c29d092217f40034809833235ea310ca7b06720a74541844f164e066454289970a8e3cfc31083b303c62a04413864b0dc2228c608907f08c223a453c81250f52045428e47ed81e202d43a2c09101e50d7629f835d0e891f4e1d4832f055e14723e8c5fd02351f16541902f14f51ea619c817c81630cec14781d704be334c98180290162082440b479781721e5a1dcc38d06720ee23d3c83f1ac11e5e33b8ef68f1740bc5634743810e021453c43b98ee20ee23a0ca3d14c91c6e05c87c28c3f160c2c2861e8cbf0fe47dc455989221bec520855709e213847fc43d5969e0f544c7411b83c61cdc0ca811b0ab2283c506839f20f60e0c4509029218e281208dc1950ab24db42488557141e133c370811b0ee24824278865e8237282c9b6838504b2046a17bc5e12359046e2a28a0f073e41ec451907f140a4bf409286e1099e11e424d84910aae13c40e8936d0df63fe408d89f704ea0bda37cc9ff140a06845064559a6da0e94811936c88ab1c942aa8454850b2bc43998a7a83c7078c0038285211611b2142c00703c61cdc57c855915c614a4236846120420e941428afd201e229c414937b0abd156657c893b032a281c2ac809920420d6c82c455994fa156457d8837111e409c807921115f919e63498c470e29156653e8275127607f419c8b27050a2bf4122c64b1139001e0f18737000e1564211908b048915662ac9211084625f412245598846091419c83850ab20efc11c83b68ab3108c1228339164e15642a38679150229ec230896e8cf3108c1228339164e15641cf85470a52145c045837f15e2135c33c8abd02761c6c19581070db625540c746798846091429492bd1792228422d87b5039a1be40c74559960e2a1457a84d718950f963798461033235ec4cb8a77135d0b562fc8412834709cc8b5400783c61cdc003855903460b543108d1315d248245758ab5257a2284814902f15c10b56573921115d6403c453882915d6151c4e782d51cfe157a16ac33915a6249427583e505a9068e84585572422469c1c283390e46068a2acc5590332268a2acc67926d6128c6898199070635ec4d789a5218e0e7c45e888f133a409c09d85590e9919e619c8557230e32ac379853f0a5a19e40e684df08ce06646bd91e3135d19e64da84eb0f86206c1f38d0f144a19e420946f3833226aa251c19913590d8e27586f28347106460a853f034602dc0598029107e01040be8187059e0d8c25146f3924a03cc078865d87be0612012c07f0a31001e0f18737004a224c9b586a9070a001c9ac9209032a197450246a9832a283216fc44305bd04661c286f2804b4df40129209032a28344fe8383140a22f49088a0e804b224c2ab853f0d5a17b4012922f033e0d6c08c45ed832a282a012c1fd26b2151c44982750c96009405481a28a3307f413a888b0e6511b60ca8a0683c7066c0f18ac8884302842f641e38336078a1ddc13b0a31078e236830b03c62b3c56389e10d8240bc44a88330842)))) (q (q (ReplayFast.packedGroup 6 0x4bcc44b8791112a1e3c36183a5076e0d445d38abd009e0ac41b181cc850b031419e8241070214ac01281db00d22aac1428aa50c1e225444b86c10f1e1e44158836315410ac62f484670e2a25ec3484241818a009403881db00d22ab45798241157e0ccc5d3835104b10906363811306f20c7414582410565084618e828b0561076e062833d00e214b4108802500d210941bc842b02760e8412c81db02fa0d44083830f0db6121c68892f2890f2c2454c8547073e1d3445087b5250510ae29684fb25e622643c9818110c6165c55b418195ea2b040898180884b0cf45568aa5155e121c1c183b30a8e04ec1d0825903b6223c1a88737204e0c3c1cf8e04842301c44be80c480e303145c480c5262214b40628389004a01a40388259084a08442158af10d722ada215c5470d8e25c455e8113011610aa108caf504222b02218c54723d60732212c02500d203142968071084a2bc45708af5156e1d6c6388bc903fa119c548871b039910961c4872308622ad455e8ac10a7e151c27e855f08ce154421281cc89fb213c813900f22562a22218c6c7063a0a2c089878304831fc4412848a80e30e243918aab155e090454e8bc908c22a8c29f80708483151c199813b224e1cdc8f58c25154101c65e48467154215442124025818a01c4218802500d2090227dcb0915e625cc55f4487955a2a945578c39153909062948241090e2b7c1aec35d15d9121e57986b715f501c6218802500d213ec038854515da2b7c57d40718a52108c27e8071090e2bca27ecadf109a2bc227dcaa70a8a2ab44268aaa886303145c484fa88570de4294861108c230fc2af8851103e204c21885030bb610aa27dc0c50712009403484fb09fa2be4625912b152513f606284fd15e2312c21544fd89fa21fc33944fd8a8a14a4230848689f72aac625912b0e6d121e3d08ee682bb2ba4575886315690096062806902ba0094120848715da14b41aecaf316b206fc4478ab7204e46bc3b58af51906076c54842418a5a0dfc5538aa5155a0ecc44a889910661e3c3c98b11031a0d7454e8333235e09043b581250d8a2aba1aec6c1117a48cc55783170ed60efa012c06902ba03141ae8557090e2bcc5788aed037e2adc72e8259067a1ddc97180f3004a2a42243c48715f64bcc26ac8990f26165a263c113098e2bec0c08ab8898f044c0508129157d0d762968aab155a2a9c552860f0e660e0c44a889710661f5c588818d24fe131a0aec0c517120d7406283890a5a0964062838902ba2bc45768ae10a7e135427d8af489ab2adc444842ba2562a420aec0c526221b1c0ae8ab912e22bf20aec6c70712028423c891b1582204c370815d11061c644998317224d0d760628069071214b45558aa3154a10ac12c8aa7153a11e42a2837f07122abc95e88a110260d7430584bd098f0c1c39b44bd8c96154a247c113025110b607d8148848b14a42048a9f15922b345638461048a4b52204c54515910f0e563826f15850eee09d903e84df14a422d84d504de21442af850109fe10b2137c81f102609ba1d9d0c715590dae364921d21e2123a142c0690e661cc414286c9155503164d883b3078602e4062819b00d2155c91882f115164dbc045882f15be128c1b5876313c217cc339855a86d7022c1b587b510a21edc41987b3204e20bc08981fd0a5a4c7c42d89770e420e7c0e6863d0e9e2ac432383bb0ab6131c23c84fc818b26c42ab923103360dfc03482f1076620bc06284a3243a22643c991c106d5031641781130a5a3c1c03f89e1031e1b1c06243b38a5a066c1e180690aae48c44d882f10b7602e454583b3159e1ccc28c8895031a20cc204855d158e1b2424744098b76155c918819b07662b3c03482f10c1e1e0436190951fbd0ece1e1819b0b7626c405c8a8b0aae48c403482f108124dbc1d98ac688131c8c1e180a9033616ec4d880b915161cec2ab923103fa12f42aa806905e214fc310840908ce0734212855b158e121e8e08672881314fc4d887230a5a121c20481cd084a156c2a2855f10a2204c48d8ac6881317a420444878a5a20d442a855f09fe121c5634409883220743c886970c8e11441ed8408897b4c7c6838ad0890f044c5d7442784be1fb2212c41916620d2a20bc811157d0f0e07889b08773137c85243b39dce306c2a1436b9d5e20ba178c19b153d0b966b492f285bf07f418c42bf863a0a2c4634263902635aa122c8311ad506fe26781be8423022c145831d0e5906fe18e8bc683030c74949415d82262284409848681430a2c0504129898e0572050c31d052d01a62968069000e4db2038cb0508c22ba2034c06900e20ea46c58007053a20340f180a10a8a0ecc2ab92310b761cec625936f0252073423387390abe128c4288855071a204c3c8882f0bd211e41dc86988253001c2ab9231053a20341d981e3014201c42dd8c4b26de01a40948781034e161c2c185850c3904a614e880d03c6001c17880710aae48c41d980a10b76312c9b780690922187c29f838d0aaa1f4c0d2836b0dd6181480b82630816120407e926a80e301a4003829d101a078c0508557246201c409484bd094620bc1c0847902ef1b048fa412980e201a414e880d03c6124409482bf0cca40f42c58bf10c861a9a094c07100d20bc419d838d1b1604561ac875880e3001c14e880d076616ec03481e30142) (ReplayFast.packedGroup 6 0x46c4fd4147a0521ed41c187ad031e182c03f91de825306041a540f58b26163a06fc52d0d95023e183808e818b008c28b409fa5f619b4368408f804a023c4de80c5004a0a94178809f224a145a062c08f004a26f404780c501be0dec2ad84eb07ce20bc31084130b56044c3638a2f0916217441c831d05161e5206fc49101be0a740cd882f0226091409482b081bf023c06280df0aaa1994446855a81bf03cc03f80de811f051c01280f5011e155c0ae8aaf20420ce41df82390eed05760128147018a0a9404f801903b205740f18aa682bb009407a937f011e051c07980990a8e14b42678933114e20a42af815d08c21cf4551415da6fe1cf45554147828e0094062815d054a027c57e8181803207620aec147004a03d49bf808f018a14b4152809f01e6006404c81d915c62be455c8461067a09220a3c02501ea4dfc0a38ac101422bd20a3c02501ea4dfc0a3839f073a2a220a3c025099e1514047852d20f6228445388131052246c2af80f301322bc42308ae081eb023c07a82f1061603d439b808f0a5a133c0cd8acd15a2192c63c86e11142304481484610f160ac207ac147011e066c5668a8b15a22b3c07a905c828f023c39582b10aae1dfc06281470b76156c23084eb0f51051e0cd852d099e216c2dd84851515023e0a3802502ba4dfc047908b155a0e0c54e8aaf117a2a92047c02502ba4dfc06280f3011e02540a3852d013e0764263835c82bb051c0ae873705e2216c0f18c83114240a4110415d804a0314079808f012a066c0a3809f10b6128c54581d9073e4174884855a828f03140128315028e10841784147804a0314079808f012a01fc18a809f03b2156c06fc673105d03160e680c5004a4ac40628025137a037c26f852d028e0a7418585450b76119c2af8851205206040ae82208303151429684df004a16ec233855f10a61e3c42e86e50b920c5c0e2415d828e0094062832f039d051e0cd80df09be03142ab82f10b76119c2f4814709461b0c82e9393112a10243c783c70e3a0c7442e41478e560ac4178819b105e044c8e083c281bf0094945819b151603140a38ab10736137c29680250f9605740f185450abe214481480df159e1eb478b860b0d7a4d820aed36f0f96066c0a38ab1004a137c178837b063a0a2c0ae8acf0e3e417436189232166223c44a88990db606342bf87ef11da200c0fd920f069e434a0aec38f0c5e1d8c2468d650a0e20bc11b807f0e59051e0128c5525160bc43e5819b09be051c56786c3272631dc204414783361d8c789882f1592044c13140c5839a057401280c5030206649bf8f3f160e2b040a38aae8333216c0c0c025018a05742ab8181070e385c0128203033e3cfc9bf85470a5a137c0cc84671792157c55a8a9d10a2204c2938ab683332af42818ae68303151c062815d0a5a137c2dd84670abe214481482210a5a2f24012819b18ae2ac2062c15d004a06049bf80c5160e2b040a3873d155d051e2f4831d0516051c57a40c583020574012937f0a5a155c26f80c507721ddc0cc83bf06722aaa1dcc4df0a5a00940628abd0a060814573418190b6057426f852d03362b342188a8a82bb07341838529004a4a2c0ae802525160ee40c0908b15450606012928b07724dfc26f852d0302422c557418188b61cdc2a38503073e157c0c08a9c8773137c39b852d0fa2216c3e582f10abe0e7c0c0c63903c5057601283b926fe0574012937f0a5a105c0c08b08882f137c22d85470a06157c84184168773066c56787d10f960ee2294c19b004a14b49458307062a1f445458ac510b61f2c26f855f109e214481388131906078c178882f0a4f044c36386e88a2f0cec41f8bea8a07116c29484df17910a668668298857f0a944624249857e09245e441d988fa16ca04fc0f3224a027a0e7c3a9039e076447d450186ee4a3a1b5c53106d50b4637382d089fb132c60244fb8e8e1962111c3810445135e2988b10899b14c494944878d8624d2234c6f315fd0f561ea8104889f14cc266442b8a924bf2212c37111210f965f0810486c702dc97341d986aa076214dc6ef0209046e14e811a83c70a740f1410382060a6a152c08f05490c3e2a88a628563155c942819b159e0814012426f8a8a43da12ac8c1000909260928c228483191c1a992e483332c1c58285570eee46bc4318abc818b151c23391eb0491009601280c514f503d6836900e818b00940348a710d8e113c293837b022603d40628d110f890316062838903324c445424199818a01a4538897104b229ca012c02504aa090401280690332149c4d6899b268e09ba120c0c5171209020edc06903b509060cc80c507120904293802500d2266c4d586c702260cf48958b27133235ec4d783e503fa09d41cf90191346341c2f889a6850b25b449c42638a4e15141318c4c8483135c0cc8241004a01a4293899b135a09be089836a848307340128241033203149b5806913364d9c4d1811304dd09060cc80c5071200940348241050a1d9c356853f08d2028c9b38e2c850b149c4d589af086244ac4cc4241934e15144cd89ab1236119c409885125a908461088e1b042e279a108cf1d183e3d9a0edc199133500960628025098a03c4079833d009d01c607980f1009f19740c3402583b603146738241070203140ed8071004a0cf414286c325e622543f7878f0422)) (q (ReplayFast.packedGroup 6 0x225444b81d3153908fe13e867b041e2a8c552808b0c22132c11f84ed053e2a8211fcb210c8219141728ff083a71e3c3c883a90cf10666050813704fa066419286df15ea246c14b8839068e1f620ccc137014209f41b98aaf073241ec81a88a111460c5c409907f154a14cc215812502fa041c3594137814204dc0e98199047e0c4695c8b04847f14e440888951066246c57841998a9e232c3b492890aea415c8b784c50a4a08fc5748af308f2066211fc3251022145444d86db0dca203c4c386dd1511074e050813703a608fc18a8b06847f08fc1008b08847f1b7c1388201060e2a620e9c0a1026e41744478895204e20cc91e83b8826f04dc0e992b91559074e55588cb20ae2a1c5248aa2826f04dc5568201155504de557872b073241ec450902905ca3c5a050c0a103a604dc1a7831115f6417457e8a7d06e2226c4078425152622543f7883b09922ae2050c23f03a604dc18883c315062bcc05084c9157d0f0e54c8af311ce109211fc13703a608fc82e88951066246c1b8d05d1136203c2128a7b048b4ac4548423f826e0d3c82e889510660ee20e9c137069e0c440e9800715ee2be457e9289098a0f0a0e9c0070622074c58081d3069e0c445828bbd1611074e09b834f048a001c82e88951066245a095c0070fea1b0c38f832506e22ff455d88df0dca0a2c2d085150e2e21142bf82ed0b3e1344095823f03a5091682e88951066246c5788bbd15e904de1888aad154e10841a78311155e29c41bb8aa5048a0fec8638107153a226c40792b1150e21cc18b80f3026e05f2210c00715520d3c2108aab11622abc82b8c7488432aac3b48aae882f0c1c5494409a2162c021f2c00715510d3e188834f154e2ab40d08aa4869f0c441a783d595f62bb426a905c87872bec60b8aec873703cc09b903e869f152427e839922162bca18ac54909fa2bc2188c31506220d3c1e1839b155d0f0e1a78aa7000e006c29e8aab040a23e4183839920f622943c88a8715462a8413c864b08ba321a1a7c34f07362c1c57e83c31536384c03f867315e90f0e212880710260ee648d8af48737001c95c801a869f001c00d853d069e0e6c47c8ad687370d3c57c830706bb17a41928aed1526258493a8424869f001c1928399003614f4370854920f613f4451878f15e2172447c81cc86230c44538434b800e479c00d4311800e006c18892b915090c4653e854906210c5600382010035009e3168027137e30d2188ca7d09fa29ea185c007162a4a6c59942e585ca2a943608aac85cb1b0c5da42b985720b92178cdcd01923932172cbc116163e7c385900085731af442c8b0b1fda1c447d042b19f1e039c7a740af800e191405740cb8196034c0728d86853703840678d8e81a3034407180e71b090a1672380d11e8d09be003933084d340ac6804245848a2ab2131c6670756075c19a88dd242609a43788947041500963c08024849b075c8a64245954a132c122864c8493132c122d0f109ad090665187308473001c5ba41db800e2d420cdc31d049901b61f9806c832b152427e416989a231220aec6e10cad046e0038b9681bf132c26b4069893a16fa012c007258e2762003c025023601a40ed80df000e073c2364069804a065408d81db02ba01a44fd8169141e0e8c0cd85570dae218c198824482bb00949b6411b849208e4012819502ba046c0ed80df03361cac296855708da2fe412086c3111e409c424864710360474322934f140a13dc0898ea2849308e4012819502ba066c17289f8847300940ca8169141d076e012937c833700949be80df0336155c9d3936b0d51066e012819b26fa06540b48557274e1aa450783a300d20e242a383b703b60c5c1bd825921d20e7414592bd0dc6200445181fb0fee4784176419b804a06540ae937d02d2155c9d386a913f2283c2f68389201e228411c922f18160964874408f9236275a034c0df033601a2012c08f004903be05c855106c610642b880ee804b26d40124245811e27f2120c8111419060620c9154817f062c05f416982d206040b489b0823f03f408f4239840a037a11bc7811e2505a611b81690b2a037a0edc19513f505a64da81db046e414411c823719ce05a41209247004909064498a0d05360f54137843482d308dc0b4802526f905a61c383a50c9219dc7c1862502d108de8d08195046d08e60a5937c846f090411c811b046e0e1c1d2824502ba4df406f8099076e0c5c97986c3112a1e3c08e8645140a4d3c30d81130e3a1a3c14242458472339c2f642418d5208e64de82368443088482e4237804a339c9be922f0d5217b4079807f0a3227e2110cf23111d078e2eb8310839f02e428d41c586a24d520dfcc6d021a2d1a0cfc6e10dca2d720ccc11313e63b9a003c19501be023c0cc81810a5a05744fd80070337026415c4199811e037c248818103364dac3b581991419066e04781810336067c50783a30a8a133c97981bf0dc2248c44789fd062e409c89382410e91067e0cd808f141e2fe4885419b8302037c9b5808f1419066614e85570c8a138427886c31fed037e0c0808f032a0f944498a03140e281452c85450332282c23080df0abe283442788512342409c3da8a0f1342209c4fe89f92412315c4fd8ee713ed066604781951126281c0c08307140a05742478a0d234221c43b883a10ab10606047936c82bb) (q (ReplayFast.packedGroup 6 0x4dc5c743fb87f6116a2a9c6fb0236404a285c50b22d1147e2859114893713742aa441583220412188c4ed0ab50c362a9907a82ef132c23c896a826f10c4248851f026e2bc423c84cb0a6605dc58383990a920684370907b129e2c1445184150a7a0e3483f849b07b60c3435e854d08a6235405b80b3107e0cec169430d8732189a0bbc177157a0fec188417786ea14cc2658479092204dc1d4830d02ee2c1228fc1931415133e29e851e898f157c53a8279098d128e2518275099d127620b8279093915d60c983708abf09d413e82688abb3dec9968f7289f700ec8bb419f89f6067c5be455b8ada25e42b345599efe1a347f04555864215521aec34900360d722abc6c10a62318a2aac6e3073a1b0432a82f3983a0bcc4404553908210aa2a3c54b0eea42f216ec4190a9a413c16e84568a8b345c59c4541a712441c827453f9f4a212a219c4d3086514b626e86548a57160c7ca448f8c4629e43078ae8891b316c57343558f922b74246835d0c22123a05ac189016a0d5405d4529824e2af21aac01504b902d6294818906aa316405a803304b200dc0488d2b186204121b3c7751fb90976019933f06ce0d54009860b04660972294c35522550d961b28055059d149e74181611b910d462658472861f373c0aa8ec684d709ac0b681631b450afe00d8780835716ac2d886aa82730c3c0d583510255031609c80f1224a031415f4351a24a0d420d5c1ab120e3094945847da17605f220fc78109ca02ba187c30f120e4a2c18781ab070e0edc1ad8c250c050c3e9bf830f08b50d460628c00861f030494581ab075a0e1c1db835b074a4dfc08d86fb00360efc3bb867b061e0c7407880b7180203141f2430f841e3d447c882870fce20ac23a83f30c0506ae19d81ab067a04aa163c2c70d0a1a1c3478ffa83b31a9489a86aa8357241c2a8928b003603cc07881d9012a02e405b8c0104ce11f4293817b25d604f42a0836512d20c3c20f8447229606ac35281ed06a106ae315822d035607ca293c0f1016e0764600847d04ce4a2c00d817f1d3214a41f68bb6854b000459841d9a5160a9400d80f301e2025405b802904ce07642938e150a52194c1a8452988fa05ec2a08b0e86a311f49758bab06a208ca293c0f3012a0a9407880b70052076405c928b00362d5c1168335213241340f9451b800e14661bb928c800f001c4894517800e2d9a00dc007003514560038c12820b001c0824051800e0142283c00719d9140e00392c689fb001c90d44f7800e1642272c007230513860038cee89bf001c5fe44d5800e2822267c0071435132600389d0898f001c58644a3800e28a224ec007168511be003846e891f001c4f7448d800e278a245c00709c911de003847688eb001c23a4487800e2d6a242c00715dd11ce0038a5a88db001c5b14469800e2e42233c007165d11860038af688bb001c572445b800e2aea222c007159510c60038afe8843001c4d44417800e2dfa204c00716e50f560038b148787001c51943b9800e2d221d9c007147d0dc60038a6686bb001c4dd434f800e2c721a4c00716650c8e0038a7e862b001c5964293800e11ca134c0071681098e0038b0084bf001c5c54225800e2e7a0f8c00713e106ee0038b34837309a44ef419d852648344f28263070e080c82c85c7037617445d68225046a06e40f685fb03ae0d448b186bf01e607c405d825f033907c64bf813b274d06ee0f881bb03720f620cec647086a19dc0ce41f1852648344f28263070e080c82c85c7046a36e42d780b903ae07c419a86770ef244cc178c9c9053f047424b8eb2853726bc0cb8ad0852f18ac926419d800e04140ce899b133e0c8c4d789a3135a134c36186e111ad06760038105033a436c5678a9f158a2b448ee906d10950a4e2e380b90b8e00ec898426d83262b3a131c203248a4192105c4e722e504b6096820b04d9090e2238760844b169c6dc41df8e4e1ca403241c38c62473a09fc77b250e3e1a049c0930f7504e61c5833b23b6070c39a85ef052604fa049c33d212239741d2835906b6024c0db8ffd203e2f0c3bb40d1800e2c0a049c38726fe42441d2924706b6034472e877701b6077c060833d012647c430184eb0d62061a049d09106b6491c9bf833d070e48540498f0f027225d40c2822509d628020efc0c108d2074c13d811b0df6373c0b4c0e31ec5034606d9091074a491c1c9833d208605a40e980d123b604e40ef80c122ae001c90d829b05e10346848835b248e397419e838701821a7c35091df046606e40f4813922ae03441214139867a007c09c87f883bf0cf4821864482d3030421a800702d22aa20e9c0071529066622285728257001c0508b79000e2d2400d8b7f20ba077c44a40a1800e028457b80a1154e04ac0cc823d082d066629e820111f22be41ae8ad6825702841ea8aa68143028409b8199000e006c1f281d3160214e482e823f111e22543f7878f0255074e003801b07ca074c5808007047e098c57f41d3800e006c0038b01000e244c29c88df04e22a520ccc137000e006c1f28007267a05a65818007081104de05081370332153c0e98325047e0a5c49092b9039a0b94579858902d10a5e11f92b915d21adc579423f864a09f4397860f090e06341a441d38a9e09f41b9823f0a76248495c8567098a2a945508aad05ca0ecc2f4860f07f6) (ReplayFast.packedGroup 6 0x1a9421882c70d0a0a140b3807b88de48fc037406380821f8478882610602079480380cb00aa194c20581e700c607a4014807b1252089c4f682c90571089e03b8227148614ec090c0f3084101d602080fb00ea01ec15d8120896b040425a40cb8196036a130c261060a3c42142cdc31b8e1a0c6e540cb818201043f085e300c616e402a80cb00ee00a4142843d17f612d423f844d0f5d0a16060913081a71a1434186891ee9032e14280e1050a032c0678d888197079c32980cb081621a40f480d30e263632142c1e70ca6032c205886903d20a143898dc6850b038c0648e488197032c14244bf8baa06660cc83f0897344cc0c9899e82e3061c0b8810482bf057c0b9815b1d890816102809501e504de09b8b7688af37bc0b08e9c8857149c215867f1b86058473e442b9b960584742438f81422aac5bd867316ed0816102838f0c6a0f621c7c38f0036081489c88d28347006c0d142a98bde14f40d14293852648fc43642899d2205846ec415d82ba269a10bcc45042e384410a8e22842f084c10b8f0a82172e6c085423d8e5603a2104cb23131107460d583d6834707440d184210e564ea40fd833908ae2c9c0fe80d1041203a43258503128a145c37d85490ff602a4154420988424ea419c8b2701a207ec22b81fd04e6068c1d08cf90c6225142188c830dc2152432588a3051241fc0e5848518d6049421541a3884208f425c81d327522c9c06884e1241207ec139872b08b603a43258ccb114a1f7c3c881a31916082405481cd0f86117225cc3390f7508f611e93a909630ce422b407989ba01e2253c60f0439115e61081d284a313e41ce825085d70e7417542418d820902209c72f0d862212201c4190a9a19dc22c81e108ae02f425743618a8a28942a08ba085e70adc08242eb86421b8c32a84a7110613e467142d185d6400c168901485d70bac380870d1ff10bae80287031fdd0b463838ff685234b2c00d42098c2211947ab42078e8612fc4d141f19212041209fc1350786044c2394135821a16ba03ec65323a101e619086c105e61c62007c05f027e003c09a807901e603c403b803b005101e609f800f03e20bec0e58125062e01e403e924f0a7a0cf419d820705a22b5437a888f0fea2674175899a840f11c406d407d827e003c210820701b601f44ba4079827e003c09a81f103d60bec02f80790052081c2a59255177e0cf41044207884200ec06d4079801e01e421080db00fb01dc19e829080f3081c03c8361001e07c409f81eb05f6493c2a592550a3e14ec5df81e7067a198c2ad80a30d4a110c03e4207827e003c0f881eb05f6017c10381f1027e07ac17d844300ee1a9406d84210a9615b41da855a840f081c19e82910a960826778855a840f426419e85dd041101e602f825d027e003c17d820700f201dc0f3833d04660a448b980a284130a44352854b0ab5081e06d8421249e152c92a851f0a1a2efc104807d04c20db2007c13f03d6479420982fb00be426409f81eb039a081c62984b1097245fc3f0800f07a647a470980db0841003e0078d251a72100c5e644b983d60734103813f09620bec8bf87e10c520f4a25bd2550971104e09f85e30bc217747e443a7840e2c4a168c9cd13ae276c4a989c4852303c49d441f1827e0bec02f81f12132452c788920b269507c60f5813f23ca116425b8207039904fe17d83a71e2204fc22c8bf103e20cf41838291275104fe09f91e7027e15b41d3813f05a20bec0a1833d0ef10a462a692b305210b462a68a1305f63c440f58ef10b6207c4490829185220f620f8c2fb028504fe1d382fb1e2207c4074872b060e10840a1833d0df6046c09f41f1874e0bec78882d103960c5c33d8307128a07c40a1833d0a0d0b4617d81cb062e140c18389a703e304940f882d109910e9e0f58413074e07322bfc3ab0bcd0e9e0f58206849b0e9c12642ed841e183c13f8f4a83f70304191809303a105a60fd80e102d107ee6e780e71be5024e09c80930841066e371839d0e420c7414590270fea066c2bf874b05da074c0fd92f48c630e246854289873e0a243a846098c120282317c775116118163028aaa8c57017441f919481d310c431580e904c618bc082936b148d18be074862f067a1eea317c26301d210c482187ba8c5b0cec3f18bbb00b6467a074c2630c5610c4074801b1712260a074c01b01d118ae13181910689186e00d81d0868b006c21042e787560d141734593864e2aaa2c8ce810d123a0a202c61b0209081e1038591080a164c6ee4629800217b2313c6e10c75156600185590d0219fc7b1462582aa058473046239cd205546d2462182aa368a30fc58726f1186e08e81708b1b16348d646058d861b1c5ca460389da01c22f9c33107460edc1a988aa8be33dbc33f8f708bdf14f400d45ed8a76106460345e9874e49e22edc16102aa39b22e4cda7029a36d22e3c10d155516ee0f981f905fa18a2178c64505e116ce24b89c91d6516be08781da815f1dec057421d872e07f410e86dc8b4b0cb495745a19dca380c0a78eaa8b2f19f42cb8fa30d123e722cbc67d0b2e1a0c7cd45978cfe19f22c9c59107ee37da2c8c207080a10041fa8dde880b1014201865e840f081c7d6840707fa3eba2c7c3f908dd16260c98ac687df233c1eb43e987de0fa4279458583262b322afc193033d15562b9935c826f))))) (q (q (q (ReplayFast.packedGroup 6 0x7fe0e58a7b038e2a940628af1090a1b643b2876d15e608fc56341cb818a081424281cb20b62b1c57981c7154a2bc482e889b101e109412241cb95ea081406284b5158e0c1c548838715e614e40e38aa504b214bc55b41c7818a2bc40e38af303962b1c1c29023066e09642fe8393074a2adc5488af50dc6332c45088a520521f7c0ff8a7b0a7232320ffc64b070207f413a824b0ebd072e12d81cb251629ea0e5c48504b60eb40e380c503fe1de42a78af315e2183c13e8837111e225c3ee87d7032628142ca8a9103fa0e5c984851300fe06b40e5425b875a071c06281ff0ef22bcc570831904b629ea18cc1c715e6031457889df1136203c44b87910c1a0ddc18c848483ff03140e38af306ee2bc424281ff15ea153c85e8ae113be183444b889b0f22203c12d8a7b06334ac4548827921ce2e9418b83290c06281212dc0c515e22b844ef88990f26225c3c887d70c1a14d41bb83ad090a09f42a1808b174a2a44247818e83ff071c06284b4838f12140ff81c7158d07fe3b981fe838f135c1028a7b018a2bc413e8373071a121429e81fd038e2bd450a864b156e0c645708193140a493c5768c790a92228c683878f0152096c25e80eb0c16091c8438561207d096e37092b3098a2484997853f0c16096c35e87148633081453d80c515e209f4242853d0c22150c0c987d5140a21dc47c8ba4838f4ae424240c5890a0e6c57a81c714f60314563877503fe071c53d839b15ea12140628ac712860e8455b830715224ad457985390a5e2a920e3c485038e430c21341c7863211d40e381ff158d11d623a84848633121418c84758eea109a18cc319084f071c5634319862e12141838a910ada1314552839b06320a44579431983fa2bd41cf84850d861df4576854706322b821cdc42714f60e6c6738ac6884f121482d8427090a495c563847500e213a4246894b15e9123606281c714f511d62429257158e0c1c548833b066a2a9455b860901421da43b7924f15ea2bcc292852e838f0e6c0e38af4884f1624502439b890a4ae424288cb152209c41cb820f091a415c57041c7890a153415d81c704e2135a10dc419090a15345788747075a48f457683631662024459c860b12fe4cbc34984b30c962a42062c3ad032609545028205096a03140c98a05075a0954242820515e614e4552847507362adc29784d6838f0eb412a8af30a720ddc1cc8485038e29ec2468ae10a76064c502924f15da028483d9035114222a418f9029156e3c5c21380f30d7a2a4403f821a838f071c25a8af30a720e640c98a0501e2237c55284c90c59071e9458af307322b840cb89a5091a14e426781c709b512360cb89a515e614e41bb8a7b23e6184c246808b0326226428c8821140a1e4c548818f054e0c7c55280b1156d12d65798747075a1214578825509a229ec41b88970fae153425a8ae10a86135e1838a9089a32bc4579853907321344548827909ae2adc26484db91be2a9226bcaf104f20c7c5788af306ee0e643a383ad090a146443e860d15da2b842a584b489a30eb4183825489930eb412a84c9099f064c50244c9890a0e2c147832f0c0601f225ac779217912ce05c8ba11672191c8d9448f891e04140878588891f153427690cf0f2e156a12bc08b1042074a129c01b04c5086e0fe880f0f7a1f6c873818f04360c5c61b42498492431a0e5c419067603ac05480b70166095c129883f0c8e072c935817d08a20a340fa448da3e6184c04592c4891717640404477a5721082130c6bd0d8e1b044e28261159d11d627480a088df021c562446b9292433a22fc7691161095622589a4842f268c0cb8ac4842309541088365042d112e0cb8ac686171cac049830a87e70fcc2f5443b87e611ba20dc3f30915101e1f9847688030fcc23a43e387e60f8a037c3f300dd0ff61f98fa885570fcc15541cd88be07321fcc4e303990fde23581cc87eb13440e643ef87fa07321eec3f903990db61fb81cc86cb0fd40e6435587ba0732188c40703990c3620081cc80f7132c03d42418a620902180c5db0b910b4e305835482ef0e640bb41a58d3e2ffa07ac1a501e90b3e20890b4859303342c742c787320c3215dd16f00350ae6938801a855312cc35a428586ae0d92130c4cf0345096e1549384847b077c2e541b58b5606d2113c2271cae03246f5422781c6446a0dcc99f0e5619ec9d489af044e07343bc82b7134618340dc83af04fa09e44cb8999033a267437189a509b6155a113c99f275215340c989830cf60c420b3c421204215ba0afc3e508b603440b3809306460de40cd815e82cf1dfc3bd867b0479057e1f287eb08b60c7414587830909032e101838707460db203dd22109ae1b0429883411066499a03ac48f091901961c082d3059e1af40d6873122da086a031ca1d0d99010603180cb008203c421040418b720104329854d226e102c2b3406380c616e402080550fc2032c132807504b6401c20d85e300f60192069c2c70d0a034c2f84121a26e0fba03dc0bb017211fc2f6842080c7018c03ac47101e6194c065900700f6112c20585670841018e0f4865303ce032c803806300f6108c20583f300ea112c2b3407b8a7610f40904075889a1a942188597058e1a14142815f00f5018e80384230196015402087e10ca6102c1f981e703d2098403a80630202113425a85ed0876) (ReplayFast.packedGroup 6 0x1b46fa80831bda056c340932f1bde22b46f5415b832e2b32041ca4d01b501b607380cf01c201b46c488cb0cd2056c994808282b717d446c81e107a101b6060894b00da0cd4098815b02d6455c06d415b8182005c303413181ce033c0708d8881ef194c0fc406d8df60384073806d1be5020e37d806d02d1020637286e116dd01b60cb819e809b3abc83e88b48013002477c8db70106011e0238db700123be40b7804c808f36dc004804700923ad4777806d001e3bca036cdb700923bbc0258ef50bc6011c75a80091df21c443858f01215e3c0a026cdb700da3bd4026808080db01b42068efa80a316a4028406d80123be43868f010e0e3c0c3898ef302b608ec75a85df0d5e01346db83e10b6a39bc01780f700da1e64901813105b6464c3678b2100a1056e00485e5074d03b603780ed0f3901360ba804d04a2056c6db425b86761912128c0091df2134c0ead147020901360048ef909a6132c23981751b6e002477c83f5009a103477a417580123be42488efb0e0e1c343898f031e023bcc3e381f282b7013477a80091df21034041c08d000901360048ef907de052c0048ef9009a3ad424a80818096001407182ab21fa01ba026c14b00123be4002804d02ea3bcc071806f01021c44780404d800a020c025814b00123be4737802f00da1e643cf90371086056c02680811e02120c20d84910df63c143a98eff01c614420adc04b029639bc017806d0f32437c0048ef91d6a125415540818106002459f80810f32437c81b804b009a162c24882aa809b0b6c184804c80a31abc02887f28107012c0a580091df23c0c82f88190e161c0c3d18ef31e020014041815b01c610820adc0c1003618cc322802f058a39ba041cf0300123be43838efb000a124c82f87031e0216a440a87fd1e0a0f6c0418945018203cc01d83d9084610ea041c54b096d01460d186d4809b423477740099b6e07540268efb000a00243448efd00a211c4707802d1dea012c2e0815a80a7014c486405188160752004cdb703aa00140268efb00123904066805105190116200882d0f460112004c1d5051a020c707825b1dde36dc12881d5000a013477d85c1009611c477e859b07e6002443082651dfd020e12d8eef1b6e094400281d5009a3bec06c802d08163bd42e0804b0106243477f879904cb099422190df0b760bec1f193351e05096e6db800503aa013477d85c30092096c70780d9005a24343ce831308161ff44338ef5080e0fcc04184290b3a396c77f8efd1e023c0c2ff848a84b7075412d828d88163bd212dc04d1b6e012477d85c303aa11c477e859b07e61e144304251809a07e20eac04d1df636dc0d88004809b36dc002804d1dea10441ee415b87fa20643d180e3121903b63fe843a80a71e143cc404d800a0a3475a840f01da056c0f58eef03aa17d41288f0300a61f3416c82e90b9a36dc0268e410eaa23641ff8e6e84a3103c43590b083ab1754423415b9b6e242c6398ef303de056c50984e9093e17b408240ed83aa3904002828d1d6a36dc07680cd08461d540978e6f0cf60a4a0eac005051a3ad4207890b18e6017425f8db70eaa04bc2d5857b1cde19ec85a8e0f0846036414940ed815200146db80cd084248ec01d80ec809b0a3475a804d03aa1f3c1898db7019a21b43aa8e6e8497006c3c08f04848b37fc7e983dd1f7d087e0878248843b2ca4512421b83262c7a0ffc54f2565072e5208740838f37ac2148d80828f45f49c489028113043c06f4073811229ec0a98ac7090a051c57992b500e62bc20a3c153158e022453d848520b62bd41c38259156e1b8c395814706ce430c92b8a91066e281455282e506fa0944297414782a62b1c0448a7b090a416c1c38259156e2bd457881c7140a0cf4895909115220d6429c8ccb0a5e22845528c19028d071e0628191134902260a98ac7018a269424281c704e6072c579838103fe086c578808915c214ec15a8af5073e192c37e869507ee23e40c88a048437072c06289a5038e09cc0a98ac7090a1dd48618337001a0b947c241ff83962bcc0a98ac7090a182c307861315e22b843ba92570a8e46e428241cb82a62b1c9658484838f054c563848515220e8c0e3938f15e5071e0a98ac7018a269424281c715e2064492b8a04838f183c06289a504fe19ec1c0872b02a62b1c54883a30a7220dc0428191112e226450287d70f26408419e821f031e2a9417282a705d9054e0628197134901ce06289a5090a01cc56e87730c2e2bd4305925d15c2337c54840c5838e2a941228ab7051607fc57a839d018a2bc410e8af3039629ec307821b158e0de417292cd063a1b8c3f787f70f1e0bbc1598ccf02a6041c2628cbf140909160628af103fe2bd410e8af3039629ec307821b158e071c2f98a910c9609d419882e50c8a3df41df83cd1eed087610d8291158d086e0e38aa5064a121410e853d0e46072c53d80c515e209f40ff8af507320eb40e38aa506f20ec4402880b204e1e4436f821b15da2b844bf8611174908760628af1038e2a940e58a7b03fe2bd45798399117107fe0e58a7b038e2a940628af1090a07fc5488275048a1d943b68af3158e183c192821c848b12142a781cb14f6071c0628af1217a2b843088245158e01cc17286450c82402a122c0c515e2072c53d81ff152209d40e38aa5090a0c9425392b915e5)) (q (ReplayFast.packedGroup 6 0xccc1dd8551027615e431f91cb02fa0d5c0e284a101e647a4008401ba752006c19a80ae80fb0a3c03e40af87760f1c3bd813b02fa041c2628247015e09bc1d783b904720dac20b4247a75204ec0be82472175078e2d582a303c617ea151c5ab20e50906151810505660bc415182b304820d444ea89eb064213341a189ca86a3416c21042f18686125a159c9ab1346492c44c87930c1a09041c185370842265c0518641011638ec0c7876d0b6d0a8e1208ce7135d09061208249135610848618339062e0acc4d18537133a266c151807284830acc1c18105133a1b8c12042b3849226ac210877519f20bc419990c2849309241598351133248244cd89a3033a265c56f807286a3268c1c1824915b20acc44b87d70a86270c4cb42b393460e0c56c888f204e26741ce8c6e8493268c1c18ad9111e409c12482b3134e26844ce42b38492192c32389a307062b6444a878f084212ec15985fd13310ace4ce899b265e1b8c361831d0e2d0926325864713460e0c56c88950f1e14dc21083511332482425d899b265e0acc124810485670c9c1594351934e48241a8810513361b0c2194351a412269c4d1860d0cf61d1c199899913363c6c37086c301461904103835d0b1a38da109c607025b00ec07940d99bce3edc0d8812d1f86194c303803b01e600ec71280d91e1a06c47e183510386265c1098f5a86a3211c2e881e0825b379c0d8812c846b08d44cb42a382264b5a138c383043d06fe0428420832b12e4082414588ba0c8c361891e825b42d47e1411989ce13b402a8119140e041482b86f9141d046627684e7140e13b4082876f078213b40829057098a0804507849100aa04645228a5f14620e6488541198922015423c8119145a292c0df8144823306840ca8a34814304b408c8ce7014209c20bac4fd09e205d4151835112c509c6039844507f61182096c67b01d1046633d80e9025a0464222412d82324ea4050853909be0da428a8cb1025a0c8c138830703a5046608c836686d31b04039436799ce31dc026c4e50a720f941b38239090e0a2c9d491c100990d9e0a9811325ae116a1aec2d30c82000a1a1c385066e408c0db9383055a4482195c6c11359076e24d814d03b50c96192816d02c6365a192cdc102c239e218cc43d0ae10c4e018890c85ef0fdc0e68ae685df268c30689ac85db1b0c1ae41098062042491a42eb806204243f442e9894a13d216cc78100364ea216bcda9029a365a162c4570d0210aa15aced902aa37b2159c3f90d86313a155c6e109b1094e1298420854f064c56442939afa10a46f0421d8a76087459c88f70a5600541f881e0852313a41dd428d80c210b213fd0bb02e109d607d886e810302044ac427384e605840a68dae84e7188473341c7838e37f2132cfef03623f3212bd133133d08de21092090f75088e67c93a683cb088c218412da75204e49d340a183ca4e9c9d4801b078e028412393a72752079400d83c701420ea432786f10dd604e411b866504ae0cbc14780b919a64c2c1a1812d06a61e9a12bd23104c6095c9424237886222cc3c0822389ee19042638f7a83cb4ea411181e5274e31dc0954223803607949d38237025507969d380b1274e091c9d3826908120cbc00d8417075204e43278a7503fa088c0d6912501e603c40f7807703ca1cfa12cc01b082e492c44b87d70272150c53a4247a24a091c126c0b301e1091e41f824d048e03ca126c32f02f9092609d824c8483352c039423b87120eda0edc4dd05d5051e30d81db0766051c1b841db87ca04fc11d84fd08d211b40ed853906424a0211dc1910842094c42b845a8463191409f811d09fa3a420bac645027e0474751414788e61b0429c83c3027e4b0a02ac05509a9008e01180191221015608282b70eda283c02a8773140e283406283830482314412440558eea01543b98747128a28341c18a050482092408989fd020e27ec635832b05ee329202ac05509a903e60428130817f09640a14055820a14ec2a690cf0382015405f81430be6051c59c910d126214ac8ad910f03be47f405a8448817f0154082853b056a15340e0823b0a76051c59c821d05ba078498d80f880ab153408281c104e614ec867823b00aa13cc29d90cf02ea016405f826480ab08ec2a68105038209cc29d90cf000205d402a8369070e08c403b922684e70c1c21a8143020a14ec15a8a0f0a9a070411d812504e6036c4e1814684e72654362899084cb17b4080814084a314ec07880f300b202442a684190312497a11dc143020a03cc8928091031204042f6835704b1067e357924880c728740318a2282eb153420586d2826307f413a894081cb039434781b100de48fc20340e19c4e35fc1888e28819f04c419e806d009e036a041c093033e033c04181750f75033e04187bb01260ccc0cf912b077e075c9038353019d01b6060806d09da4ea403684ed012603840cfc32304e6074a070c06d09da020c903819e810710c413f81fa80db01b404180e1033f024c191827f04e610c40e981758bfa0cf41df876b02bd0386036808301260ccc8e583bf06460d4c13981d303ae033e5b4895a810701b492b80e7019e038403680c1067a0efc3b6877301b636245268ded010605a41e58df10c0a0b5c9b08bfa82d30cf407b40838d021a2c6f78deb16d206940eb844280db1eec27480e101ce) (q (ReplayFast.packedGroup 6 0x1c0eb802b0022001c2eb88468057006c1a28011000e07ac00484310462047409f84fd0c8a36947518e8702e6128a004c0070bae0044004804d03ae00aa026c5ab0bf500ae004801b084200ac1998011000e175c07880f3108e013a021c46707aa0c2c44a883312360c52015c011086200ac04984c68057001c0f580110036108415f81e90296175c1258dd11ea600c4037879b213a48d47c288471eda01443858f868013001c00885d700361084004802b068a1ddc1d2902103d6010c18390988087007c00a805f0ff100ae72e8009804a002406886d8801300ac00381e90126052c2eb85e5002210c400d84211e224264263804300b60024095829d057e004421884c700360d140f28dd11eb63944211803100ce01943cd879d213a1ff40d782c90f1900ae00381e903d616ac04980250296175c0088431003610841a2802b0bf60afc84c84c707d637447a98043001219440848f848057004400d8421057e027a003c007014202c4015809306620cdc0a3402b83a600ac03280110862006c21091c1026100ae19e802a800f02c40508317002210c40688007098e01349d392310a72074c19a833b0c1e146c0fe848701060ee2026c31700360d140264007814203440588317002210c400d8345000e1274026cacf010a046a003c0a101620c5c00d84212516004421880eb000e4a140e98279009903ae008843100361084134840904b24e9a068c01105b1027e1d5809e8163006c1838420814302842d381ef01620344075801100360d14295810c81d7006c21081ef01d60282086c01100360d14697867512621804173895b0049034600d842103de028406880eb845a03ca068c0b1002210c400d834503de06b413192311766074a058c01b084207bc05080e9059902860f7801b0842028494580d101d2004400d8421057e034407581ad00220a8c9d380110862006c210834504c648c45d9860f03a63e9c7a08281000602c4170848681d7104407540e98022006c1a280e881d7006c21080d100220d1407980f1009e4e9c074cc09077d034605085ad003610840e480190a3902862d68011003610841a280a101a20efc3bb83a5076e0e1435140d18142004400d834508420afc18381e4814316b405080110036108415f8345254203440d3841e81a34a14008801b08420afc2188345004a01940ce860d03a63dec13c84448143004400d8345271641aa008c0a10021020e1c1871f0441004633d80e9010603ac22e801108b6034408a867b01d2006c210888f112a409c3c789a108c2043423184d4822b19ec00880e907060094068845b07ca066c88840eb884619ec00880e901d622543c7811501260434082411581d6223c33d801101d20e0c012811501a2116c0cd83e4822b0044012838501d622543c784230cf603a400d8421021a041419c811520410436068845b06d214b403940eb8cf603a4041c3691e2d004607592090142006c1a280eb084217cc0e984e102a60f94008808304c6043408283330252442c230410d821a0512041c4e100360d1411281bb05be097a008c01b068a00440ba80eb0742006c21080a102a60ccc8928745003204cc157861f207e072482084ee8023006c21083630022047409e87448023006c2108083002104a6094801082a7270c075c0eb088904a609d8c2481d703ac05080d08237006c1a2857481d70eb400d83450e8e1dec21080eb0d5611c407940eb81d6019423081a102a503ae1d68747004a17e405793a6809b14d42808430804b4e9c00d8421068a04e43bd8025009a10c4075864109ee11147bd827d064503ae00d8421086204e41b1808301d60c5c2728c150122384c2638b831eca37441ee8f5a81d7006c2108139010a0c1c263408580360d147a9833b04dd013600d83450ef60094032804d1632006c2108139068a42d40ec892b0356190a026c01b0842073c1b1804d182a0cec04880eb016619c40148d272605009600d83450ef6052c08d86fb004a19ec7f38e0b010a02342778ff881f340b400a9176810b100491f806e804b006c21083450ef604e4218811b0df63e1c7f380250d1e16ac80240838f8602cc09440658036094a012c11b00361bec7c38431068a1a1c346855320f2000a00dc7bb0036339c2b780d103f60dfc03281d30962412c33483e504c64174447819b08b600948e5406583f60dfc3dd80850ade020c06081fd01f2068c1c281670672098c1ac853900ca041c0c78c8f090903e60fd81fd0f76006c67384e1010a0344390856f010619ec1f280f90d760ccc13185390d860a8432282b081f303a422d85390a5d00961a9895a80371eec2b7801b004a116c19983a1037d00962b78025053a140c16d815e80371eec281876701f2009414e845b04c6121400d88cc81f315bc3dd8333074a140c3b38431018203e48a781d2837f1b5c3dd40f981260c8c13181bf0261009612380c105221cac012856f07ca0a442188093096203e4191429187ca068c1314247875a1eea0abc1571ba500f60f781f7007a496a11dc53b083215341b188cf054a024211cc0af09d60eea11bc90f05ee26aa0e2c1890051056e997811382b626aa057c2910021006e1f2811300e5004600d8333074208ec008823709fa191400884210106006c199813b1b9a05f427e86450842020c049916701aa3872008c01b0126) (ReplayFast.packedGroup 6 0x47c0108063008e009430281b582be1612012c03101e20304215844d004a012c486879b213a09dc014ce7d08221642012c1611cf50086005811f036a09ac07980f1029e01dc2058411025a1aac3528133016e046c084864504864104010833f03ba0bec0148189088e0b7c01282e518d10b7e32280c10c4a012c16c82e505990b6601887e90f820c4a166c1611ce50ad60b0816d1d1509ae16c811f023a46e408d826b029e191417282898512058c6d2426b81e2053c33d800b023e0cfc2fc91b905b61a9408d844d0c8a05c41728de31bfe09ac2e0859b05f60fcc6df911d10c109ae0f88da4836b047c08e867b018206d46cb840b082239ec74084c1008e090e05f9006836b46e408d8645036a0b946e641b582c2053a05fd28b13d9002e08f811d029e03cc15a80bf059a06d4005811f01e209ac1398077067e4cac02c802905f2040416f80b70ef204cc37682430a450b7e70381611d6102fe166812b023e02fc07882730356094403b81430c6e0292166c2cd05b304248dc42cd823e09ac139833f05f6008404cd007013227b215ac12b023e45f413941b58256047c0a7817104e645f4078814f02e209cc02c80f300ee0814391800b00520294080823682e3047c08e414f823e053a05fc11f00c604ac08e826b04e60ed405f414f8232018a027c2cd009e053c6f08ded06da37f20a7c14f03620f747de414f9f9e18547d8409f836a05c2036ca0b00da26aa027c00b056a0b6416f814f009e00ec1708607013d0b8620c80a90ae60b2216fcd490b5619ba0a7c9b905b20ad41f682df240242ec15f90b51d4a053c77042dfa16a027e04f8fce85b30ad46fe82cd8b560f442d58619009d0ad615a82cd1bf20c346f642cd859a12ac16c90bb04e60afa16cc2cd093e2f440058236859b2f4400582c913710ad60d882df056a26e400582cc856b0b640d884ab05690b7e0d883111f950b6618881b11f9606c400582bf1a520b6416ec49f046d0b6600582bf059b34a4164c04f046e00ec1eb85870b06257c24042bf820a04c44dc42b781ba268a02fc05f1bca06c47da42b39f8606c46f342b18252075416542af855e0ac46f383651be90ac604683ef1f6d0abe7e68dfb07ba3eea152c5d500990a862e8804c853b2ee40d885a0852b058c6ce41f182c205346d8419980ba06620bfc17f03e10a4625c891c85031b8414d41c5a5a60e8481241b9837226b20c0c135031607140c041218b5604820c5c0a90316418a0fbc135009a0a8c5e2404183ee01040fc40d986560952003c0d9000d09f6844800684f3463400341198232001a137c45f000d09a6235800684c718bc00340238046001a12fd271000d0946128800684b30bcc00341ff83fe001a129c403000d082e10580068497151c003424786c2001a11dc8f3000d08e68a08006846f17b400342318c06001a090c121000d08ae2858006844b495400342238ab6001a110c2dd000d087647e8006840322c400341fd98f6001a0fdc295000d07060e0800683df23bc00341e991ee001a0f2d2f7000d07862b4800683b3078400341d7a09e001a0ead2b3000d074e4678006839f22fc00341c98402001a0dfc8cb000d06ee2be8006835f0adc00341ada17a001a0d5d1c9000d069e82d800683472e84003419b90f6001a0bac8af000d05ce861800682cf4ae4003415f95ba001a0a9d057000d051e5908006828b4a7400340ab8156001a09fcc7d000d04f689b8006827345bc00341358a96001a099c561000d04c627480068257139c00341298a9a001a08fc4ed000d046e3b78006822b1da4003410d8a9e001a084c775000d03be3b9800681db1db400340eb8ada001a074c56b000d03462b28006816f158c00340b18a7a001a054c53b000d018e0318a0a814315fc003409f811a3fa2049c47f0455020e00384190476020a042c0070002153429d80b901de1e22041c0070a76233c7a4844080c7001c08280f30476001c02a810500ce01bc079809901e202a429d843f0872034c323844d017202dc50389f900c602440c4808308aa4d2c33584f308fe1872041ca0f0a921e1c4fb406fa28e001a033c0f3000e041429d90cf000e041411d841109e501960ea800680c719ec082809900c5017e1b686151be5014600384190a76153410e836127122ca42959348809f2ce40034043866e1de2015c15d06b9009608f85228037433c0034011a2e2001a004c2f7046e268a003c0250012052c00380110862006c1a2811d0c8a13f409a8ea71d0e1a3c74f4025804a1d74004c00909a9009619b80e88013004400d834500124e34004802b004a0d4c89540258012006c01583a30842004419e80250dad00ae004801b000e0044218834503a6010c19e8e5d03f21ddc0d683a5076e0dbc015809300360d141a4834f07aa0c2c14582ed063a41da021c01b068a08e40e98093009e010c1a4404f8012006c003833303f206b40088431068a00ae5d98262804b02e433b8fc680130024049801b004a004421082bf0db2004400d8421057e001c2188345098e3dcc13780850aba0cec5e5870f12621b3c7c240098036108409c80110036108415f8007002210c400d83452652079426384231ee637447b280ed0361001e003802b0012051a003c04f000e07ac074402b80564824015800901a2088a015c02b009f00249d3402b9386)))) (q (q (ReplayFast.packedGroup 6 0x21400d811f0002011401e80a90746016c00381af2042027c1da8013048e080c32982328027182c00982370206032c01182e2813f02a478d863f0046091c1718236810b4ca41d1801b023e001c02682a10bae41848954045807a006c08f87ed003e021201ec0070036047c9238641005701d4027401b80360ccc904818704ea061200dc01b074e0cf402d8187051a061200dc02b0666061c00d85ab007e04f2015c03d0bca016c72e80ef067a01c40c38185128a01bc04f80bf0056491c02240bf80b606ec00380cf017e02043138383179e0aaa05fcdcf01aa032470f8e4f006e44c201ec05b043a160437d8187030a0c249bf92090079016e05f800700b604c411281f680b70cf4098818707ce016a05fc33d026201bc098827f02624792030c0fd223100ae0778109037600aa022c11f008a01840a480fb030d0116118811f024604fa020c47b09e500c66d980031d720b64187402f8252088a016c1b1005a00bc75c80db01ae38fc0668044805f02fc776859d0362036c1f9870f0b863b340f38ebe805b06c408f85e5005a00c40178e0d1d7239ac08e82c10081036e07188650ffa10040d840d78b3e093c1f98ed10b7a113477540bf9b66179406d82c31b6606c408f80d7023a02fa06dcee30362047c766816d01af041421180e51d8d01067718ecd1db61c3c7768ec70d1e01041a68ecd0e263b7c73581631db636cc0be81b10232282a020cee31d9a3b6c76380e7075e1a3c107822d050e000c3f2859b10ca2ea40208ed0817f36cc0b08e6a815f02945f990a6814f03cc0a580a1814204ac00580af00760f640538143065a0a1412840af97960cb40a140a189e603748814087800e041408c81d4810706cc2e286f6804f04543328e70800f001c137800704c6020c01380c1023e021c56885490dc2097c56780af114220f43a486470472028422540afa05240bc12a40a187b60c6a043c083032e009a041c007010e098c0418950804f009c041c00701e603c42fc8083089a11c43524027800e09bc05080af000e098c01340af815e001c131899f03422692057c08307b6001c0508263159e02bc4fa854902ee27a2057c26f000d0286003811b0401020e003811f05a9001e003808301d602bc1d386a1039e036c84f80a0815f021c003806f1371028615882110469025e12280970c2a0db46f840979bc606c47d94083800e021c04b80a1074e020c07540a189f60e9a04bc08700de0ac400e83f10b064d4a043c1350262075458c83c5026242d4043811505620f4c0df801705a207bc3ab819a810f2c641e89103052e2c6405783d1173204c4158820716320f1485a813105a2042408d91030562025c06c8217039a021c07040979b0638c41888e3480b70e9c01f8120804f27ac4ee89f5099611e44824007800e052c08f82bf000e04c408f81af0106284c32981f2800f04c401381c9086a047c00380a902a606bc12181d902121a7451282810076017c30f83d6800f0b3c013811f07a226cc1e290bb2206001c02d836d036202fc14989a280b7013c02d81c7056e360202dc0e307ba268c2148e20800f0af408f8131000e18546f8870100b602b2003c11f02623ecc380800700b7016c02f4083915a085202bc0a10c4d009e08f817b00ae046c01382ba80af086c079817b012e047c06b80a901e20004098867b0ca6084c0e883d7087e10e40b8808302661a9410691250a3a060c29180fd02fa0cec1c8805700d64c9a121c1af115a076210dc11f137e03ca0bdc11f0595006605482c908924a640bd8019002a155210ac419025232140ec41dd8a522be20dad103224604a40eb8059007610e41eb81830b0e230a0c7c12908a1017e02f8fd51c020f747e0417b886e26ca0b8c03b07ae161c887910301e2000402c8183046d037621c813501e2000402c8318817f0db406e8d7c815b02fc15980ad07ba380a05fcfd71f6e18546fa40ad86da0aca01ac11f042600d408f80f680b7045430f4035823e00d416540298052016a050c6c10dca1b845b240838212074201ac11f0ca603cc08f8a4d01e6025c0bd80f102f204c408f8607137e0f5c01a833500ad016e098838e80af160c5f881f300b6110c50990990d4a015c050808080af030402f8ee31d524004700841d1e4100d602786890d1a034c6e383dd06063d52014c00b0052034c329803503e607e42798047866a4bc201ac083059500a60058212804b020c279402185b20012005c11f023a047c0058021004a011c0788063015a02fc6e18005058a36740148171006a11340f587e91bb636f43df85cf00ae1e1205fc68d0d1210446e340ad823e018c06085c71b2e36746ca85a3042a102c2088d9b1b422ea443287e503260a1a023c063023a011c0568171031e02fc573418f8846401a0b8c68b0d1a37aa056cd971b86371c34485c6808f02b40f6925b040a1914144860500521a341924029852a374a012c243023e00840318025008e05c401485c71d0e06d4322402982c200a209bc15502c2397a023c02502e203cc03f811f0042018c005812b02c20774555804702be081409b85930a660dec10d818f042a2632023c11f00c6030432282cd05b2012c2058e96804b047c0108063001604ac08e802502c2018c0ee860502be011a0eec0f101821a3400282c505b211340258e94808f2aac3638136804b) (ReplayFast.packedGroup 6 0x9b2002c069003200142f280ad003600d408290bb060100d65ef85e5006a02b200dc0190bca00040d88d350036006403840358032000400dc2dd09e500160028e03216a0014701806917be000400d85ab0081006e03480a9003201ea002c069000200fc0368d351fae1d547508bb9059e01dc7db80051fce006c2eb8c7f1e75006e03b8847006a04d40858051098500160008d35059e01dc7db85ab0032174c1518035026a042c25091e90c0e194c7ef801b1c5a070c00282190fe6287c50c86c11fc901de05480190baa01dc174819923f901b603683dd00d200042d590b50106346c020c01903b208dc15080410351020e00c90b5015201ee17480e880ef0a94054869b24522892036c069003201b4038c10521760a72036c069003213cc6aa80ad00020b72034c2af00d201b40388fd7011a380a038c311061a37d2036c2af00d209946fd406980d204d406880a9216901a60ba80f880ab004c02a403f9dba06bc075803f1b6a06c485a8ee4807f006412c84111dca102c7698edd1b6a038c180803f035e401c1ec8ebb0b6213043448ee880bb09044e9405b832226ba01ac3db006a090c85a803587b600d41d340458abe072a013c2b903ca001c02289ff159e01745628535004e29d48f9808b113203143c9810f2375009e02281e500d22b2403682b1004e2b4402d839d15620e7c5458347159e001c4ff82030bd2099c0628111153e074c28687fe80d307940228acf0562009c568805b0682001c03489fe80db079402282b1004e2b4402d839d15620e7c545831717c501760f280450562009c568805b06822b3c00389ff00ba2b24034cac700bf1b84284807b02a2307202ec20b0561016e0f28045159e016c56485390562009c568800713fe01744478895204e20cc06286c109ba043c24484ff0f7101760f280450f162b3a02dc2b1004e07940228ad120f622844098acf000e27fc0448ac6808b001c02281931419011602d81e50562001c1bb80c5034201141128135010e0ca44648c1c80b70ac401380070326283a028d2291655011e09b82d6808b0a9c503403d959e031410f82a6806b00642794033831200cc048825c805701dc0158387050500ae0098077005602946338035077900ee17281f10c4500d600983a122fe0c04082402b877a0d6c2389007046500a60ee86fb010236ca011c01900dd007e00c802b207e00640038013004605140548029003e401c15880f3074e11c4038831700fe4ccc02380d315562af4145872d15e100ae00380130032008c0a280a9003e401c038800f03e500a600c80f301e2007c1d3803b049a029489c900708e218aa011c0190695007e00c82b101e6001c00f81ff025e17da00fc0190026001c017401b84f209f40cf4019823e001c00c82a1054a076485a4019823e004c003801901e601fc23880f7067600a200cc019023e004c003815a8033001c08f801f006a002400081310032006c0d781d703b2462c3a987ab046e02f412e401b8032004c00f8035000e047c00480010262177c00d8129035e0fc40c5801500ba07a404e81a3044e044c8c287531e1e06e200cc0130262007c01a8951000e047c004800100320a046a8803d00bd0066009801f006a001c08f800902ce044c1fb845901b200640eb8097002e40ea00cc01301b2047c08680010262284c329801903ea096c6a7401f823e00040988d23003e00f40a5811f057e007e00f8faf023e004c098802312a20d546f58653220626cc1e880051c52013c2cc821900563f545f882db018e3cd417e801f023e0f44098802b1faa2fc401189b3009e194c00291031c5208646f58faf002625441aa859905b6031c79a830908f900ae08f801f078a3f4c0118faf002604c44a884991dae05e43828f8880473ebc08f814b01823d746f580f30096194c23880230009007e0988d251a4608dc0ec801f231606ba00fcfaf023e052c6f5804b0ca6001400f8deb018203cc7ae847100470bac027401f823e04c4009895103ae348c69282371f5e017c140849904a63b5c00b81b503d1006e257801f1565004e022833d0046006c08f800700260434076918724821914172838701d202a4004864100ea3f6a009c0691386011400d811f00b6001c009804d054214ac027821500e9004e015806d008a0cf401180130036047c02d800700a2002432080751f161c247e7402b808a008c009801b023e016c003808500a2021400d805b023e001c0228083005502164e1806880db01a402280230026006c08f805b000e270c02880aa80d3016c00d8023010a1bec03485e5023e0cf40588007029639749d7863f013e3d8c997806c81630cf401180130036047c00b80b103d205ac8ab40b1808a0cf401180130036047c0038cdb015626cc8ef40ab8c8201d4001406980b6006c37d8023010a004c08f800701564c6c00b80b11aa6354403480091fa901a60948237083201a40f440b18036047c02d88d9048602c2055c05b00361bec042811f000e02ac02685d503ae02c600d8045023e001c0269351004600245ab800300ea4d841728fe28157016c37d80851aa635447ea809f8046004c00d811f000e00240eb822105c1021640488ea808b02c40778010807b04a400c4023867a006c08f801300b60efc0768169034a085416540138746001c00980ef24ba4b740d780aa8027)) (q (ReplayFast.packedGroup 6 0x4c24b8016803704ac255800301de004c00d84970486005a00dc331070a01f200bc00300262724322811d1d4d001600180070256004c67c8005095a047424b8eab009a175c00d40118022082c9048129000627ac0098a0f13960c9c00b40118252000c00f8003134e004c507827113d5003e00780110252000c11d8013141e2754190800b041627ac00bc017003f07044fa4017800e000c0098a0f13564cbc472401180062734011898b002e269c093800f13ba1b940b38acf13ae0c8400840178416001c0018023001e2774104898b13564cbc4eb847711ca2b3a007c0030052267c3a380130016082c00080030252082c20c806f003e005c0f485bf22ae1134007401f8252001c00184190152114c1109205093e0fa451285210136007a014c129000e000c3a380a91356106403780290016082c000932f0056114c90282a509523544371899c805704a420c80a9166202ec05a82370ae611ec0ec83cf06bd00a6001806f0032095a013c0031359009600183ad00460a42005c00302ba002a010cd230ae5007e054818080370cc40e24015803249aa006c0190309001e00a800d000e064402a40078006001c148400d802a001c00f801b002a0034003802104961052010c1911471007e0fe91328037065c00ac003001a2674001800703fa0a42006c003002a04240b981c9001a001c19b811d0b6604a40038015021203a40548414802b006c0cb8014803704a40018015063e0724003801b020a26540ea8153098a283c37185571321006e0c980158036005400389fe802b0054039401b8006001c0a98194802b072456786c103b62b42008c07906823072007c003083204a422980bd002a076400c812b07ae06bc148810901da3e32005c00b00060154007819118b9003e00188f48017000c009814300aa1bec7638edb0016269c6d9800f09a63b7c2088ee30d1e00b2007c3f909e63b7a005c0e71db5000e00780110006007c01981050326002c05b8026801704a40018139003e00cc08280f101e600ac0054011804a04a40018139003e00cc08281d301d204240c9800b959e0e0c01e4003801603c405c80f3001e000c0b387250066449400f85ab0022050c8be915f0282040405783a9031203fc2d280410c8a10bc07a401181e6003c0018167003e00cc0828011006e0254320807504e5004600585ab00660f62005c0f1017202cc079800f00061c9401991250042002c00890990b0604b41ec401181e202cc079803300220cb45dd81bd01490046019816701e603c4059802101721c9400f8105023a00c404c8c310c8208bc114806b03f1002e07880b901e600cc0129125003e050c8be915f028204040578be9060a169417a81890082002c202400f804a04ac1f3801b04d1000e00f8033020a000c07880f30166003c0088c67014a45f41804011804a00cc07980f10166008405c80110a1e06ac11580eb003e04148928029023a002c180822f045224a40a14029977606dc1968b5f1e22063a010c1f30072008404c400f800600d4075400381e202cc07980030ef20814019812d0149000e00f803301de000c0a1800f13861902007c025003e000c0a192090066002c1988404800703bc079802908e203cc03f801f0066041401892090df6003c00140318066009400f811d001605fa007c10511d6015c03988eb0a66043c227862724ee46ea001c0f10ab2000c187844d0d1a003a014c30701de007c0198105004a4494060803b26a2191449391ad24120774014808121323afc0b680491d9a0b0c018403b803e00cc082803b241207745788b0715f21b14582403b823a00ea019c025025207542058129004a449405480f301221064019818f079200fc330865b035208f414c403f804a449401980f3012210640c783c9007e02a40498454807f04a401281d501e606b489280f10832063c238800b007e1044034800f0066007c021872302be08dc030804704e61a342c240438ef2010c9af404184523ada010cbf70149006e02083a70b56006c096813c8037006c01081d300490086012801f22fa2c9200dc0f1074e16ac0128b3f03be0aa402c8033046d003e00d800f1bd201140ac8020808b01140078daa808b006c0078de90042059400780f101e60f7c6ce4041844a475a010c01b003e019200dc03f001e00846d580410036374c00f814d1b3a0cb408e4041862e055c01f401b807e374c012812b1b56007c0a68d9d00361bec6f9811d066e011200dcdab029a36740b392191be2059c07980f1003603b411d802a8043008401ac4110049008600f804b01e5003e01a801f00ce014400780f300420104025c471014101060f581ed01e603c41ef806d0b9e012c01280c12066014a010c06300a2003c0b08e631d8603cc033803500960094060847100163b641608020801f0144031800f02de3b52007c067074e00d4012800f008202a45ea4041804a007c0e98142801f003c16d82ff008207b481940418182010479980c31e710106025802501820102036c1611ced01a623880a680cf01a4033803f074d019e00f806700d305b40318ecb01e203cc1ef82b480c70554028c03f01d6007c0318105074e1a7c0ec40418aee423201fc14f004900d66ed8025003e03c40798035029e0b54031403582aa058476783df1d29009616582b1003e009200dc0c50d82) (q (ReplayFast.packedGroup 5 0x1400a400780de0004002c019002100060058055003a04ac009801b0002007c9978017020a00ac00389f9000a3d7200fc00b0026006c02a801d02564cbc00b81050152075c20c80070002008200ec00b00260192003c243000e0a92001c46f0005006e0038a0a802f0fdc0014015800e00ba008d1330005003e2328002801b001c566400b8322000a004c1970005001613d8003800e000c006800b01de001400489ab0492003400580ef004d002e0948003000a0034009810500160784007920900ba0c8400884dd066e3e62008c0070252000c006800b03c2002400280111355002e094800d038200340059209001f000c00689c90c8a004c14f400b801e04ac00680090e8e002a007c129001a07040074011849227a2007c003000e00144d9800d1356013c169932f001a001485a8901002d0036001800d04ae001c0948019004a0026001800f000a0024009805b0209003e0018007001246840768005001e265c3e486410006001405189a3011638ea007c1a70013000c00689dd000611dc001800d0012003c4eb84cb0035003e001800d127e275a004c003000e003456789ab000a268c92588971046225441980090006003400789c50036001c001800d159e26ac00289a324962254419808e801f001c001800d001e262c00c8acf135600144d1924b112a20cc00a8107022e275c59280df003d003e0038003001a2b3c4d580051346492c44b8823112a20cc007800993ae000c00682610011003e001800d03f60042004c007000600144d18535135618340048d3e801b003c0948007075a00740038003001a0eb400c89ab000a268c0a38375135a0bbc4ef8535112a226c419880f0052266c12a80d9005a25444ab899d072a0c7c4a688d100462662016c00720aa132c0c68e31055a38ba014c007000626ac00289a30032051c4d689df1136203c11f8425132e26640ce8007000626ac4d680051346277c44a87ef133a20ec039402397ba265a00ec01904450036094800700320eb41118007000600344cd807f003226ac00289a3028e26b44ef88990f263abc039400d8676000c0118005075a47c400e80a3001a0524014829b03f62402014c129000e0eb400c80258e8e088a011c003000a0eb4051838b23e20074147832f04aa414c006912f225a049409d8937134e0b1c14d401f87ce254200dc1fb12a1003e0018005075a0652002c0250006003c002899e8023269c13889d6800b08ec09480030382001402a89a70022270c0018997000626b4003800309a61b844d583810826017c90489c6800b001c00189ab00de04ac997800501de006c003812b0662078c90480178006) (ReplayFast.packedGroup 0 0x1001200340038003158a003c0028acf070633c2002c1670002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35784 : (runProg 6 (evenMask 217) (s35784,get4 s35784 0) p35784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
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
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h60 h64 h68 h78 h79 h80 h84 h88 h98 h103 h104 h106 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s35784 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,Z7840,(R u1 Z3 1)⟩,⟨(R u29 Z1057 29),(R (R Z4927 u15 15) u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1835,Z6082,Z1835,Z1835⟩,⟨(R u113 Z2714 113),(R Z6872 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3858,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1222 u20 20),(R (R Z5218 u15 15) u79 79),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6372 u104 104),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z2844,(R Z7232 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4246 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1400,(R (R Z5305 u15 15) u79 79),Z1400,Z1400⟩,⟨(R u45 Z2303 45),(R Z6570 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3054 60),(R Z7509 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4731,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1509 29),Z5746,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),(R Z6725 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3316 u124 124),(R (R Z7684 u64 64) u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3674,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1119,Z4965,Z1119,Z1119⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6142,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2768,Z7003,Z2768,Z2768⟩⟩,⟨⟨Z296,Z3882,Z296,Z296⟩,⟨Z1310,(R (R Z5237 u15 15) u79 79),Z1310,Z1310⟩,⟨Z2218,(R Z6404 u88 88),Z2218,Z2218⟩,⟨Z2877,(R (R Z7271 u64 64) u104 104),Z2877,Z2877⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4366,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u60 Z1423 60),(R Z5466 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2326 109),(R Z6604 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7555,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4774 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z5935,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2527 49),(R Z6758 u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3357,Z7721,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3722,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1152,Z5001,Z1152,Z1152⟩,⟨(R Z1974 u104 104),Z6206,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2784,(R Z7083 u88 88),Z2784,Z2784⟩⟩,⟨⟨Z353,Z4066,Z353,Z353⟩,⟨Z1347,(R (R Z5257 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2240,(R Z6446 u64 64),Z2240,Z2240⟩,⟨(R u60 Z2958 60),(R Z7332 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z560 u79 79),Z4494,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1468 29),Z5537,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2381 u78 78) u106 106),Z6640,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3207,(R Z7626 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u84 Z925 84),Z4814,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5996 u68 68),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),(R (R Z6818 u68 68) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3489,Z7785,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1191,(R Z5041 u106 106),Z1191,Z1191⟩,⟨Z2044,Z6272,Z2044,Z2044⟩,⟨(R u103 Z2819 103),Z7179,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4209 u15 15) u79 79),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1369,(R (R (R Z5278 u15 15) u79 79) u106 106),Z1369,Z1369⟩,⟨(R u60 Z2261 60),(R Z6484 u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3005 60),Z7383,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 Z576 16),Z4615,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1493 93),Z5679,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2467,Z6682,Z2467,Z2467⟩,⟨Z3263,(R (R Z7663 u88 88) u104 104),Z3263,Z3263⟩⟩,⟨⟨Z979,Z4864,Z979,Z979⟩,⟨(R Z1788 u39 39),(R (R Z6028 u64 64) u68 68),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2616 113),(R Z6851 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3545,(R Z7813 u104 104),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3616,Z7846,(R u1 Z7 1)⟩,⟨(R u93 Z1082 93),(R (R Z4932 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1839 u34 34),Z6090,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2731,(R (R Z6882 u64 64) u68 68),Z2731,Z2731⟩⟩,⟨⟨Z263,Z3864,Z263,Z263⟩,⟨Z1254,(R (R Z5223 u15 15) u79 79),Z1254,Z1254⟩,⟨Z2159,Z6380,Z2159,Z2159⟩,⟨Z2852,(R (R Z7237 u64 64) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u14 Z460 14),Z4314,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1406,(R (R Z5312 u15 15) u79 79),Z1406,Z1406⟩,⟨(R u109 Z2314 109),Z6580,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3061 60),(R Z7531 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4739,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),Z5809,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2510 113),(R (R Z6740 u68 68) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3320,(R Z7706 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3691,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1131,Z4974,Z1131,Z1131⟩,⟨Z1940,Z6156,Z1940,Z1940⟩,⟨Z2772,(R Z7010 u104 104),Z2772,Z2772⟩⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,⟨Z1322,(R (R Z5242 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2223,(R Z6420 u104 104),Z2223,Z2223⟩,⟨(R (R Z2891 u88 88) u104 104),Z7281,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z528,Z4382,Z528,Z528⟩,⟨(R u60 Z1432 60),Z5476,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2331 45),(R Z6612 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7566 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4779 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),(R Z5962 u68 68),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2550 113),(R (R Z6767 u68 68) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3375,Z7730,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1158,Z5008,Z1158,Z1158⟩,⟨(R u103 Z2020 103),Z6218,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2789,(R (R Z7110 u88 88) u104 104),Z2789,Z2789⟩⟩,⟨⟨(R u16 Z358 16),(R Z4094 u106 106),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1351,(R (R Z5262 u15 15) u79 79),Z1351,Z1351⟩,⟨Z2244,(R Z6460 u88 88),Z2244,Z2244⟩,⟨Z2965,(R (R Z7342 u64 64) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z564 u79 79),(R Z4526 u106 106),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1474 29),Z5603,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2394 45),Z6656,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3232 u64 64),(R Z7636 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z934,Z4836,Z934,Z934⟩,⟨(R u98 Z1750 98),(R Z6004 u68 68),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2588 49),(R (R Z6824 u68 68) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3500,(R Z7797 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z163,Z3800,Z163,Z163⟩,⟨(R Z1196 u88 88),Z5052,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2048,Z6284,Z2048,Z2048⟩,⟨(R u103 Z2823 103),Z7185,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R (R Z4214 u15 15) u79 79),(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1380,(R (R Z5283 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2275,(R (R Z6491 u64 64) u88 88),Z2275,Z2275⟩,⟨Z3037,(R Z7391 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z580,(R Z4666 u106 106),Z580,Z580⟩,⟨(R u93 Z1497 93),Z5694,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2484 u80 80),Z6690,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3298,(R Z7670 u88 88),Z3298,Z3298⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4887 u106 106),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u103 Z1798 103),Z6046,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u60 Z2645 60),(R (R Z6856 u68 68) u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3555,Z7818,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R Z7850 u64 64),(R u1 Z16 1)⟩,⟨Z1096,Z4952,Z1096,Z1096⟩,⟨(R u98 Z1858 98),(R Z6098 u64 64),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2750,Z6950,Z2750,Z2750⟩⟩,⟨⟨Z277,Z3874,Z277,Z277⟩,⟨(R u93 Z1286 93),(R (R (R Z5228 u15 15) u79 79) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2189,Z6388,Z2189,Z2189⟩,⟨(R Z2861 u64 64),Z7245,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z475,Z4330,Z475,Z475⟩,⟨Z1410,Z5434,Z1410,Z1410⟩,⟨(R u109 Z2318 109),Z6588,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3068 60),(R Z7540 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4744 u106 106),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R Z1552 u78 78),(R Z5845 u106 106),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2515 113),(R Z6746 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3335,(R Z7710 u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1142 u88 88),(R Z4984 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1948,Z6170,Z1948,Z1948⟩,⟨Z2776,Z7019,Z2776,Z2776⟩⟩,⟨⟨Z329,Z4002,Z329,Z329⟩,⟨Z1329,(R (R Z5247 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2230,Z6428,Z2230,Z2230⟩,⟨(R u113 Z2927 113),(R Z7286 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z536,(R Z4442 u106 106),Z536,Z536⟩,⟨(R u84 Z1444 84),Z5499,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2335 45),(R Z6620 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3181 u64 64),(R (R Z7577 u64 64) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z905 u20 20),Z4800,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1628 u64 64),(R Z5976 u68 68),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z6776 u68 68),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3427,(R Z7771 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3759,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1167,Z5023,Z1167,Z1167⟩,⟨(R (R u103 Z2024 103) u104 104),Z6240,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2809,(R (R Z7117 u64 64) u88 88),Z2809,Z2809⟩⟩,⟨⟨(R u16 Z362 16),Z4115,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1355,(R (R Z5267 u15 15) u79 79),Z1355,Z1355⟩,⟨(R u60 Z2250 60),(R Z6468 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z2994 u124 124),Z7368,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z568,Z4547,Z568,Z568⟩,⟨(R u93 Z1485 93),(R Z5633 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6666,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3237,(R Z7641 u88 88),Z3237,Z3237⟩⟩,⟨⟨(R Z957 u20 20),Z4844,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),(R Z6012 u68 68),(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,⟨(R u113 Z2602 113),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3506,(R Z7804 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3823,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1203,(R (R Z5209 u15 15) u79 79),Z1203,Z1203⟩,⟨(R Z2053 u39 39),Z6352,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2830 103),(R Z7207 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R Z4226 u15 15) u79 79) u106 106),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1384,(R (R (R Z5294 u15 15) u79 79) u106 106),Z1384,Z1384⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6504 u104 104),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3043,(R Z7493 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u16 Z584 16),Z4687,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1501 29),Z5707,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),(R Z6698 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3305,(R Z7674 u88 88),Z3305,Z3305⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z4897,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1815 u97 97),Z6058,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u84 Z2664 84),(R (R Z6860 u68 68) u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3569,Z7824,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z4959 u106 106),Z1114,Z1114⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6124 u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2758,(R (R Z6974 u88 88) u104 104),Z2758,Z2758⟩⟩,⟨⟨Z289,Z3878,Z289,Z289⟩,⟨(R u93 Z1299 93),(R (R Z5233 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2209,Z6396,Z2209,Z2209⟩,⟨(R Z2866 u64 64),(R Z7266 u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z506 u78 78),Z4350,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1414,Z5441,Z1414,Z1414⟩,⟨(R u109 Z2322 109),Z6596,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7544 u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R (R Z4770 u15 15) u79 79),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u29 Z1557 29),Z5859,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2522,(R Z6753 u68 68),Z2522,Z2522⟩,⟨Z3351,(R Z7717 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,Z4991,Z1146,Z1146⟩,⟨(R u98 Z1957 98),Z6184,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2780,Z7029,Z2780,Z2780⟩⟩,⟨⟨(R u103 Z336 103),Z4046,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1335,(R (R Z5252 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2236,Z6436,Z2236,Z2236⟩,⟨(R u113 Z2939 113),Z7318,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z547,Z4466,Z547,Z547⟩,⟨Z1451,Z5522,Z1451,Z1451⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6632,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3196,(R Z7610 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u84 Z921 84),Z4804,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1654 u88 88),(R (R Z5984 u68 68) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R (R Z6798 u68 68) u104 104),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3455,Z7776,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1173,(R Z5036 u106 106),Z1173,Z1173⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6248 u88 88),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2815,(R Z7148 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z366,(R (R Z4202 u15 15) u79 79),Z366,Z366⟩,⟨Z1359,(R (R Z5272 u15 15) u79 79),Z1359,Z1359⟩,⟨Z2255,(R Z6476 u88 88),Z2255,Z2255⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7372 u104 104),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u16 Z572 16),Z4587,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1489 93),Z5657,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u16 Z2442 16),Z6674,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3258,(R Z7658 u88 88),Z3258,Z3258⟩⟩,⟨⟨(R u84 Z968 84),Z4854,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),(R Z6020 u68 68),(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,⟨(R u113 Z2612 113),(R Z6836 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3533,(R Z7808 u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1210,(R (R Z5213 u15 15) u79 79),Z1210,Z1210⟩,⟨(R u45 Z2084 45),Z6366,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2835,(R Z7227 u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4234 u15 15) u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1392,(R (R Z5299 u15 15) u79 79),Z1392,Z1392⟩,⟨(R u45 Z2297 45),Z6524,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3047 u124 124),(R Z7505 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z601,Z4714,Z601,Z601⟩,⟨(R u29 Z1505 29),Z5738,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2494 49),(R Z6712 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3312 u124 124),(R Z7680 u88 88),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R Z4923 u15 15) u79 79),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1825,(R Z6072 u104 104),Z1825,Z1825⟩,⟨(R u84 Z2673 84),(R Z6864 u68 68),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3589,(R Z7832 u64 64),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z7841 u64 64),(R u1 Z4 1)⟩,⟨(R u93 Z1070 93),(R (R Z4928 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1836,Z6084,Z1836,Z1836⟩,⟨(R u113 Z2719 113),(R (R Z6873 u64 64) u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3859,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1224 u20 20),(R (R Z5220 u15 15) u79 79),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2152,Z6374,Z2152,Z2152⟩,⟨Z2846,(R Z7233 u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4247 u15 15) u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1401,(R (R Z5306 u15 15) u79 79),Z1401,Z1401⟩,⟨(R u45 Z2306 45),(R Z6572 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3055 60),(R Z7510 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z615 u68 68),(R (R Z4734 u15 15) u79 79),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5757,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2506 113),(R Z6728 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,(R Z7685 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1120,Z4968,Z1120,Z1120⟩,⟨Z1924,Z6146,Z1924,Z1924⟩,⟨Z2769,Z7004,Z2769,Z2769⟩⟩,⟨⟨(R Z297 u78 78),Z3883,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1315,(R (R Z5238 u15 15) u79 79),Z1315,Z1315⟩,⟨Z2219,Z6414,Z2219,Z2219⟩,⟨(R Z2887 u104 104),Z7275,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4374,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1425,Z5469,Z1425,Z1425⟩,⟨(R u109 Z2328 109),(R Z6606 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7559,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4775 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5954 u68 68),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),(R Z6759 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3359,Z7723,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3729,Z88,Z88⟩,⟨Z1154,Z5002,Z1154,Z1154⟩,⟨(R u103 Z2015 103),Z6210,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2785,(R Z7087 u104 104),Z2785,Z2785⟩⟩,⟨⟨Z354,Z4070,Z354,Z354⟩,⟨Z1348,(R (R Z5258 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2241,(R Z6448 u64 64),Z2241,Z2241⟩,⟨(R u60 Z2959 60),(R (R Z7335 u88 88) u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z561 u79 79),Z4510,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1469 29),Z5579,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2382,Z6644,Z2382,Z2382⟩,⟨Z3208,Z7630,Z3208,Z3208⟩⟩,⟨⟨Z926,Z4816,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5998 u68 68) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),(R (R (R Z6821 u68 68) u88 88) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3491,(R Z7786 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1192,Z5042,Z1192,Z1192⟩,⟨Z2045,Z6274,Z2045,Z2045⟩,⟨Z2820,(R Z7180 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4210 u15 15) u79 79),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1370,(R (R Z5279 u15 15) u79 79),Z1370,Z1370⟩,⟨(R u60 Z2262 60),(R Z6486 u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3006 60),Z7386,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 Z577 16),Z4619,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1494 93),(R Z5688 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2473,Z6683,Z2473,Z2473⟩,⟨Z3292,(R (R Z7665 u88 88) u104 104),Z3292,Z3292⟩⟩,⟨⟨Z980,Z4871,Z980,Z980⟩,⟨Z1789,Z6030,Z1789,Z1789⟩,⟨(R u113 Z2617 113),(R Z6853 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3546,(R Z7815 u104 104),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3617,(R Z7847 u64 64),(R u1 Z8 1)⟩,⟨(R u93 Z1083 93),(R (R Z4933 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u98 Z1846 98),Z6092,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2734,(R (R Z6883 u64 64) u68 68),Z2734,Z2734⟩⟩,⟨⟨(R u14 Z267 14),Z3866,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 Z1255 29),(R (R Z5224 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2160 u34 34),Z6382,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2853,(R Z7240 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u14 Z465 14),Z4318,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1407,Z5418,Z1407,Z1407⟩,⟨(R u109 Z2315 109),Z6582,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3062 60),Z7534,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4740,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5810,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),(R Z6741 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3325,(R Z7707 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3694,Z35,Z35⟩,⟨Z1139,Z4978,Z1139,Z1139⟩,⟨(R Z1945 u34 34),Z6158,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2773,(R Z7011 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R (R Z3982 u15 15) u79 79),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1323,(R (R Z5243 u15 15) u79 79),Z1323,Z1323⟩,⟨Z2224,Z6422,Z2224,Z2224⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7282 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z532,(R Z4394 u106 106),Z532,Z532⟩,⟨Z1440,Z5477,Z1440,Z1440⟩,⟨(R u45 Z2332 45),(R Z6614 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3158,(R Z7567 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4780 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),(R Z5966 u68 68),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R (R Z6771 u68 68) u104 104),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3382,(R Z7731 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1160,Z5010,Z1160,Z1160⟩,⟨(R u103 Z2021 103),Z6220,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2796,(R Z7111 u88 88),Z2796,Z2796⟩⟩,⟨⟨Z359,Z4102,Z359,Z359⟩,⟨Z1352,(R (R Z5263 u15 15) u79 79),Z1352,Z1352⟩,⟨(R u60 Z2245 60),(R (R Z6462 u88 88) u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2979,(R Z7345 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z565,(R Z4527 u106 106),Z565,Z565⟩,⟨(R u29 Z1477 29),Z5621,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),Z6658,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3233 u64 64),(R Z7638 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z936,Z4837,Z936,Z936⟩,⟨(R u98 Z1751 98),(R Z6006 u68 68),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2589 49),(R (R Z6825 u68 68) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3501,(R Z7798 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3811,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1197 u88 88),Z5053,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2049,Z6288,Z2049,Z2049⟩,⟨(R u103 Z2827 103),Z7186,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R (R Z4215 u15 15) u79 79),(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1381,(R (R Z5284 u15 15) u79 79),Z1381,Z1381⟩,⟨Z2277,(R (R Z6492 u64 64) u88 88),Z2277,Z2277⟩,⟨Z3038,Z7393,Z3038,Z3038⟩⟩,⟨⟨Z581,(R Z4670 u106 106),Z581,Z581⟩,⟨(R u93 Z1498 93),Z5700,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6692,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3299,(R Z7671 u88 88),Z3299,Z3299⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4888 u106 106),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1800,Z6048,Z1800,Z1800⟩,⟨(R Z2651 u20 20),(R (R Z6857 u68 68) u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3563,Z7820,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R Z7851 u64 64),(R u1 Z18 1)⟩,⟨Z1107,Z4953,Z1107,Z1107⟩,⟨(R (R Z1869 u68 68) u104 104),Z6106,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2754,(R Z6951 u104 104),Z2754,Z2754⟩⟩,⟨⟨Z283,Z3875,Z283,Z283⟩,⟨(R u93 Z1287 93),(R (R Z5229 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2197,Z6390,Z2197,Z2197⟩,⟨(R Z2862 u64 64),Z7246,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u14 Z478 14),Z4331,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1411,(R Z5436 u106 106),Z1411,Z1411⟩,⟨(R u109 Z2319 109),Z6590,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3072 60),(R Z7541 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4747,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1553,(R Z5846 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2517 113),(R Z6748 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3337,Z7712,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1143 u88 88),Z4986,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1949 u34 34),Z6172,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2777,(R Z7021 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u103 Z330 103),Z4033,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1330,(R (R Z5248 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2231,Z6430,Z2231,Z2231⟩,⟨(R u113 Z2928 113),(R Z7291 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z541,Z4447,Z541,Z541⟩,⟨Z1445,Z5501,Z1445,Z1445⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6624 u104 104),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3182 u64 64),(R Z7605 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z906 u20 20),Z4801,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1639,(R Z5978 u68 68),Z1639,Z1639⟩,⟨(R u113 Z2555 113),(R Z6777 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3451,(R Z7773 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3760,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1169,Z5025,Z1169,Z1169⟩,⟨(R (R u103 Z2025 103) u104 104),Z6242,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2810 u39 39),(R Z7120 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z363,(R (R Z4194 u15 15) u79 79),Z363,Z363⟩,⟨Z1356,(R (R Z5268 u15 15) u79 79),Z1356,Z1356⟩,⟨(R u60 Z2252 60),(R Z6470 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7369 u64 64),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z569,Z4567,Z569,Z569⟩,⟨(R u93 Z1486 93),Z5645,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2420 109),Z6668,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3242,(R (R Z7642 u64 64) u88 88),Z3242,Z3242⟩⟩,⟨⟨(R Z959 u20 20),Z4847,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),(R Z6014 u68 68),(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,⟨(R u113 Z2603 113),(R (R Z6831 u68 68) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3527,(R Z7805 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3825,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1204,(R (R Z5210 u15 15) u79 79),Z1204,Z1204⟩,⟨(R Z2054 u39 39),(R Z6354 u88 88),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2831,Z7212,Z2831,Z2831⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R Z4227 u15 15) u79 79) u106 106),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1385,(R (R (R Z5296 u15 15) u79 79) u106 106),Z1385,Z1385⟩,⟨(R (R Z2292 u106 106) u124 124),Z6506,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3044,(R Z7501 u88 88),Z3044,Z3044⟩⟩,⟨⟨Z585,Z4690,Z585,Z585⟩,⟨(R u29 Z1502 29),Z5720,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2491 49),(R Z6700 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3306,(R (R Z7677 u64 64) u88 88),Z3306,Z3306⟩⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),Z4899,(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z1818,Z6066,Z1818,Z1818⟩,⟨Z2666,(R (R Z6861 u68 68) u104 104),Z2666,Z2666⟩,⟨Z3570,Z7825,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1116,Z4961,Z1116,Z1116⟩,⟨(R u109 Z1905 109),Z6134,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2762,(R Z6975 u88 88),Z2762,Z2762⟩⟩,⟨⟨Z292,Z3879,Z292,Z292⟩,⟨Z1304,(R (R Z5234 u15 15) u79 79),Z1304,Z1304⟩,⟨Z2210,(R Z6398 u64 64),Z2210,Z2210⟩,⟨Z2867,(R Z7267 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4354,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1416,Z5442,Z1416,Z1416⟩,⟨(R u109 Z2323 109),(R Z6598 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7545 u64 64) u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R (R Z4771 u15 15) u79 79),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u29 Z1564 29),Z5864,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2523 49),(R Z6755 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3352,Z7718,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3716,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1147 u88 88),Z4992,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u98 Z1967 98),(R Z6186 u88 88),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2781,(R Z7030 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4054 u15 15) u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1341,(R (R Z5253 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2237,Z6438,Z2237,Z2237⟩,⟨Z2942,(R Z7319 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z548,Z4470,Z548,Z548⟩,⟨(R u84 Z1453 84),Z5527,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2357 109),Z6634,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3197,(R (R Z7611 u64 64) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u84 Z922 84),Z4808,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1655 u80 80),(R Z5986 u68 68),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2575,(R (R Z6805 u64 64) u68 68),Z2575,Z2575⟩,⟨Z3456,(R Z7781 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1186,(R Z5037 u106 106),Z1186,Z1186⟩,⟨Z2041,Z6258,Z2041,Z2041⟩,⟨(R u103 Z2816 103),(R Z7150 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4203 u15 15) u79 79),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1360,(R (R Z5273 u15 15) u79 79),Z1360,Z1360⟩,⟨(R u60 Z2256 60),(R Z6478 u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z2999,(R Z7375 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z573,(R Z4595 u106 106),Z573,Z573⟩,⟨(R u93 Z1490 93),Z5658,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u16 Z2444 16),Z6676,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3259,(R (R Z7659 u64 64) u88 88),Z3259,Z3259⟩⟩,⟨⟨(R u84 Z969 84),Z4857,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1765,(R Z6022 u68 68),Z1765,Z1765⟩,⟨(R u113 Z2613 113),(R (R Z6848 u68 68) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3534,(R Z7809 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1211,(R (R (R Z5215 u15 15) u79 79) u106 106),Z1211,Z1211⟩,⟨(R u109 Z2121 109),Z6368,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2840,(R Z7229 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4235 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,(R (R Z5301 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u45 Z2298 45),Z6528,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3048 u124 124),(R Z7506 u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z607,Z4715,Z607,Z607⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5739,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2495 49),(R (R Z6719 u68 68) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3313 u124 124),(R (R Z7681 u64 64) u88 88),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z1042,(R (R Z4924 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1826,Z6074,Z1826,Z1826⟩,⟨(R Z2675 u124 124),(R (R Z6868 u64 64) u68 68),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3591,Z7833,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R Z7842 u64 64),(R u1 Z5 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z4930 u15 15) u79 79) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z6086,Z1837,Z1837⟩,⟨(R u113 Z2720 113),(R Z6876 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3860,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1226 u20 20),(R (R Z5221 u15 15) u79 79),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R Z2157 u34 34),Z6376,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2847,(R Z7234 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z455,(R (R Z4250 u15 15) u79 79),Z455,Z455⟩,⟨Z1403,(R (R Z5308 u15 15) u79 79),Z1403,Z1403⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6574,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u60 Z3056 60),(R (R Z7511 u64 64) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z4736,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u93 Z1527 93),Z5806,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),(R (R Z6736 u68 68) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,(R (R Z7686 u64 64) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1121,Z4969,Z1121,Z1121⟩,⟨Z1927,Z6150,Z1927,Z1927⟩,⟨Z2770,(R Z7008 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R Z298 u78 78),Z3884,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1316,(R (R (R Z5240 u15 15) u79 79) u106 106),Z1316,Z1316⟩,⟨Z2220,Z6416,Z2220,Z2220⟩,⟨(R (R Z2889 u88 88) u104 104),Z7278,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z512,Z4375,Z512,Z512⟩,⟨(R u60 Z1426 60),Z5472,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2329,(R Z6608 u104 104),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7560 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4777 u15 15) u79 79) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1583 93),(R Z5956 u68 68),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2531 49),(R Z6761 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3370,Z7725,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1155,(R Z5005 u106 106),Z1155,Z1155⟩,⟨(R u103 Z2016 103),Z6212,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2786,(R Z7099 u104 104),Z2786,Z2786⟩⟩,⟨⟨Z356,Z4074,Z356,Z356⟩,⟨Z1349,(R (R Z5259 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2242,(R Z6450 u88 88),Z2242,Z2242⟩,⟨(R u60 Z2961 60),(R Z7336 u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z562,Z4515,Z562,Z562⟩,⟨(R u29 Z1470 29),Z5593,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),(R Z6652 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3209,(R Z7631 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z927,Z4827,Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6000 u68 68) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),(R (R Z6822 u68 68) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3495,Z7788,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z150,Z3795,Z150,Z150⟩,⟨Z1193,Z5046,Z1193,Z1193⟩,⟨Z2046,Z6278,Z2046,Z2046⟩,⟨(R u103 Z2821 103),Z7181,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z372,(R (R Z4211 u15 15) u79 79),Z372,Z372⟩,⟨Z1374,(R (R Z5280 u15 15) u79 79),Z1374,Z1374⟩,⟨Z2264,(R Z6488 u88 88),Z2264,Z2264⟩,⟨(R u60 Z3009 60),(R Z7387 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4651 u106 106),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1495 93),(R Z5692 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2482 u104 104),Z6684,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3293,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3293,Z3293⟩⟩,⟨⟨Z988,Z4872,Z988,Z988⟩,⟨(R Z1791 u39 39),Z6034,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2628,(R Z6854 u68 68),Z2628,Z2628⟩,⟨Z3547,(R (R Z7816 u64 64) u104 104),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3618,(R Z7848 u64 64),(R u1 Z12 1)⟩,⟨Z1091,(R (R Z4935 u15 15) u79 79),Z1091,Z1091⟩,⟨(R u98 Z1847 98),Z6094,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2748,Z6930,Z2748,Z2748⟩⟩,⟨⟨Z270,Z3868,Z270,Z270⟩,⟨Z1278,(R (R Z5225 u15 15) u79 79),Z1278,Z1278⟩,⟨(R Z2161 u34 34),Z6384,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2856,Z7241,Z2856,Z2856⟩⟩,⟨⟨(R u14 Z471 14),Z4319,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1408,Z5426,Z1408,Z1408⟩,⟨(R u109 Z2316 109),Z6584,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3066 60),(R Z7538 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4741,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u93 Z1533 93),(R Z5838 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),(R Z6742 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3331,(R Z7708 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,Z4980,Z1140,Z1140⟩,⟨(R Z1946 u34 34),Z6162,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2774,(R (R Z7015 u64 64) u104 104),Z2774,Z2774⟩⟩,⟨⟨(R Z323 u39 39),Z3990,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1327,(R (R Z5245 u15 15) u79 79),Z1327,Z1327⟩,⟨Z2225,Z6424,Z2225,Z2225⟩,⟨Z2893,Z7284,Z2893,Z2893⟩⟩,⟨⟨(R Z533 u15 15),Z4402,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u84 Z1441 84),(R Z5489 u106 106),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6616 u104 104),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3179 u64 64),(R (R Z7570 u88 88) u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z883,(R (R Z4782 u15 15) u79 79),Z883,Z883⟩,⟨Z1606,(R Z5968 u68 68),Z1606,Z1606⟩,⟨(R u113 Z2552 113),(R Z6772 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3385,(R Z7769 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3756,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1161,Z5015,Z1161,Z1161⟩,⟨(R u103 Z2022 103),Z6228,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2805,(R Z7115 u88 88),Z2805,Z2805⟩⟩,⟨⟨Z360,Z4107,Z360,Z360⟩,⟨Z1353,(R (R Z5264 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2246,(R (R Z6464 u88 88) u104 104),Z2246,Z2246⟩,⟨Z2990,Z7351,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z566 16),Z4539,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5623,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6660,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3234 u64 64),(R Z7639 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z953,Z4838,Z953,Z953⟩,⟨(R u98 Z1754 98),(R Z6008 u68 68),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u49 Z2590 49),(R (R Z6826 u68 68) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3503,(R (R Z7802 u64 64) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3813,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1198 u88 88),Z5056,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2050,(R Z6292 u64 64),Z2050,Z2050⟩,⟨Z2828,(R Z7187 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R (R Z4218 u15 15) u79 79),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1382,(R (R (R Z5292 u15 15) u79 79) u106 106),Z1382,Z1382⟩,⟨Z2286,Z6500,Z2286,Z2286⟩,⟨Z3041,Z7395,Z3041,Z3041⟩⟩,⟨⟨(R u16 Z582 16),(R Z4671 u106 106),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1499 93),Z5701,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6694,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3300,(R (R Z7672 u64 64) u88 88),Z3300,Z3300⟩⟩,⟨⟨(R u84 Z1030 84),Z4890,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u103 Z1808 103),Z6050,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2660,(R (R Z6858 u68 68) u104 104),Z2660,Z2660⟩,⟨Z3564,Z7821,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R Z7852 u64 64),(R u65 Z19 65)⟩,⟨Z1108,Z4955,Z1108,Z1108⟩,⟨Z1871,Z6118,Z1871,Z1871⟩,⟨Z2756,Z6952,Z2756,Z2756⟩⟩,⟨⟨Z285,Z3876,Z285,Z285⟩,⟨(R u93 Z1292 93),(R (R Z5230 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2198,Z6392,Z2198,Z2198⟩,⟨(R Z2864 u64 64),(R Z7257 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z488,Z4334,Z488,Z488⟩,⟨Z1412,Z5438,Z1412,Z1412⟩,⟨(R u109 Z2320 109),Z6592,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7542 u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4749,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u29 Z1554 29),(R Z5848 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2519 113),(R Z6750 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3339,Z7715,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1144 u88 88),Z4989,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1950 u34 34),Z6178,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2778,Z7024,Z2778,Z2778⟩⟩,⟨⟨Z332,Z4034,Z332,Z332⟩,⟨Z1332,(R (R Z5249 u15 15) u79 79),Z1332,Z1332⟩,⟨Z2232,Z6432,Z2232,Z2232⟩,⟨(R u113 Z2933 113),(R Z7308 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z542,Z4450,Z542,Z542⟩,⟨(R u84 Z1447 84),Z5502,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2337 45),(R (R Z6626 u64 64) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3183,(R Z7606 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R Z907 u20 20),Z4802,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1645,(R Z5980 u68 68),Z1645,Z1645⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R Z6778 u64 64) u68 68),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3452,(R Z7774 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1170,Z5027,Z1170,Z1170⟩,⟨(R (R u103 Z2026 103) u104 104),Z6244,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2811 u39 39),(R Z7145 u104 104),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4198 u15 15) u79 79),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1357,(R (R (R Z5270 u15 15) u79 79) u106 106),Z1357,Z1357⟩,⟨Z2253,(R Z6472 u88 88),Z2253,Z2253⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7370 u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4575,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1487 93),Z5646,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6670 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3243,(R Z7654 u88 88),Z3243,Z3243⟩⟩,⟨⟨(R Z960 u20 20),Z4848,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z6016 u68 68),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2604 113),(R Z6832 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3528,(R Z7806 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z218 u13 13),Z3826,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1205,(R (R Z5211 u15 15) u79 79),Z1205,Z1205⟩,⟨(R Z2055 u39 39),(R Z6356 u88 88),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2832 103),(R Z7214 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z406,(R (R Z4230 u15 15) u79 79),Z406,Z406⟩,⟨Z1388,(R (R (R Z5297 u15 15) u79 79) u106 106),Z1388,Z1388⟩,⟨(R Z2293 u124 124),Z6514,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3045,(R Z7503 u88 88),Z3045,Z3045⟩⟩,⟨⟨Z594,Z4691,Z594,Z594⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5733 u106 106),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2492 49),Z6704,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3310,(R Z7678 u88 88),Z3310,Z3310⟩⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),Z4903,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1823,Z6068,Z1823,Z1823⟩,⟨(R u84 Z2667 84),(R (R (R Z6862 u64 64) u68 68) u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3572,Z7830,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1117,Z4962,Z1117,Z1117⟩,⟨(R u109 Z1906 109),(R Z6138 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2763,(R Z6979 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R Z294 u78 78),Z3880,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1307,(R (R Z5235 u15 15) u79 79),Z1307,Z1307⟩,⟨Z2212,(R Z6400 u64 64),Z2212,Z2212⟩,⟨Z2868,(R Z7268 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4355,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u60 Z1417 60),Z5449,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2324 109),(R Z6600 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7547,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z4772 u15 15) u79 79),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1566 29),Z5865,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),(R (R Z6756 u68 68) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,Z7719,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,Z4996,Z1148,Z1148⟩,⟨(R u98 Z1968 98),Z6198,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2782,(R Z7036 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4055 u15 15) u79 79),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1342,(R (R Z5254 u15 15) u79 79),Z1342,Z1342⟩,⟨Z2238,Z6440,Z2238,Z2238⟩,⟨Z2946,(R Z7320 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z554,Z4475,Z554,Z554⟩,⟨(R u84 Z1456 84),Z5528,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2358 109),Z6636,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3205,Z7624,Z3205,Z3205⟩⟩,⟨⟨(R u84 Z923 84),Z4809,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5988 u68 68),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R (R Z6810 u68 68) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3458,Z7782,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1187,(R Z5038 u106 106),Z1187,Z1187⟩,⟨Z2042,(R Z6262 u104 104),Z2042,Z2042⟩,⟨Z2817,Z7165,Z2817,Z2817⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4206 u15 15) u79 79),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1362,(R (R Z5275 u15 15) u79 79),Z1362,Z1362⟩,⟨(R u60 Z2258 60),(R Z6480 u88 88),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3000 60),(R (R Z7376 u64 64) u104 104),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z574,Z4599,Z574,Z574⟩,⟨(R u93 Z1491 93),Z5662,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u16 Z2453 16),Z6678,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3260,(R (R Z7661 u88 88) u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u84 Z970 84),Z4858,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1773,(R Z6024 u68 68),Z1773,Z1773⟩,⟨(R u113 Z2614 113),(R Z6849 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3536,(R Z7810 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z244,Z3831,Z244,Z244⟩,⟨Z1216,(R (R Z5216 u15 15) u79 79),Z1216,Z1216⟩,⟨(R u109 Z2122 109),(R Z6370 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2841,(R (R Z7230 u88 88) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4238 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,(R (R Z5302 u15 15) u79 79),Z1395,Z1395⟩,⟨(R u45 Z2299 45),(R Z6530 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3049 u124 124),(R Z7507 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4719,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u29 Z1507 29),Z5742,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2497 49),(R Z6722 u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3314,(R Z7682 u88 88),Z3314,Z3314⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4925 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1827,Z6078,Z1827,Z1827⟩,⟨(R u49 Z2682 49),(R Z6869 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3594,Z7835,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,Z7844,(R u1 Z6 1)⟩,⟨(R u93 Z1077 93),(R (R Z4931 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1838,Z6088,Z1838,Z1838⟩,⟨(R u113 Z2726 113),(R (R Z6877 u64 64) u68 68),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3861,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1227 u20 20),(R (R Z5222 u15 15) u79 79),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R Z2158 u34 34),Z6378,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2850,(R Z7235 u88 88),Z2850,Z2850⟩⟩,⟨⟨Z459,(R (R Z4251 u15 15) u79 79),Z459,Z459⟩,⟨Z1404,(R (R Z5309 u15 15) u79 79),Z1404,Z1404⟩,⟨(R u109 Z2313 109),Z6578,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3060 60),(R Z7514 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4738,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u93 Z1528 93),Z5807,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),(R Z6737 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3319,(R (R Z7687 u64 64) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1128,(R Z4972 u106 106),Z1128,Z1128⟩,⟨Z1928,Z6154,Z1928,Z1928⟩,⟨Z2771,(R Z7009 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R Z299 u78 78),Z3885,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1321,(R (R Z5241 u15 15) u79 79),Z1321,Z1321⟩,⟨Z2222,(R Z6418 u104 104),Z2222,Z2222⟩,⟨(R (R Z2890 u88 88) u104 104),Z7280,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z522,Z4378,Z522,Z522⟩,⟨(R u60 Z1429 60),(R Z5474 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2330 45),(R Z6610 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7565 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4778 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5958 u68 68),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2549 113),(R (R Z6763 u64 64) u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3373,(R Z7726 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1157,Z5007,Z1157,Z1157⟩,⟨(R u103 Z2019 103),Z6214,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2787,(R Z7107 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z357,Z4087,Z357,Z357⟩,⟨Z1350,(R (R (R Z5261 u15 15) u79 79) u106 106),Z1350,Z1350⟩,⟨Z2243,(R Z6458 u88 88),Z2243,Z2243⟩,⟨(R u60 Z2962 60),(R Z7341 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z563 u79 79),Z4519,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1473 29),(R Z5601 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2385 45),Z6654,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3211,(R (R Z7635 u88 88) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z928,(R Z4831 u106 106),Z928,Z928⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6002 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z6823 u68 68) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3498,Z7789,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3799,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1195 u88 88),Z5049,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2047,Z6280,Z2047,Z2047⟩,⟨Z2822,Z7183,Z2822,Z2822⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4213 u15 15) u79 79),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1375,(R (R Z5281 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2273,(R (R Z6490 u64 64) u88 88),Z2273,Z2273⟩,⟨Z3018,Z7390,Z3018,Z3018⟩⟩,⟨⟨Z579,(R Z4659 u106 106),Z579,Z579⟩,⟨(R u93 Z1496 93),Z5693,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6687 u64 64),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3294,(R Z7668 u88 88),Z3294,Z3294⟩⟩,⟨⟨(R u84 Z1017 84),Z4874,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u103 Z1796 103),Z6038,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u60 Z2639 60),(R (R Z6855 u64 64) u68 68),(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3550,(R (R Z7817 u64 64) u104 104),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,Z7849,(R u1 Z15 1)⟩,⟨Z1095,(R (R Z4936 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1852,Z6096,Z1852,Z1852⟩,⟨Z2749,(R Z6947 u88 88),Z2749,Z2749⟩⟩,⟨⟨Z276,Z3873,Z276,Z276⟩,⟨(R u93 Z1281 93),(R (R Z5226 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2162 u34 34),Z6386,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2859,Z7243,Z2859,Z2859⟩⟩,⟨⟨(R u14 Z472 14),Z4322,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1409,Z5427,Z1409,Z1409⟩,⟨(R u109 Z2317 109),Z6586,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3067 60),(R Z7539 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4742,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1535 93),(R Z5839 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2514 113),(R Z6745 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3333,(R Z7709 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1141,Z4981,Z1141,Z1141⟩,⟨(R Z1947 u34 34),Z6164,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2775,Z7017,Z2775,Z2775⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3991,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1328,(R (R Z5246 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2229,Z6426,Z2229,Z2229⟩,⟨(R u113 Z2921 113),Z7285,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z534 u15 15),Z4426,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1442,Z5494,Z1442,Z1442⟩,⟨(R u45 Z2334 45),(R Z6618 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3180 u64 64),(R Z7576 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4783 u15 15) u79 79),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u16 Z1623 16),(R Z5974 u68 68),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2553 113),(R Z6774 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3422,(R Z7770 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1165,(R Z5022 u106 106),Z1165,Z1165⟩,⟨(R u103 Z2023 103),Z6238,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2808 u39 39),(R Z7116 u88 88),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u16 Z361 16),Z4114,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1354,(R (R Z5266 u15 15) u79 79),Z1354,Z1354⟩,⟨(R u60 Z2248 60),(R Z6466 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7362 u104 104),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z567,Z4546,Z567,Z567⟩,⟨(R u93 Z1484 93),(R Z5632 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2411 109),Z6662,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3235 u64 64),(R Z7640 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z954,Z4839,Z954,Z954⟩,⟨(R u98 Z1757 98),(R Z6010 u68 68),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u49 Z2591 49),(R (R Z6827 u68 68) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3505,(R Z7803 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3818,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1199 u88 88),(R (R Z5208 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2052 u39 39),Z6350,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u103 Z2829 103),(R Z7203 u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4219 u15 15) u79 79),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1383,(R (R (R Z5293 u15 15) u79 79) u106 106),Z1383,Z1383⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6502 u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3042,(R Z7489 u88 88),Z3042,Z3042⟩⟩,⟨⟨(R u16 Z583 16),Z4679,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1500,Z5704,Z1500,Z1500⟩,⟨(R (R Z2487 u80 80) u104 104),Z6696,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3304,(R Z7673 u88 88),Z3304,Z3304⟩⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),Z4894,(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨(R u103 Z1809 103),(R Z6054 u88 88),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u84 Z2661 84),(R (R Z6859 u68 68) u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3566,(R Z7822 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1111,Z4957,Z1111,Z1111⟩,⟨(R u45 Z1880 45),(R Z6122 u88 88),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2757,(R Z6973 u88 88),Z2757,Z2757⟩⟩,⟨⟨Z286,Z3877,Z286,Z286⟩,⟨(R u93 Z1293 93),(R (R Z5231 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2199,Z6394,Z2199,Z2199⟩,⟨(R Z2865 u64 64),Z7262,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z499,(R Z4342 u106 106),Z499,Z499⟩,⟨Z1413,Z5439,Z1413,Z1413⟩,⟨(R u109 Z2321 109),Z6594,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7543 u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R (R Z4769 u15 15) u79 79),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u29 Z1555 29),Z5856,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R Z6752 u68 68) u88 88),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3341,Z7716,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1145 u88 88),Z4990,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u98 Z1956 98),Z6182,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2779,Z7028,Z2779,Z2779⟩⟩,⟨⟨(R u103 Z333 103),Z4042,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1333,(R (R (R Z5251 u15 15) u79 79) u106 106),Z1333,Z1333⟩,⟨Z2235,Z6434,Z2235,Z2235⟩,⟨(R u113 Z2934 113),(R Z7312 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z546,Z4462,Z546,Z546⟩,⟨(R u84 Z1450 84),Z5516,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6628 u64 64) u104 104),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3195,(R Z7608 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u84 Z920 84),Z4803,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5982 u68 68) u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R (R Z6794 u68 68) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3454,(R (R Z7775 u64 64) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1172,Z5028,Z1172,Z1172⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6246 u88 88),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2812 u39 39),(R Z7146 u104 104),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z365,(R (R Z4199 u15 15) u79 79),Z365,Z365⟩,⟨Z1358,(R (R Z5271 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u60 Z2254 60),(R Z6474 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z2997 u106 106),(R Z7371 u104 104),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u16 Z571 16),Z4586,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1488 93),Z5648,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2435,(R Z6672 u64 64),Z2435,Z2435⟩,⟨Z3255,(R Z7655 u88 88),Z3255,Z3255⟩⟩,⟨⟨(R u84 Z967 84),(R Z4852 u106 106),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),(R Z6018 u68 68),(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨(R u113 Z2605 113),(R Z6834 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3531,(R (R Z7807 u64 64) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1209,(R (R Z5212 u15 15) u79 79),Z1209,Z1209⟩,⟨Z2056,Z6358,Z2056,Z2056⟩,⟨(R u103 Z2833 103),(R Z7219 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4231 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1391,(R (R Z5298 u15 15) u79 79),Z1391,Z1391⟩,⟨(R (R Z2294 u106 106) u124 124),Z6522,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R Z3046 u124 124),(R (R Z7504 u88 88) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z595,Z4702,Z595,Z595⟩,⟨(R u29 Z1504 29),(R Z5734 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2493 49),(R Z6708 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3311 u124 124),(R Z7679 u88 88),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R Z4922 u15 15) u79 79),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1824,(R Z6070 u104 104),Z1824,Z1824⟩,⟨(R u84 Z2670 84),(R Z6863 u68 68),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3575,(R Z7831 u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1118,Z4964,Z1118,Z1118⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6140 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2764,(R Z6980 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R Z295 u78 78),Z3881,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1309,(R (R Z5236 u15 15) u79 79),Z1309,Z1309⟩,⟨Z2217,(R Z6402 u88 88),Z2217,Z2217⟩,⟨Z2871,(R Z7269 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R Z509 u106 106),Z4362,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u60 Z1420 60),Z5460,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2325 109),(R Z6602 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7552,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4773 u15 15) u79 79),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1568 29),Z5868,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),(R Z6757 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3355,Z7720,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3719,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1149,Z4997,Z1149,Z1149⟩,⟨(R u98 Z1969 98),(R Z6202 u104 104),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2783,Z7066,Z2783,Z2783⟩⟩,⟨⟨(R Z347 u79 79),Z4062,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1344,(R (R Z5256 u15 15) u79 79),Z1344,Z1344⟩,⟨Z2239,Z6444,Z2239,Z2239⟩,⟨(R u60 Z2950 60),Z7330,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4486 u106 106),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R Z1462 u124 124),Z5531,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2363 109),Z6638,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3206,Z7625,Z3206,Z3206⟩⟩,⟨⟨(R u84 Z924 84),Z4811,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5994 u68 68),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R Z6815 u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3488,Z7784,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1190,(R Z5040 u106 106),Z1190,Z1190⟩,⟨Z2043,(R Z6264 u104 104),Z2043,Z2043⟩,⟨Z2818,(R Z7176 u88 88),Z2818,Z2818⟩⟩,⟨⟨Z369,(R (R Z4207 u15 15) u79 79),Z369,Z369⟩,⟨Z1368,(R (R Z5276 u15 15) u79 79),Z1368,Z1368⟩,⟨(R u60 Z2259 60),(R Z6482 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3004 60),Z7381,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z575,Z4607,Z575,Z575⟩,⟨(R u93 Z1492 93),Z5671,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2456 u64 64),Z6680,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3261,(R (R Z7662 u88 88) u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u84 Z971 84),Z4859,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1787 u39 39),(R (R Z6026 u64 64) u68 68),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2615 113),(R Z6850 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3540,(R (R Z7811 u64 64) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z1217,(R (R Z5217 u15 15) u79 79),Z1217,Z1217⟩,⟨(R u109 Z2128 109),(R Z6371 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2843,(R Z7231 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4239 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1396,(R (R Z5303 u15 15) u79 79),Z1396,Z1396⟩,⟨(R u45 Z2302 45),(R Z6532 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3050 u124 124),(R Z7508 u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z4730,(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5745,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2501 49),(R (R Z6723 u68 68) u104 104),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨(R Z3315 u124 124),(R Z7683 u88 88),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4926 u15 15) u79 79),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1828,Z6080,Z1828,Z1828⟩,⟨(R u113 Z2708 113),(R Z6871 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3595,(R Z7836 u64 64),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35784 ok35784)
