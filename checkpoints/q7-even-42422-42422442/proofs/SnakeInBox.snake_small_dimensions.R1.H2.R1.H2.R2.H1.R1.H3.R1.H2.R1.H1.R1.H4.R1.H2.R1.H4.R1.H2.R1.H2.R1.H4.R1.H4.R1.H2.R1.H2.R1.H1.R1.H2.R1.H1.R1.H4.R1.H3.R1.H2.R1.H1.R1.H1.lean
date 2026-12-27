import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s36251 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 9076861023945032040484) (lf 57349)) (node (lf 1368103) (lf 100066161770526) (lf 1368103) (lf 1368103)) (node (lf 12953559225) (lf 1130484879725854732) (lf 12953559225) (lf 12953559225)) (node (lf 6778560549) (lf 7305739390291907379208) (lf 6778560549) (lf 6778560549))) (node (node (lf 1122313) (lf 3211625) (lf 1153035867104346182) (lf 1122313)) (node (lf 11142328850567594852390) (lf 12885819456) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 13490495625) (lf 747682760361295894) (lf 13490495625) (lf 13490495625)) (node (lf 62129722466349) (lf 6051207674188580175886) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013707411) (lf 13690830915) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 1135019264605519896) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027423944) (lf 936839992360697894) (lf 14027423944) (lf 14027423944)) (node (lf 138554908639412) (lf 8707800032884510294036) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 253979) (lf 864786790262095907) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 7084369475098456277038) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 1071984265065775208) (lf 1663131) (lf 1663131)) (node (lf 3293443) (lf 1107986671322202144) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3293509) (lf 1153052357631524902) (lf 1597579)) (node (lf 22542605918217) (lf 688168) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412128261) (lf 1130534357749841932) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986864231) (lf 9076689871766028861448) (lf 7986864231) (lf 7986864231))) (node (node (lf 1006739467) (lf 3424633) (lf 9003074071839315427408) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 123159664394326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 137999849668640) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413527748780) (lf 9002749776382260445198) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 99516339626117) (lf 16913031292) (lf 99516339626117) (lf 99516339626117)) (node (lf 100617327796375) (lf 900806791724859422) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 936849887965347896) (lf 64327135043605) (lf 64327135043605)) (node (lf 1112522164304265398) (lf 7674584207470803320854) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 846763051944411276) (lf 112155823800355) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575925) (lf 7896107283534492270646) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 1130538762373087342) (lf 16980353229) (lf 16980353229)) (node (lf 3162383) (lf 1062963868517138464) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000343173) (lf 3539279) (lf 8781695115361749106744) (lf 10000343173)) (node (lf 15772016811) (lf 98967723868206) (lf 15772016811) (lf 15772016811)) (node (lf 127007083520135) (lf 1130533258372415502) (lf 127007083520135) (lf 127007083520135)) (node (lf 9076870068535266164902) (lf 1153052355618258952) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835723) (lf 3473791) (lf 1153055660864077932) (lf 112711552835723)) (node (lf 1482805) (lf 963857187447488536) (lf 1482805) (lf 1482805)) (node (lf 130306155323533) (lf 138005084799008) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856946281) (lf 9076861011850404134926) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832447049751) (lf 10939662360) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558569) (lf 94563637493800) (lf 35737953558569) (lf 35737953558569)) (node (lf 14430134423) (lf 1130531062973005892) (lf 14430134423) (lf 14430134423)) (node (lf 2072701) (lf 8560226081394077073430) (lf 2072701) (lf 2072701))) (node (node (lf 18144022470681) (lf 10603446296) (lf 18144022470681) (lf 18144022470681)) (node (lf 16980091061) (lf 698136016694919176) (lf 16980091061) (lf 16980091061)) (node (lf 17248821469) (lf 7305586267904576503816) (lf 17248821469) (lf 17248821469)) (node (lf 3440927) (lf 140753998102560) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3473755) (lf 8707800059272789360708) (lf 2617368583)) (node (lf 95119232770189) (lf 123157382692916) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259970569) (lf 891797948303196180) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 8560181039900245147660) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448981879698046982) (lf 13087637548) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103916265447573) (lf 963865983540641816) (lf 103916265447573) (lf 103916265447573)) (node (lf 5033746447) (lf 1130517866685792292) (lf 5033746447) (lf 5033746447)) (node (lf 16577880243) (lf 7674584206371291693076) (lf 16577880243) (lf 16577880243))) (node (node (lf 18143619768341) (lf 107212987596830) (lf 18143619768341) (lf 18143619768341)) (node (lf 105565532897460) (lf 109956800512040) (lf 105565532897460) (lf 105565532897460)) (node (lf 761939) (lf 1098987171132375110) (lf 761939) (lf 761939)) (node (lf 25636552814) (lf 828752495148040224) (lf 25636552814) (lf 25636552814))) (node (node (lf 1351843) (lf 94568469331996) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 1130512367248523272) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 1107960283042938888) (lf 1892515) (lf 1892515)) (node (lf 3391789) (lf 7674728330355460833316) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 8560118003799113007142) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 10603888670) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1597507) (lf 1130504670935449612) (lf 1597507) (lf 1597507)) (node (lf 15638241445) (lf 8781478916191355863048) (lf 15638241445) (lf 15638241445))) (node (node (lf 9740205143286557491204) (lf 3359083) (lf 9076843028238220197958) (lf 9740205143286557491204)) (node (lf 11745452199) (lf 123158724870216) (lf 11745452199) (lf 11745452199)) (node (lf 15638012041) (lf 1044920335768289302) (lf 15638012041) (lf 15638012041)) (node (lf 139104127639757) (lf 1153003977508569102) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7748434236364146507923) (lf 1597524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 138546787516440) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839167571) (lf 1062940781927301158) (lf 5839167571) (lf 5839167571)) (node (lf 7986896951) (lf 9076843000750429503508) (lf 7986896951) (lf 7986896951))) (node (node (lf 1269899) (lf 107214598209590) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 7527136368864564609070) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 1130538761970434152) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 1044942872669356064) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3227975) (lf 1153029269094957112) (lf 1089541)) (node (lf 57727112241161) (lf 16912449576) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840344261) (lf 698140415144149006) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 8781587002582412951560) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476787339) (lf 3219847) (lf 1153052360450097232) (lf 11476787339)) (node (lf 1425580) (lf 138553498501216) (lf 1425580) (lf 1425580)) (node (lf 100344827939109294114947140) (lf 138001863180320) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584210991) (lf 7231952417295469838350) (lf 7584210991) (lf 7584210991))) (node (node (lf 98966046916740) (lf 94568939094040) (lf 98966046916740) (lf 98966046916740)) (node (lf 135802505322663) (lf 6715398556030482104350) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544308434414017740820) (lf 1062950677531951160) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986913337) (lf 1153012774138593302) (lf 7986913337) (lf 7986913337))) (node (node (lf 8117414155484147122316) (lf 117658683621460) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 918844282663174216) (lf 4094074925) (lf 4094074925)) (node (lf 15101321375) (lf 140753864188020) (lf 15101321375) (lf 15101321375)) (node (lf 3162391) (lf 140751447654432) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 9076861034940148318264) (lf 11074117765)) (node (lf 59926403964965) (lf 112161863598126) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035937878814244998) (lf 1130538755930636302) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584161865) (lf 8559928838321111941132) (lf 7584161865) (lf 7584161865))) (node (node (lf 112711552966797) (lf 1335320) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864341) (lf 109955994943512) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898132676) (lf 17181138976) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510992464) (lf 6789077440436839301140) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 100615985488019) (lf 900827138327379996) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655849) (lf 864790088797028392) (lf 3825655849) (lf 3825655849)) (node (lf 16577650887) (lf 1130537660042870852) (lf 16577650887) (lf 16577650887)) (node (lf 1711436585126035516) (lf 1153035863883120662) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 53328528793625) (lf 12080021528) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808193998979228) (lf 1130485978969063432) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 843877) (lf 8781325793804024987656) (lf 843877) (lf 843877)) (node (lf 3277089) (lf 8560036937906308562980) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 8707908145663846449220) (lf 4765048839)) (node (lf 15906218149) (lf 109963377180726) (lf 15906218149) (lf 15906218149)) (node (lf 13490512069) (lf 1044920335634071572) (lf 13490512069) (lf 13490512069)) (node (lf 15906726059) (lf 1153035863212032012) (lf 15906726059) (lf 15906726059))) (node (node (lf 86871016292486) (lf 12080930868) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702591025301) (lf 864790088797028376) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712209) (lf 1130533259848810532) (lf 1712209) (lf 1712209)) (node (lf 7852679253) (lf 8707691946493453205524) (lf 7852679253) (lf 7852679253))) (node (node (lf 31338296188951) (lf 109955995164712) (lf 31338296188951) (lf 31338296188951)) (node (lf 12886417590) (lf 112155823800360) (lf 12886417590) (lf 12886417590)) (node (lf 1827037) (lf 1044949473161969744) (lf 1827037) (lf 1827037)) (node (lf 210014640652350) (lf 1107975676205760544) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1351717) (lf 105563585773596) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 1130531058946473992) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 7674584199774221926408) (lf 1990851) (lf 1990851)) (node (lf 3408175) (lf 9002902910864219226148) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1153022670817132582) (lf 1335429)) (node (lf 127005338427527) (lf 138549069316126) (lf 127005338427527) (lf 127005338427527)) (node (lf 680003) (lf 1130512367516958732) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 7674728314962298044424) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205152083657170948) (lf 3375473) (lf 1153052359779008582) (lf 9740205152083657170948)) (node (lf 11745419407) (lf 117661435084876) (lf 11745419407) (lf 11745419407)) (node (lf 614411) (lf 1107970730551590934) (lf 614411) (lf 614411)) (node (lf 139104127590573) (lf 140747018076174) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29139004497941) (lf 15033720928) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957911) (lf 918820090991149084) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134419) (lf 1130537658029604902) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 1153052356423565332) (lf 7986667575) (lf 7986667575))) (node (node (lf 51129505521677) (lf 105558753960000) (lf 51129505521677) (lf 51129505521677)) (node (lf 1466539) (lf 9298059828740921819182) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 1130534364192292972) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 140750642249760) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 8781541992974418231352) (lf 4630585349)) (node (lf 57728185999369) (lf 105564659515436) (lf 57728185999369) (lf 57728185999369)) (node (lf 918844288368394372) (lf 747682759824424974) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257863) (lf 8781695088973470040072) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143932939) (lf 3441021) (lf 1153051262549065832) (lf 42333143932939)) (node (lf 1466419) (lf 783712100156669976) (lf 1466419) (lf 1466419)) (node (lf 130306155323595) (lf 138002668584992) (lf 130306155323595) (lf 130306155323595)) (node (lf 909415) (lf 8781478919489890746382) (lf 909415) (lf 909415))) (node (node (lf 17044108140563) (lf 100060054863896) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651925142) (lf 9297942726354516951070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 47834326425623) (lf 1130537659237564472) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693418338862825528) (lf 9076626829067826954262) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10551816850933027127318) (lf 10939662420) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 8389107757) (lf 963880278936961096) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401323032608) (lf 6789068426640514777096) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3490073) (lf 140753058463776) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 1153055657374416952) (lf 13221798021)) (node (lf 11068316684945203691532) (lf 11677859886) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120453701) (lf 137998641659924) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807456308923179341512744) (lf 1062926485121400844) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 918828892453707914) (lf 10469531676) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93091568025198314593222676) (lf 7516520472) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707854107422429315212) (lf 828752501791981604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792527921232) (lf 828743699054985236) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 118208171532423) (lf 89620667564060) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339638497305) (lf 1135006070465789992) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804653068487) (lf 936857584546742342) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304224653533) (lf 9076861016248450646038) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 53330676293661) (lf 13690830872) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592287) (lf 1130493675550572552) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 747672307484590088) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 7305739405685070168100) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 1153049061109858372) (lf 13355786375)) (node (lf 103915460010125) (lf 123157516910646) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035271) (lf 1071941933398343700) (lf 128107132035271) (lf 128107132035271)) (node (lf 9224444023324234301610) (lf 9076842996352382992396) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 783713206178758790) (lf 12885426211) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322458773) (lf 100063074762776) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223433) (lf 1130538757407031332) (lf 6510223433) (lf 6510223433)) (node (lf 7852433461) (lf 7305793440084505690132) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759285257) (lf 5637472291) (lf 31337759285257) (lf 31337759285257)) (node (lf 499755) (lf 138546787287080) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 1071971070926241872) (lf 1810587) (lf 1810587)) (node (lf 141304157438144) (lf 1044926379994693664) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 88255274414891845003001860) (lf 117658213859356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 1130534357481406472) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 1153011673687425032) (lf 7315726437) (lf 7315726437)) (node (lf 3375413) (lf 8707800041680603316260) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 8707908129171172032550) (lf 1335431)) (node (lf 1035923583015338118) (lf 12214255656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728707) (lf 1130531059214909452) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 1153029265873731592) (lf 7449944167) (lf 7449944167))) (node (node (lf 109960357789828) (lf 3359091) (lf 9003056057440805912656) (lf 109960357789828)) (node (lf 16040452239) (lf 14362001492) (lf 16040452239) (lf 16040452239)) (node (lf 1679437) (lf 140754333909014) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598572) (lf 7305649321597894688782) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 46732801187861) (lf 917571) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505339063) (lf 810733702350274588) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135158293) (lf 882806692436803640) (lf 64327135158293) (lf 64327135158293)) (node (lf 135805189939383) (lf 1071939182068498454) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 85837127663781805736280084) (lf 918844288233209928) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2056363) (lf 900818887158333492) (lf 2056363) (lf 2056363)) (node (lf 8389369885) (lf 1108015261108060268) (lf 8389369885) (lf 8389369885)) (node (lf 3326217) (lf 1071965570347876384) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3490125) (lf 8707800052675719594040) (lf 2483200005)) (node (lf 11745468587) (lf 117659287601196) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 1130517865209397262) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 8781713103371979554824) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797121270128132100) (lf 3359103) (lf 1153056760107286632) (lf 9887797121270128132100)) (node (lf 16308936883) (lf 783713199668314136) (lf 16308936883) (lf 16308936883)) (node (lf 130305886871693) (lf 138004547862560) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407344877742) (lf 8560226076996030562318) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832447000599) (lf 117658683621400) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 7896107270340352737310) (lf 1515577) (lf 1515577)) (node (lf 1540295949585891350) (lf 1130512371275055172) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 206715971502136) (lf 7674737329858134196246) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 999886538786652302) (lf 1135024766928781398) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559197) (lf 138546787516500) (lf 12953559197) (lf 12953559197)) (node (lf 15101321425) (lf 8559955857719852957704) (lf 15101321425) (lf 15101321425)) (node (lf 3490077) (lf 1108016358136594464) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543577607) (lf 3490135) (lf 8707755023276515573828) (lf 1543577607)) (node (lf 11068532865973856010252) (lf 109963242962996) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535120453641) (lf 1130494775867523092) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 7674584201973245181964) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 25840603750411) (lf 13087522846) (lf 25840603750411) (lf 25840603750411)) (node (lf 99517816152213) (lf 819750793317302296) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449747527) (lf 891802896575283236) (lf 7449747527) (lf 7449747527)) (node (lf 16577896691) (lf 1107966880112705556) (lf 16577896691) (lf 16577896691))) (node (node (lf 963857191810515078) (lf 810737553727979550) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362543145) (lf 963870381587218472) (lf 4362543145) (lf 4362543145)) (node (lf 15034138824) (lf 1062958374113345606) (lf 15034138824) (lf 15034138824)) (node (lf 9445872513900345131196) (lf 9076897045045469675542) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10625756967207516225560) (lf 917528) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 516151) (lf 1130504670667014152) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 936823494652723208) (lf 1876131) (lf 1876131)) (node (lf 3260711) (lf 8781478931584518651940) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 8560226107782356140102) (lf 11208417415)) (node (lf 1433647) (lf 112163071557696) (lf 1433647) (lf 1433647)) (node (lf 128106595147913) (lf 140747891441684) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478765) (lf 9076870017950147264524) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5570207763) (lf 13423108168) (lf 5570207763) (lf 5570207763)) (node (lf 9002839869819446395028) (lf 963880277192015896) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62128917192781) (lf 1130504672680280102) (lf 62128917192781) (lf 62128917192781)) (node (lf 138554908754148) (lf 8560181044298291658772) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10330428896601853558792) (lf 918841537910636588) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516123) (lf 7527091331768779194412) (lf 516123) (lf 516123)) (node (lf 1728715) (lf 140751448268880) (lf 1728715) (lf 1728715)) (node (lf 3187075) (lf 936849882931986464) (lf 3187075) (lf 3187075))) (node (node (lf 1026919682631049378) (lf 10603528222) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1441187618913452064) (lf 1130538755527983112) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 7315693637) (lf 8707610875103090622472) (lf 7315693637) (lf 7315693637)) (node (lf 3522869) (lf 1153035864822644772) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 1153052357497307172) (lf 155653)) (node (lf 30239724216359) (lf 105563719991326) (lf 30239724216359) (lf 30239724216359)) (node (lf 17248559293) (lf 85221546655756) (lf 17248559293) (lf 17248559293)) (node (lf 15906709733) (lf 7674674271766769500168) (lf 15906709733) (lf 15906709733))) (node (node (lf 22541666164741) (lf 3228009) (lf 8707908146763358076998) (lf 22541666164741)) (node (lf 11142328842320922066958) (lf 138551351017536) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15638077641) (lf 1130494776001740822) (lf 15638077641) (lf 15638077641)) (node (lf 68726792233005) (lf 6789077437138304417806) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161191059) (lf 13691805772) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 7516880920) (lf 31339772698647) (lf 31339772698647)) (node (lf 15034097868) (lf 1130517866820010022) (lf 15034097868) (lf 15034097868)) (node (lf 2023543) (lf 1153035863748902932) (lf 2023543) (lf 2023543))) (node (node (lf 1286299) (lf 98966985932852) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 819750795330633774) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 1130534363923857512) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3350935) (lf 140749836845088) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3342661) (lf 7305793459875714990136) (lf 1335443)) (node (lf 57727112241189) (lf 14362001448) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 1130537656284774412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 1153030365385375752) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722763) (lf 3449251) (lf 9076861048134287851600) (lf 9597722763)) (node (lf 12953444525) (lf 14362214486) (lf 12953444525) (lf 12953444525)) (node (lf 44535388872717) (lf 101165472088096) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 9076536752677232869390) (lf 1957999) (lf 1957999))) (node (node (lf 810733704834072708) (lf 89620666875928) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968418983) (lf 918821190502776862) (lf 135801968418983) (lf 135801968418983)) (node (lf 12544308438262509879364) (lf 1130517868027969592) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 135805122822326) (lf 9076536757075279380502) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 990878240020267148) (lf 112163272949836) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575917) (lf 9298059833138968330294) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 140753461534830) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 1071971067906097184) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3211601) (lf 9003056044246666379320) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 100067235512366) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127008023044231) (lf 1071941932995690510) (lf 127008023044231) (lf 127008023044231)) (node (lf 1908841) (lf 1153055654153191432) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049477) (lf 3506559) (lf 1153056760375722092) (lf 95118293049477)) (node (lf 29140480991253) (lf 86868935032856) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306960629957) (lf 135247849324571) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946257) (lf 9076870019049658892302) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84022336846697872777953286) (lf 138549404860440) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737953558553) (lf 1008900880973791272) (lf 35737953558553) (lf 35737953558553)) (node (lf 14967038151) (lf 1062957274601717828) (lf 14967038151) (lf 14967038151)) (node (lf 1711436585663037532) (lf 8707800033984021921814) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 35736342749213) (lf 327704) (lf 35736342749213) (lf 35736342749213)) (node (lf 12684992669) (lf 1130481580922486792) (lf 12684992669) (lf 12684992669)) (node (lf 141302345474257) (lf 7674521149379438624776) (lf 141302345474257) (lf 141302345474257)) (node (lf 3473695) (lf 6789149506826970382372) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764852231) (lf 3490139) (lf 8781587035567761784900) (lf 4764852231)) (node (lf 130303739125925) (lf 12080513076) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874249) (lf 1130512368053829652) (lf 57729796874249) (lf 57729796874249)) (node (lf 13355938164705535279146) (lf 8560226075896518934540) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 96217938911371) (lf 11678277678) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702859493557) (lf 95665028186136) (lf 134702859493557) (lf 134702859493557)) (node (lf 7449665551) (lf 1044925283906158628) (lf 7449665551) (lf 7449665551)) (node (lf 9224480056519836713138) (lf 7305739396888977145876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13745439023113) (lf 89620801781790) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565532897460) (lf 963880277192015912) (lf 105565532897460) (lf 105565532897460)) (node (lf 761931) (lf 1130537660177088582) (lf 761931) (lf 761931)) (node (lf 210014640652350) (lf 891802890870751264) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1368227) (lf 95667980976156) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 936833943771676680) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 140746615422984) (lf 1990891) (lf 1990891)) (node (lf 3440941) (lf 7674737337554715590692) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 8707691956389057855526) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 117658348077086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 882790748511567884) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 9002839845076273135624) (lf 16443613413) (lf 16443613413))) (node (node (lf 9740205152082650513412) (lf 3244397) (lf 1153049061244076102) (lf 9740205152082650513412)) (node (lf 11745452175) (lf 13422690376) (lf 11745452175) (lf 11745452175)) (node (lf 8560226109437932765320) (lf 1130531059885998102) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127639725) (lf 738668406630514702) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 14362001475) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 711654505716105244) (lf 65424633159703) (lf 65424633159703)) (node (lf 7718215763) (lf 1130533259983028262) (lf 7718215763) (lf 7718215763)) (node (lf 974951) (lf 1153049057888632852) (lf 974951) (lf 974951))) (node (node (lf 1286173) (lf 963870386754863158) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 864786791604420654) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 140753058881640) (lf 8389402717) (lf 8389402717)) (node (lf 3547567) (lf 1062957271447273504) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3260743) (lf 7674737348549831868472) (lf 872488965)) (node (lf 31338833158153) (lf 95669054717996) (lf 31338833158153) (lf 31338833158153)) (node (lf 112713432342661) (lf 85221680873486) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 9076734907762302648328) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 3375485) (lf 1153055658985029712) (lf 13624270987)) (node (lf 12886327468) (lf 16912449648) (lf 12886327468) (lf 12886327468)) (node (lf 100344237589254090412032012) (lf 108862053597216) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584210991) (lf 7305739393590442262542) (lf 7584210991) (lf 7584210991))) (node (node (lf 810733704834072708) (lf 95660598911000) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968320663) (lf 7084333437505344225310) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308438262509764628) (lf 1130533261190987832) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7986815033) (lf 7674674279463350894614) (lf 7986815033) (lf 7986815033))) (node (node (lf 1302559) (lf 117653516222531) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 9298077857433082495048) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 140754334679156) (lf 14967038111) (lf 14967038111)) (node (lf 3211543) (lf 1062977062656868384) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 1153051259327840312) (lf 13221601413)) (node (lf 33538124849165) (lf 11677630510) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486466154191170060422) (lf 140754333843470) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161833) (lf 6789077436038792790028) (lf 7584161833) (lf 7584161833))) (node (node (lf 774704907278172292) (lf 548888) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64324987297813) (lf 5637472280) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117504253868195217548) (lf 17181925408) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657386792662171752) (lf 7674521155976508391444) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 118208171532435) (lf 918841536836894748) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655833) (lf 900818886352863272) (lf 3825655833) (lf 3825655833)) (node (lf 14430036119) (lf 1130538759554515012) (lf 14430036119) (lf 14430036119)) (node (lf 141304224719085) (lf 8707908120375079010326) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 53330676293663) (lf 12214255640) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564735) (lf 85221278220296) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 9076473698983914684424) (lf 843843) (lf 843843)) (node (lf 3178789) (lf 8707610890496253411364) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 8781695121958818873412) (lf 9597689991)) (node (lf 12684992653) (lf 112162400469046) (lf 12684992653) (lf 12684992653)) (node (lf 128106595147973) (lf 1130531059751780372) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 8707908114877520871436) (lf 16040943819) (lf 16040943819))) (node (node (lf 95667109314694) (lf 12080144436) (lf 95667109314694) (lf 95667109314694)) (node (lf 103915996881045) (lf 900818886352863256) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436448841) (lf 1071946881670430756) (lf 5436448841) (lf 5436448841)) (node (lf 68727329415221) (lf 8781478922788425629716) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 31337759301641) (lf 109964249595944) (lf 31337759301641) (lf 31337759301641)) (node (lf 12886417588) (lf 112157702848552) (lf 12886417588) (lf 12886417588)) (node (lf 1810643) (lf 1130531063778312272) (lf 1810643) (lf 1810643)) (node (lf 141304224555201) (lf 140748494503968) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 29140078370853) (lf 109961632350236) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 1062934733338279944) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 8560027915313891016712) (lf 1990819) (lf 1990819)) (node (lf 3457327) (lf 9076689887159191650340) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 8560226090190170095654) (lf 1597573)) (node (lf 127005875298439) (lf 11543085096) (lf 127005875298439) (lf 127005875298439)) (node (lf 1614019) (lf 936833944040112140) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 8560172030501967134728) (lf 16443547813) (lf 16443547813))) (node (node (lf 9195012228) (lf 3408241) (lf 1153056757825585222) (lf 9195012228)) (node (lf 16040452263) (lf 123158993305676) (lf 16040452263) (lf 16040452263)) (node (lf 15772262603) (lf 1130538756467507222) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 6125057700878335901710) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46731190542357) (lf 15033172035) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669491) (lf 85767544438812) (lf 135802102669491) (lf 135802102669491)) (node (lf 1089988771729391762) (lf 1130538757541249062) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896951) (lf 1153055654958497812) (lf 7986896951) (lf 7986896951))) (node (node (lf 33537050976269) (lf 1135012670153392192) (lf 33537050976269) (lf 33537050976269)) (node (lf 1466523) (lf 9298077843139431333934) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 1099008061853302892) (lf 6241820701) (lf 6241820701)) (node (lf 3227913) (lf 936857579513495584) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3375437) (lf 9076689898154307928120) (lf 1409392645)) (node (lf 1400875) (lf 109962706092076) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 828747553117241358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 9003056017858387312648) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 3473789) (lf 9076870068527682142312) (lf 42334217805837)) (node (lf 3691421747) (lf 900805692213133336) (lf 3691421747) (lf 3691421747)) (node (lf 114912724082829) (lf 127553751547936) (lf 114912724082829) (lf 114912724082829)) (node (lf 909359) (lf 9076626824669780443150) (lf 909359) (lf 909359))) (node (node (lf 17044108140551) (lf 112163272884248) (lf 17044108140551) (lf 17044108140551)) (node (lf 9076626847213796245654) (lf 7527136360068471586846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 1130538758749208632) (lf 65426780905495) (lf 65426780905495)) (node (lf 206716105818168) (lf 1153022669743390742) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 10551816850933027127310) (lf 13087146068) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8389107741) (lf 9298122893429356281928) (lf 8389107741) (lf 8389107741)) (node (lf 193520556802080) (lf 7231790284410349322248) (lf 193520556802080) (lf 193520556802080)) (node (lf 3375389) (lf 1099008059235991584) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 1153056756886061112) (lf 7231862348606289805445)) (node (lf 11068532865973856059428) (lf 138550143057966) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259987013) (lf 738675560972320788) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542600) (lf 1107962482066194444) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7527046286980775231620) (lf 13087506460) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716973740197) (lf 783720896249823256) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898083468) (lf 1130504672546062372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1990771) (lf 936830091722489876) (lf 1990771) (lf 1990771))) (node (node (lf 118209782210711) (lf 107212853608476) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639465) (lf 900819985864507432) (lf 3825639465) (lf 3825639465)) (node (lf 135804116066455) (lf 1130517868967493702) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224653501) (lf 1153051257046138902) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 53330676293657) (lf 688152) (lf 53330676293657) (lf 53330676293657)) (node (lf 532543) (lf 747682759421771784) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 828737101985218568) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 7674674287159932289060) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 9076861041537218084932) (lf 10134610055)) (node (lf 130304812884133) (lf 12214730806) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614601) (lf 1130534358286712852) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 1153049057351761932) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 12886237248) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 918839882200645656) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7583965257) (lf 140748495478820) (lf 7583965257) (lf 7583965257)) (node (lf 68727329169461) (lf 7674728321559367811092) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31338296188937) (lf 10939662376) (lf 31338296188937) (lf 31338296188937)) (node (lf 499739) (lf 6715398563727063498796) (lf 499739) (lf 499739)) (node (lf 1827019) (lf 1130534362313244752) (lf 1827019) (lf 1827019)) (node (lf 17248813248) (lf 1107976775717404704) (lf 17248813248) (lf 17248813248))) (node (node (lf 88255274414894044026257412) (lf 123155772080156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238779568160) (lf 1098963530357309448) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852597349) (lf 6789149491433807593480) (lf 7852597349) (lf 7852597349)) (node (lf 3391797) (lf 8781587017975575740452) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 9003056034351061729318) (lf 1597575)) (node (lf 1035927981061849222) (lf 12885426216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 1062934733606715404) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 7674737322161552801800) (lf 7986815079) (lf 7986815079))) (node (node (lf 13422895238) (lf 3252619) (lf 9076843033735778336848) (lf 13422895238)) (node (lf 96218744414351) (lf 15033172052) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388921925) (lf 90170355646496) (lf 44535388921925) (lf 44535388921925)) (node (lf 1067481769849749676) (lf 7674584203072756809742) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83417800140907063963435012) (lf 1597552) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107859607) (lf 900805693018800156) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327672045637) (lf 1130511270958104632) (lf 64327672045637) (lf 64327672045637)) (node (lf 135805928259798) (lf 1107967979624333334) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 85837127663781805736280076) (lf 109958679560227) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2056347) (lf 900818889037381684) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 1130538762238869612) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 1107994367903711264) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 8781587028970692018232) (lf 4630683653)) (node (lf 11611234443) (lf 123156845821996) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 1044920335231418382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 9003074032256896827400) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797121271134789636) (lf 3383707) (lf 9076870070726705397868) (lf 9887797121271134789636)) (node (lf 12282388627) (lf 864777994168942616) (lf 12282388627) (lf 12282388627)) (node (lf 121510062301381) (lf 130852286480416) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040935598) (lf 8781587005880947834894) (lf 16040935598) (lf 16040935598))) (node (node (lf 30238650327059) (lf 117653516083224) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558581) (lf 9298059819944828796958) (lf 35737953558581) (lf 35737953558581)) (node (lf 1540295949585793046) (lf 936856485035114564) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 2072827) (lf 8560181045397803286550) (lf 2072827) (lf 2072827))) (node (node (lf 999903581552459926) (lf 1135030264486920288) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16980123837) (lf 138005084799003) (lf 16980123837) (lf 16980123837)) (node (lf 17248821471) (lf 8707529810309797806088) (lf 17248821471) (lf 17248821471)) (node (lf 3522845) (lf 140753461166112) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 9076689904751377694788) (lf 2617319431)) (node (lf 11611234469) (lf 112162266251316) (lf 11611234469) (lf 11611234469)) (node (lf 57729259986953) (lf 828747553519894548) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638249672) (lf 7305739392490930634764) (lf 15638249672) (lf 15638249672))) (node (node (lf 2080497675) (lf 1335336) (lf 2080497675) (lf 2080497675)) (node (lf 134702322573477) (lf 864786790262095896) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436399631) (lf 1130512369127571492) (lf 5436399631) (lf 5436399631)) (node (lf 16443662547) (lf 140747420729364) (lf 16443662547) (lf 16443662547))) (node (node (lf 963870386419851410) (lf 878301993499017246) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362543129) (lf 100063074762792) (lf 4362543129) (lf 4362543129)) (node (lf 1835222) (lf 1130533262130511942) (lf 1835222) (lf 1835222)) (node (lf 9445872513900345000124) (lf 1153055655092715542) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10625756967207516209176) (lf 16912449560) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228243487) (lf 882790748243132424) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 1044909887320227848) (lf 1925351) (lf 1925351)) (node (lf 3309863) (lf 9002839860469435924516) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 8707800060372300988486) (lf 13355901063)) (node (lf 25841409253391) (lf 12885590080) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027399365) (lf 140754333892628) (lf 14027399365) (lf 14027399365)) (node (lf 62129722662989) (lf 6051198666989325418510) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 3422740499) (lf 13422362691) (lf 3422740499) (lf 3422740499)) (node (lf 9002857884217955877012) (lf 109958679560216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396716473473078755400) (lf 1130511269750145062) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1135041812513980596) (lf 8707754996888236507156) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10330428900450345582600) (lf 94568939421740) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 417835) (lf 7896107278036934131756) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 140754334384208) (lf 2056403) (lf 2056403)) (node (lf 3195139) (lf 1044936275599491104) (lf 3195139) (lf 3195139))) (node (node (lf 1026915284114751620) (lf 94568603549726) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575609) (lf 140747891343368) (lf 12953575609) (lf 12953575609)) (node (lf 7315693605) (lf 8781397851398063046664) (lf 7315693605) (lf 7315693605)) (node (lf 3359031) (lf 8707908128071660404772) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155659) (lf 3391803) (lf 7305739406784581795878) (lf 155659)) (node (lf 88858040197222780681601030) (lf 109961766567966) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17248559289) (lf 738675560435449868) (lf 17248559289) (lf 17248559289)) (node (lf 16443580645) (lf 8560117987306438590472) (lf 16443580645) (lf 16443580645))) (node (node (lf 40134926082057) (lf 3309929) (lf 8781695123058330501190) (lf 40134926082057)) (node (lf 11142328850567594852366) (lf 112163608428616) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027399305) (lf 828747553654112278) (lf 14027399305) (lf 14027399305)) (node (lf 110016824881924623630630988) (lf 8559964868217642598414) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12013723795) (lf 1335380) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 117655261069336) (lf 65424767508519) (lf 65424767508519)) (node (lf 15034097864) (lf 1044926383417786406) (lf 15034097864) (lf 15034097864)) (node (lf 974963) (lf 8707908119275567382548) (lf 974963) (lf 974963))) (node (node (lf 1302683) (lf 107214463991860) (lf 1302683) (lf 1302683)) (node (lf 1548443) (lf 819750797209681966) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 1099005862830047336) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 891820483057057824) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3162439) (lf 7674728341350577111096) (lf 1597587)) (node (lf 31338833174537) (lf 15033172008) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 140754333827084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 8560226073697495678984) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 3539321) (lf 1153051260938453072) (lf 11476770955)) (node (lf 12886327468) (lf 138552827412566) (lf 12886327468) (lf 12886327468)) (node (lf 59928820162573) (lf 138001057775648) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584211047) (lf 1153011674090078222) (lf 7584211047) (lf 7584211047))) (node (node (lf 85771907383428) (lf 107212852920344) (lf 85771907383428) (lf 85771907383428)) (node (lf 135801968418967) (lf 86868935114782) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544200348022960848916) (lf 1044936279022436408) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1112522164304265398) (lf 1153011674626949142) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 990895282651873428) (lf 112163273179212) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575901) (lf 963870383332311094) (lf 4362575901) (lf 4362575901)) (node (lf 16980353181) (lf 140754334629998) (lf 16980353181) (lf 16980353181)) (node (lf 3195157) (lf 1098992666072973344) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221568645) (lf 3244369) (lf 1153049060304551992) (lf 13221568645)) (node (lf 1417261) (lf 105564793733166) (lf 1417261) (lf 1417261)) (node (lf 1035945575462789314) (lf 1130534357884059662) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7584161895) (lf 1153056753664835592) (lf 7584161895) (lf 7584161895))) (node (node (lf 112710479093893) (lf 3539327) (lf 1153056760509939822) (lf 112710479093893)) (node (lf 31339638464533) (lf 98959536488472) (lf 31339638464533) (lf 31339638464533)) (node (lf 121509793800333) (lf 135250333057056) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913489) (lf 1153052356020912142) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84023517438318590189256710) (lf 138551552344088) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362543159) (lf 819750793317302312) (lf 4362543159) (lf 4362543159)) (node (lf 16577716439) (lf 1130533261996294212) (lf 16577716439) (lf 16577716439)) (node (lf 1711436585663037500) (lf 8781587010278994346006) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 53328528793629) (lf 11543085080) (lf 53328528793629) (lf 53328528793629)) (node (lf 16980091053) (lf 698139315229851656) (lf 16980091053) (lf 16980091053)) (node (lf 17248821457) (lf 8559964864919107715080) (lf 17248821457) (lf 17248821457)) (node (lf 3490079) (lf 7305658340891777351716) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617434119) (lf 3539291) (lf 9076734940747651481668) (lf 2617434119)) (node (lf 12684992677) (lf 138550545711156) (lf 12684992677) (lf 12684992677)) (node (lf 12101532530700077023300) (lf 936833944576983060) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040960235) (lf 8707800028486463782924) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911367) (lf 11677491246) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973625493) (lf 1135002771930857496) (lf 101716973625493) (lf 101716973625493)) (node (lf 1504262754050588742) (lf 1130531060825522212) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 2007157) (lf 7674674278363839266836) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301653) (lf 1135014319085289502) (lf 31337759301653) (lf 31337759301653)) (node (lf 105565532897460) (lf 109958679560232) (lf 105565532897460) (lf 105565532897460)) (node (lf 680011) (lf 1130538759688732742) (lf 680011) (lf 680011)) (node (lf 25636552766) (lf 936838887815544864) (lf 25636552766) (lf 25636552766))) (node (node (lf 1400995) (lf 98966515908636) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 1130517864806744072) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 6125057697579801018376) (lf 1925315) (lf 1925315)) (node (lf 3457325) (lf 8560181053094384680996) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 8781478932684030279718) (lf 1138821)) (node (lf 100617059360903) (lf 123155906297886) (lf 100617059360903) (lf 100617059360903)) (node (lf 581699) (lf 1130511268005314572) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 1153022668803866632) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605869319544422404) (lf 3309933) (lf 9076861042636729712710) (lf 79791760605869319544422404)) (node (lf 16040452267) (lf 138551887888456) (lf 16040452267) (lf 16040452267)) (node (lf 1663051) (lf 1062934734277804054) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 936826793187606542) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 15944596496403) (lf 14362894422) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407855638) (lf 810733698323644444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704933395) (lf 1071947981182058534) (lf 5704933395) (lf 5704933395)) (node (lf 974935) (lf 9076861015148939018260) (lf 974935) (lf 974935))) (node (node (lf 18143888187405) (lf 963877534855512118) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564827) (lf 9298023799943902789678) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 140754334580840) (lf 6510321693) (lf 6510321693)) (node (lf 3383707) (lf 1098986069003108384) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 8560181064089500958776) (lf 1409359877)) (node (lf 57728185999397) (lf 98967589650476) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907840311429) (lf 137998239006734) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040927463) (lf 1153035862943596552) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 1153056758496673872) (lf 7453250302387237781643)) (node (lf 1573038) (lf 85764591550488) (lf 1573038) (lf 1573038)) (node (lf 100344827939109294114947084) (lf 138001997414432) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909419) (lf 7674674275065304383502) (lf 909419) (lf 909419))) (node (node (lf 98966516703364) (lf 98966985670680) (lf 98966516703364) (lf 98966516703364)) (node (lf 7010591510958326464662) (lf 7527055295275178770462) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 1071957876786708536) (lf 1761367) (lf 1761367)) (node (lf 7852597305) (lf 8707691947592964833302) (lf 7852597305) (lf 7852597305))) (node (node (lf 18144022421519) (lf 117660831105108) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389107765) (lf 109958679658568) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 140754334695542) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 1071984262045827104) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3473749) (lf 9076870042139403075640) (lf 11074183301)) (node (lf 59927477723173) (lf 117659421818926) (lf 59927477723173) (lf 59927477723173)) (node (lf 1035945575395639430) (lf 698140415546802196) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129453998121) (lf 8559964867118130970636) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 918820095354028164) (lf 1597464) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93091568025198314593337380) (lf 117653515862040) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707800064226900869260) (lf 747687708499165220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792662171728) (lf 8707538824106122330132) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 118209782145171) (lf 89620667334684) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953542169) (lf 918833285130780712) (lf 35737953542169) (lf 35737953542169)) (node (lf 16577650839) (lf 140750642962500) (lf 16577650839) (lf 16577650839)) (node (lf 141304224719069) (lf 9076843001849941131286) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 35736342732825) (lf 12885426200) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592311) (lf 137997836353544) (lf 4362592311) (lf 4362592311)) (node (lf 843811) (lf 1153003977105915912) (lf 843811) (lf 843811)) (node (lf 3195173) (lf 9002758795676143108132) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 9003056050843736145988) (lf 10134560903)) (node (lf 15906349229) (lf 12214501430) (lf 15906349229) (lf 15906349229)) (node (lf 110514274869385) (lf 1062934734143586324) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 8781695091172493295628) (lf 16040943787) (lf 16040943787))) (node (node (lf 95668115988618) (lf 12215148598) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702859460773) (lf 864791188308672536) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510223437) (lf 1130534359360454692) (lf 6510223437) (lf 6510223437)) (node (lf 8389566549) (lf 9002839851673342902292) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143619751945) (lf 112155286634531) (lf 18143619751945) (lf 18143619751945)) (node (lf 516157) (lf 1135019264605519912) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 1062963871671484496) (lf 1810635) (lf 1810635)) (node (lf 17249042656) (lf 828753594659684384) (lf 17249042656) (lf 17249042656))) (node (node (lf 88253503491431971867082756) (lf 112160655638556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1581121) (lf 1130533257969762312) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 8707601867903835865096) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506479) (lf 1153030367264423972) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 8707800042780114944038) (lf 1138823)) (node (lf 819750800901554310) (lf 11677319208) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630403) (lf 1130517865075179532) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 8707745983091911983112) (lf 15369543845) (lf 15369543845))) (node (node (lf 109960357789828) (lf 3457393) (lf 8707908152260916215888) (lf 109960357789828)) (node (lf 12819226767) (lf 13691125836) (lf 12819226767) (lf 12819226767)) (node (lf 13758980235) (lf 140747554906134) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 6789140487533087719438) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46732801155093) (lf 15033983072) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 7084333436405832597532) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135158341) (lf 140748629696550) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 828744798566613014) (lf 7986667575) (lf 7986667575))) (node (node (lf 51129237020685) (lf 1135014321366990912) (lf 51129237020685) (lf 51129237020685)) (node (lf 2056371) (lf 1135002771931168814) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 1130537662727225452) (lf 8389369933) (lf 8389369933)) (node (lf 3260681) (lf 1044943972181000224) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 1153030368606601272) (lf 2483134469)) (node (lf 3154485291) (lf 112161729380396) (lf 3154485291) (lf 3154485291)) (node (lf 1026930679425286276) (lf 1130511268139532302) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577847527) (lf 9076842994153359736840) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887652997285959254020) (lf 3506557) (lf 1153052362060709992) (lf 9887652997285959254020)) (node (lf 12282405043) (lf 85767544340504) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871749) (lf 138004279394336) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040935654) (lf 8560172033800502018062) (lf 16040935654) (lf 16040935654))) (node (node (lf 30238650343447) (lf 10939432984) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 7527172388865490616350) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1540295949585891398) (lf 140754334187576) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 1693418338862825528) (lf 8707745990788493377558) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10551816850382935736334) (lf 138549404860500) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559221) (lf 1135017065582559304) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401323032608) (lf 7305577260705321746440) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3391773) (lf 1108015258624950304) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3408215) (lf 7674737355146901635140) (lf 1105927)) (node (lf 11068532857727317475340) (lf 100067638165556) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 40136939708425) (lf 1130493676355878932) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638249700) (lf 140746883858444) (lf 15638249700) (lf 15638249700))) (node (node (lf 918828892453707908) (lf 10940039198) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101716973740181) (lf 963864884028997656) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436432455) (lf 882795697320525860) (lf 5436432455) (lf 5436432455)) (node (lf 7986913395) (lf 1062930883167911956) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145159) (lf 1134996726765027356) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825639449) (lf 918834384642424872) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 1044943975603830854) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664527037) (lf 9076870023447705403414) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10625612834976808796184) (lf 14362001432) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4228309039) (lf 1130494775062216712) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 882780298318970888) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 8560118002699601379364) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 1153051260133146692) (lf 11208351879)) (node (lf 130303739076749) (lf 138550679928886) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012103) (lf 1130537656821645332) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930667) (lf 9076861010750892507148) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1543675923) (lf 12885450816) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 105560632983576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7584096337) (lf 140754334023716) (lf 7584096337) (lf 7584096337)) (node (lf 139104664576181) (lf 8560172037099036901396) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10330320810210796666888) (lf 13087146024) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516147) (lf 7084333445201925619756) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 1130537660848177232) (lf 2056415) (lf 2056415)) (node (lf 141304157438144) (lf 140748628738080) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 99517413499013) (lf 10469900316) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702560) (lf 1130537656016338952) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7047258181) (lf 7674593206973476683784) (lf 7047258181) (lf 7047258181)) (node (lf 3424565) (lf 9002947946860493013028) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 1153049059096592422) (lf 1204363)) (node (lf 8486322024707295297670) (lf 13422362664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 1130533258238197772) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 8560181037701221892104) (lf 7047274567) (lf 7047274567))) (node (node (lf 13422895236) (lf 3375481) (lf 1153049061915164752) (lf 13422895236)) (node (lf 131403384971431) (lf 917588) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551710789) (lf 137999715434528) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135037413930401964) (lf 8560027918612425900046) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 83418980840614172431630340) (lf 16912769148) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669479) (lf 900805694897848348) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995510293) (lf 891813891691561016) (lf 51132995510293) (lf 51132995510293)) (node (lf 135805928259766) (lf 140747554947094) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 85837127663780156267462668) (lf 109964249923656) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150015983770) (lf 9298059832039456702516) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980386013) (lf 140754334613612) (lf 16980386013) (lf 16980386013)) (node (lf 3244301) (lf 140750776483872) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 1153035866164822072) (lf 4630814725)) (node (lf 15772000427) (lf 11543642156) (lf 15772000427) (lf 15772000427)) (node (lf 127008023060679) (lf 1130531059349127182) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 9076861008551869251592) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049483) (lf 3408255) (lf 1153052362329145452) (lf 95118293049483)) (node (lf 16308953267) (lf 900806791724777496) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323589) (lf 138004682096672) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040902830) (lf 9076842997451894620174) (lf 16040902830) (lf 16040902830))) (node (node (lf 47830836371475) (lf 117660831105048) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772813337) (lf 819749693805658152) (lf 31339772813337) (lf 31339772813337)) (node (lf 14430134471) (lf 1130517868833275972) (lf 14430134471) (lf 14430134471)) (node (lf 2056435) (lf 9076689879462610255894) (lf 2056435) (lf 2056435))) (node (node (lf 999903581552459918) (lf 138551552344176) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685058221) (lf 698134917183275016) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490641) (lf 1153002877594271752) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359007) (lf 1108019656671526944) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 1153030369411907652) (lf 4764803079)) (node (lf 11611234445) (lf 12080283700) (lf 11611234445) (lf 11611234445)) (node (lf 57729796874309) (lf 1130504671472320532) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638233288) (lf 7674674273965792755724) (lf 15638233288) (lf 15638233288))) (node (node (lf 3154239499) (lf 11544059948) (lf 3154239499) (lf 3154239499)) (node (lf 134702322573461) (lf 918829986595848216) (lf 134702322573461) (lf 134702322573461)) (node (lf 7449747471) (lf 936838887815544859) (lf 7449747471) (lf 7449747471)) (node (lf 16443662515) (lf 6789140490831622602772) (lf 16443662515) (lf 16443662515))) (node (node (lf 963870385950048390) (lf 864780749256523806) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825541145) (lf 1135007169977434152) (lf 3825541145) (lf 3825541145)) (node (lf 1753288) (lf 1071965573368102982) (lf 1753288) (lf 1753288)) (node (lf 9445872513899808129212) (lf 1153056754604359702) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 303139) (lf 86871887822876) (lf 303139) (lf 303139)) (node (lf 516143) (lf 1130511267736879112) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 1062924286098145288) (lf 1990887) (lf 1990887)) (node (lf 3326247) (lf 1153022670682914852) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 8781587036667273412678) (lf 13356032135)) (node (lf 34637770711055) (lf 117660629778496) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035269) (lf 137998775877654) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930637) (lf 8559955861018387841038) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5570224147) (lf 13423370312) (lf 5570224147) (lf 5570224147)) (node (lf 9002857885867424645268) (lf 1135017065582231576) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709085556937) (lf 891803996086911014) (lf 123709085556937) (lf 123709085556937)) (node (lf 138554908754100) (lf 9076689878363098628116) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1269787) (lf 107213927350316) (lf 1269787) (lf 1269787)) (node (lf 11584834534455200006170) (lf 9298059827641410191404) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728667) (lf 1062977065811017832) (lf 1728667) (lf 1728667)) (node (lf 3219847) (lf 1062950674377408544) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682161262724) (lf 95668115193886) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 141300197744825) (lf 140754333794312) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564549) (lf 1153012773199069192) (lf 7852564549) (lf 7852564549)) (node (lf 3408183) (lf 9003056033251550101540) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286739) (lf 3473723) (lf 7674674288259443916838) (lf 286739)) (node (lf 88859811084653856798556166) (lf 112160789856286) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1153027620231151800) (lf 828747552983023628) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241477) (lf 8707691939896383438856) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740061028098481635332) (lf 3342697) (lf 9003056051943247773766) (lf 9740061028098481635332)) (node (lf 11142328850567594819598) (lf 13422461000) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107132035209) (lf 891797948437413910) (lf 128107132035209) (lf 128107132035209)) (node (lf 110016382146554406048989228) (lf 9076473702282449567758) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161207443) (lf 688195) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508503) (lf 123152819290136) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159329734856) (lf 1130531060959739942) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986896983) (lf 9003056024455457079316) (lf 7986896983) (lf 7986896983))) (node (node (lf 1269907) (lf 963869287243235380) (lf 1269907) (lf 1269907)) (node (lf 2056381) (lf 9297978763947629002798) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 1130537662458789992) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 936856480001851424) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 8560172056890246201400) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 917544) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 698139315632504846) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 8707800026287440527368) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624254603) (lf 3187075) (lf 9076870055333542608976) (lf 13624254603)) (node (lf 12886327468) (lf 15033303136) (lf 12886327468) (lf 12886327468)) (node (lf 59928551661581) (lf 107762541953056) (lf 59928551661581) (lf 59928551661581)) (node (lf 925807) (lf 6789149494732342476814) (lf 925807) (lf 925807))) (node (node (lf 98966516703378) (lf 107212987154456) (lf 98966516703378) (lf 98966516703378)) (node (lf 105015642742935) (lf 6420241643651337650206) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308438262509879316) (lf 1130531062167699512) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986913385) (lf 9076545764274534137878) (lf 7986913385) (lf 7986913385))) (node (node (lf 990895282651873420) (lf 1135019269370642508) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8389140541) (lf 918844280784126024) (lf 8389140541) (lf 8389140541)) (node (lf 15101321431) (lf 1130538762775740532) (lf 15101321431) (lf 15101321431)) (node (lf 3277077) (lf 1107999865461932064) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3375445) (lf 8781713129760258621496) (lf 10000375941)) (node (lf 24741897609229) (lf 109962840309806) (lf 24741897609229) (lf 24741897609229)) (node (lf 963880284776317062) (lf 1130537656418992142) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584161893) (lf 6051171644292049518604) (lf 7584161893) (lf 7584161893))) (node (node (lf 112711552835717) (lf 13086916643) (lf 1153056760912593012) (lf 112711552835717)) (node (lf 64325255864357) (lf 105557411561496) (lf 64325255864357) (lf 64325255864357)) (node (lf 130305886822541) (lf 138005219033120) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722695761) (lf 1153056754067488782) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84023517546404981246148614) (lf 810737553593761820) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772715033) (lf 900815587817930792) (lf 31339772715033) (lf 31339772715033)) (node (lf 14967038103) (lf 1130534361507938372) (lf 14967038103) (lf 14967038103)) (node (lf 1711436585662906428) (lf 9076734915458884042774) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 35736342749209) (lf 11677319192) (lf 35736342749209) (lf 35736342749209)) (node (lf 16980091037) (lf 698140414741495816) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214564942032) (lf 8707538817509052563464) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244321) (lf 7674593222366639472676) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 1153035866970128452) (lf 4764917767)) (node (lf 11611185293) (lf 105565330604086) (lf 11611185293) (lf 11611185293)) (node (lf 114912455614661) (lf 1130517865612050452) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726091) (lf 8781587004781436207116) (lf 15906726091) (lf 15906726091))) (node (node (lf 783713206178758790) (lf 13087653934) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025317) (lf 819754091852234776) (lf 134702591025317) (lf 134702591025317)) (node (lf 1504262754050588686) (lf 1062939682415673380) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 8389566579) (lf 8560117993903508357140) (lf 8389566579) (lf 8389566579))) (node (node (lf 18143619768329) (lf 100066497314856) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416630964) (lf 1135017065582231592) (lf 12416630964) (lf 12416630964)) (node (lf 1558296054108602394) (lf 140754334302278) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 25636487230) (lf 1044925280483049504) (lf 25636487230) (lf 25636487230))) (node (node (lf 1466531) (lf 100066027552796) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 1044920334828765192) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 6789140484234552836104) (lf 1925283) (lf 1925283)) (node (lf 3359023) (lf 8781541981979301953572) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 9002839861568947552294) (lf 1204357)) (node (lf 127005875364007) (lf 10604118046) (lf 127005875364007) (lf 127005875364007)) (node (lf 614467) (lf 891797947766325260) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 7305793433487435923464) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205152083657170950) (lf 3285391) (lf 1153051260267364422) (lf 9740205152083657170950)) (node (lf 12819226791) (lf 13690896460) (lf 12819226791) (lf 12819226791)) (node (lf 630859) (lf 1071941933532561430) (lf 630859) (lf 630859)) (node (lf 139104127590605) (lf 1107963581577822222) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46731190509587) (lf 15033172003) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107957927) (lf 819740897712603164) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309215443) (lf 1130534359494672422) (lf 16309215443) (lf 16309215443)) (node (lf 974903) (lf 1153051256911921172) (lf 974903) (lf 974903))) (node (node (lf 33537319477261) (lf 107214598438966) (lf 33537319477261) (lf 33537319477261)) (node (lf 2056383) (lf 900815590502498350) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 1071986464089030764) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 1107993268392067104) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 8707755016679445807160) (lf 2483101701)) (node (lf 57727112224777) (lf 100067101294636) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026932878649893058) (lf 738675560569667598) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577798375) (lf 8707908112678497615880) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3416479) (lf 9076861061328427384936) (lf 1155085)) (node (lf 1573036) (lf 774704900767711256) (lf 1573036) (lf 1573036)) (node (lf 114912724082885) (lf 114359611818016) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960495) (lf 8560117990604973473806) (lf 7449960495) (lf 7449960495))) (node (node (lf 1237015) (lf 100066497314840) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 783713202218582046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003847) (lf 1130534360702631992) (lf 65426781003847) (lf 65426781003847)) (node (lf 206716105818216) (lf 8781478923887937257494) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 10551681742394114621454) (lf 123158389325908) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 4094009373) (lf 1135017065582329928) (lf 4094009373) (lf 4094009373)) (node (lf 193520556802128) (lf 8707493781512778776584) (lf 193520556802128) (lf 193520556802128)) (node (lf 3424537) (lf 1108013059601661984) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 1153052358839484472) (lf 13221666949)) (node (lf 59926403915789) (lf 123156980039726) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 85222083526676) (lf 1646665) (lf 1646665)) (node (lf 7047028777) (lf 1153003977374351372) (lf 7047028777) (lf 7047028777))) (node (node (lf 918828891447050372) (lf 10940022812) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 123151745089560) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898132620) (lf 1130494776941264932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792662138960) (lf 1153003977911222292) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 100615985488007) (lf 107212853379100) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543157) (lf 98961684070440) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164807) (lf 140754334285892) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719037) (lf 1153049058022850582) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 53328528777241) (lf 13422362648) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592303) (lf 738675560167014408) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 738665108095631368) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 1153012775078117412) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 9076843027138708570180) (lf 11208302727)) (node (lf 15906218125) (lf 117659958689846) (lf 15906218125) (lf 15906218125)) (node (lf 14027399367) (lf 1130533258775068692) (lf 14027399367) (lf 14027399367)) (node (lf 15772246187) (lf 9003056020057410568204) (lf 15772246187) (lf 15772246187))) (node (node (lf 95668115988614) (lf 12214362166) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702859460757) (lf 963870381587218456) (lf 134702859460757) (lf 134702859460757)) (node (lf 7583965261) (lf 1130537657895387172) (lf 7583965261) (lf 7583965261)) (node (lf 8389566517) (lf 1153022669609173012) (lf 8389566517) (lf 8389566517))) (node (node (lf 31338296188949) (lf 112163272884264) (lf 31338296188949) (lf 31338296188949)) (node (lf 499763) (lf 7516880936) (lf 499763) (lf 499763)) (node (lf 2056413) (lf 1130533262801600592) (lf 2056413) (lf 2056413)) (node (lf 17249042624) (lf 936839987327189024) (lf 17249042624) (lf 17249042624))) (node (node (lf 88255274378863047984037892) (lf 10469670940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806208975238779568160) (lf 1071941932593037320) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876069) (lf 8781388844198808289288) (lf 1876069) (lf 1876069)) (node (lf 3522863) (lf 8560226089090658467876) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1153035864956862502) (lf 1204359)) (node (lf 1035927981531652258) (lf 12080021544) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663171) (lf 1044920335097200652) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 9076680864566774104072) (lf 1892455) (lf 1892455))) (node (node (lf 109960357789828) (lf 3482023) (lf 8781695128555888640080) (lf 109960357789828)) (node (lf 16040583343) (lf 138552156323916) (lf 16040583343) (lf 16040583343)) (node (lf 1053954476615417994) (lf 140747891458070) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1135037413930598604) (lf 7231862345302922264590) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 29139004465157) (lf 1335408) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015777091735) (lf 7379508363183486566428) (lf 105015777091735) (lf 105015777091735)) (node (lf 46734814781461) (lf 140754334040102) (lf 46734814781461) (lf 46734814781461)) (node (lf 135805995245751) (lf 1062931982679539734) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 85837127537679366701088780) (lf 918844280247222307) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1400987) (lf 7084369478396991160372) (lf 1400987) (lf 1400987)) (node (lf 6241755165) (lf 1108015258624950299) (lf 6241755165) (lf 6241755165)) (node (lf 3293449) (lf 1062958370958917664) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 8560226100085774745656) (lf 4630618117)) (node (lf 3154468875) (lf 11543412780) (lf 3154468875) (lf 3154468875)) (node (lf 1026932878448541828) (lf 1130512367651176462) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 1153049057083326472) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797112474035109892) (lf 3539325) (lf 1153055660595642472) (lf 9887797112474035109892)) (node (lf 12148170899) (lf 85769423388696) (lf 12148170899) (lf 12148170899)) (node (lf 112713566560397) (lf 129752774836256) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877742) (lf 8707745986390446866446) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47830836387863) (lf 13086916632) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 900806792530427934) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1540278906820018198) (lf 891820488761327684) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 206716105719864) (lf 1153029266813255702) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 855771350710796430) (lf 1135024764781297750) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559213) (lf 1135019264605585484) (lf 12953559213) (lf 12953559213)) (node (lf 193520556703776) (lf 7674512142180183867400) (lf 193520556703776) (lf 193520556703776)) (node (lf 3440925) (lf 140753326932000) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 8560181070686570725444) (lf 1006706695)) (node (lf 11068532865973856059404) (lf 105565196386356) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874311) (lf 747682760227078164) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108541542600) (lf 7305649320498383061004) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1171471) (lf 10603749406) (lf 1171471) (lf 1171471)) (node (lf 134702591025331) (lf 94565516541976) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436432399) (lf 891802890870751259) (lf 5436432399) (lf 5436432399)) (node (lf 13651122103080490516530) (lf 1098959680723746836) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 819742003734659206) (lf 1135014318951071772) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737953443865) (lf 100061195714600) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101255881) (lf 1130531063107223622) (lf 15101255881) (lf 15101255881)) (node (lf 9445872513900345131228) (lf 1153052356557783062) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10625756950164884652056) (lf 15033171992) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228309023) (lf 828747552714588168) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 891787497707929608) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 8707691955289546227748) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 1153052359644790852) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 109964048269376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13490512009) (lf 1130538756333289492) (lf 13490512009) (lf 13490512009)) (node (lf 62129722712141) (lf 1153051256375050252) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 3422724115) (lf 13087801408) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424759956) (lf 109956800512024) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62127843418185) (lf 828753601303609382) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104664461493) (lf 7674737328758622568468) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10330428900450345598996) (lf 138551552344104) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516139) (lf 9297942734051098345516) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 1130538760359821392) (lf 1826971) (lf 1826971)) (node (lf 3162371) (lf 891813885987192864) (lf 3162371) (lf 3162371))) (node (node (lf 810742502000967812) (lf 138548935098396) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1441187619047669792) (lf 1107970729612066824) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7047258149) (lf 8560036922513145774088) (lf 7047258149) (lf 7047258149)) (node (lf 3473717) (lf 9076734923155465437220) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335435) (lf 3260741) (lf 9076861025044543668262) (lf 1335435)) (node (lf 31338833174565) (lf 13690830888) (lf 31338833174565) (lf 31338833174565)) (node (lf 55531042086981) (lf 1071941932861472780) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274535) (lf 8707754990291166740488) (lf 7047274535) (lf 7047274535))) (node (node (lf 1138699) (lf 3408249) (lf 8781713142954398154832) (lf 1138699)) (node (lf 131403384938639) (lf 16912449620) (lf 131403384938639) (lf 131403384938639)) (node (lf 42336231399437) (lf 91269867290656) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298226494919463764140) (lf 8781388847497343172622) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339626131) (lf 16912449603) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669463) (lf 819741997224230942) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327672045589) (lf 1130512370469748792) (lf 64327672045589) (lf 64327672045589)) (node (lf 135805928128694) (lf 7305649325995941199894) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 103914386137229) (lf 1135017070347386952) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548349) (lf 918833285667848244) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 1130537662861443182) (lf 15101304989) (lf 15101304989)) (node (lf 3260685) (lf 1044949469739221024) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9463472261) (lf 3490127) (lf 8707908139066776682552) (lf 9463472261)) (node (lf 11745452171) (lf 138550008840236) (lf 11745452171) (lf 11745452171)) (node (lf 118210990497927) (lf 1062934733740933134) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 1153051256106614792) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093899) (lf 3441023) (lf 9076897092324469669996) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 918821190502694936) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724033677) (lf 134150821412896) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 1153049057485979662) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832446984211) (lf 7516479512) (lf 47832446984211) (lf 47832446984211)) (node (lf 3825655861) (lf 900814488306286632) (lf 3825655861) (lf 3825655861)) (node (lf 16577650899) (lf 1044942876092203076) (lf 16577650899) (lf 16577650899)) (node (lf 2056427) (lf 1153030366324899862) (lf 2056427) (lf 2056427))) (node (node (lf 8191210140077751713934) (lf 10469212184) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058205) (lf 1130480481410842632) (lf 12685058205) (lf 12685058205)) (node (lf 15101305041) (lf 6789077433839769534472) (lf 15101305041) (lf 15101305041)) (node (lf 3408159) (lf 140753863868448) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543626759) (lf 3440987) (lf 8560226106682844512324) (lf 1543626759)) (node (lf 15906218155) (lf 117659824472116) (lf 15906218155) (lf 15906218155)) (node (lf 44535120437257) (lf 1130511268542185492) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 9076626823570268815372) (lf 1925227) (lf 1925227))) (node (node (lf 3154370575) (lf 11543273516) (lf 3154370575) (lf 3154370575)) (node (lf 103916265447589) (lf 95663149137944) (lf 103916265447589) (lf 103916265447589)) (node (lf 7449698375) (lf 936838892849070116) (lf 7449698375) (lf 7449698375)) (node (lf 16577880275) (lf 7305649324896429572116) (lf 16577880275) (lf 16577880275))) (node (node (lf 963870386419851398) (lf 900827138461597726) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115288719541) (lf 918844280247222312) (lf 106115288719541) (lf 106115288719541)) (node (lf 1835208) (lf 1130534361642156102) (lf 1835208) (lf 1835208)) (node (lf 9335178535360133824700) (lf 747687700647411744) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 319523) (lf 10469310492) (lf 319523) (lf 319523)) (node (lf 516127) (lf 891797947497889800) (lf 516127) (lf 516127)) (node (lf 1892547) (lf 1071931485487104008) (lf 1892547) (lf 1892547)) (node (lf 3375405) (lf 7305793448880598712356) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 9076734941847163109446) (lf 7305658333200028598407)) (node (lf 61026049777679) (lf 123158187999296) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638012101) (lf 738675561106538518) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930605) (lf 675618011578810382) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10134659219) (lf 13691543628) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 112157702848536) (lf 1499191) (lf 1499191)) (node (lf 123159329734856) (lf 1130512369261789222) (lf 123159329734856) (lf 123159329734856)) (node (lf 134706416615604) (lf 8560226080294565445652) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 237595) (lf 1135014320024813612) (lf 237595) (lf 237595)) (node (lf 1564861) (lf 918828887621337132) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 1130533264412213352) (lf 2056395) (lf 2056395)) (node (lf 3260675) (lf 1071957873766367264) (lf 3260675) (lf 3260675))) (node (node (lf 8412526040113556504708) (lf 98966650126366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248559295) (lf 1130481581190922252) (lf 17248559295) (lf 17248559295)) (node (lf 7852564517) (lf 7231952413996934955016) (lf 7852564517) (lf 7852564517)) (node (lf 3424567) (lf 1153049058962374692) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p36251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6240c180cca4e3028c074526f83ca08ec013526d938226fc0e289d6a47f48fc047526b814e125a1fec3fd0ee549a631686b4a4cf0c14104526584f21ae2931c0190bd94986149925f8c721ae292ec2970d6d496e2098433001a125a92cc6370d69495e20680690875495614c86baa4a70ad41ce525185f60daa927c04f024949360f186390bd9492e1049249a1f61e3a083c1070a82144a923c16d137d49169228a650dda2972922c6ef0de22a7a921c08b0f9b1f344548790a48343ec43f523f904a229c3c748b9917222ec423523d93be07144fc523b802e0074074523988c6115c5f052379a620b1463a52358dda31d2919c523246322c4425c8a3109548be2098481008a10d236fc5ed0e7a1b7c2c1522d881a077c3ea882504121c4421d522b93be286c0e189f8a45311fc32952278c5a1952567c4f5159d48961e783f0914322c439987858f0a2282911c58b0e8548862058422a43f1f2c90ec8a71049486e2b88581099548661828b52a42f07740f7521580da0252909c18d13bd48464e1835b14353b260b6816702e63b22907c9c103862732906c9d5139605044e0520b989a2f1c0b08bc4989b05b40b38c4ca41318b432946db8e7a1b6a901c60b0e96480c34c5207881617d422e8422a40b097c1ce52038ede0a8c35d46db8db6160a900c2c50bee00e40f851ff81fe04928fec1bb07d61aea06ac48f0b1212aa068c0d1001a03528f8d1f10b6547ee0c083d7026a06c28fcc18107b6037c0d951f78e1a1d828fac3b10d061d228f9c5b523e30fd48f7c87110e6204a0ddc185037547b62c385aea3d7165433e8892a3d314e48bf87c08ebb16843ae412d8e761d6c3ae86d90c1617b2093c127001e04b2002c0050006128c05b409d83c2010c30982e703f9026e04e800b0135479e036809aa3cb013c218477d80121df43bd466b8cd6125a8f1c0a70966033a8f0c5b523bf1d9c8eed0d710d11ebe45187aea3b7181c21751d983c60c6c10d51b18bee07ba226c415236103be8cc863f082a03bc0a9844ca3af11c432d51d58a92112a8e9c1e30c6608628e8c0a90536039a8e7c6050ca9473615e839ca3970ad419751c9809e04a28e3c0ff02b946de20a91b6a38b104c0f08051004d470e25e85008f4b22a43d24c43988a310c2c151c18c2a014421951bf90ce20828dec8a90f9946ee36c8720a3730b041b251b78a9611bc22351b588e246ce31891a2a363152c237844a8fa704041ce47838f061f4a056c189015946be1478289073946b605580e8a353105422351a3882a1122879c41523511ef68d187bc8f871e1c3e1483da1e620f28d5c6650d6946a631f8448a34f18f410d51a581fe055a3dcc59f0f71468e45d8868a343178c37d519f8c76467620a844ca337105431f844ca2fb060c8be519983c618fc10e51978b3613f4265479d91361e723d3c7a7023945ee0c1917a907722ec41d5195903e464e44787a69117226c44551918db21be23fcc59b09951e2e3c587f8a31f16741e0918d8e761d728c5c8a91035462631f821aa30f222c44d881c90a722ec42951858f6a21aa3c3c78710791f8645787e0a30722b4435518190a622ec455485990e621628bfc78510ad200642c8873100145d60c19174a2fb168c8bdc3b9034d45e641088670fa145de2d084d0a19f168c86751758b4a45ba8b9c81b115222028b8c185031203a28b7c3c7034d45b637783ad0e8d45ae3328698a2d3435c3b25167a29e1b328b2c63522ba1c728b1c6350d6945863878fb88cbb174438e465b8cb6174432e515f86a607ac7b0515d8bba456e2f186b4a2b317442e986b4a2af1e2445a51558c6a1c728a9c6a7228e4546367914f917222ec448478d8f1a22e43b348958f0e225288ac3af222945363b2914ba1ae22aa8a4c8bd115a44a28a3c6a70ec144a61d59128a28b0fc41b7830ca2870e8c8695141866e44fe1c882a0a27b03140d3513b83ca079c1ce513987a61a9c89ad13507e544de1d290d2a26b43443b350d38d4e434a899c78f011544c624a8582a25f1cec1e286950ebd44b632586cea25701cc07447fb8f1a1fec18651298b321bbc3a35105879a4412893d10d07e5449640787b5915e1ed2891d10d07e1448607281bc8fe722bc3f9511f882e10642c148f991fa23e4013511d85660b3a88dc5090a4d44662848538a22f031c0fa8276a22b166433f8748a2270ad4888c239077a0e72887c17f0b320662886c8ad101d442e06f8a04a213273c0e689eaa20f069c0d183bf02514416159830ca20716643a351018c0a194a87fc611086943f63e590fb914e1f5235ed0d107ed1aee35d85db0d7903b6076801501dd43e646283f1102b1e2c40a47ef8f161fba87bc78d117221da87ac6a90e1e1d8a43bc6a70e1e1d823bcc77910ee173a879c897118143c61f582aaa1df1d9c876c28521d723043f5c8970fd543a63538766a1cf1aac3b350e587c61dba3f3c8bb0fcd438e07f8026a1c306140de48938d9a1d2444988ad915e22b286fc06b01d1437640690db91761ef286cc8c30f8b21cc3e250d7917622e286ac8b911821e343c388ab107a1d242b1c56309cd434e1e9876707ea434645c88bb1019433e0c180c90f730f0c0d347898f121ee21fcc4f50b6906960c181a487ef0fe41b683f6a19b05fc2c683a503a20662865c493099143261a183cd07ed) (ReplayFast.packedGroup 6 0x10ca262c4c5096e160a2a7c54f0b050c8e20a862f08ea4752041cfef01060c8c99a85dd0646196c2f7847f1fc217f47fa93291ff10ca6145825f0152090a191cff10bf24cdc7f041d986460ca41ce40839fde4bfc041860303b21abe318865483b3020c98f8fe3266a176c319862d1f8e08947e9925d0cb611fc7f0930703be3fdc313805d081a180c6708cdf05fe1abc0ec827907ce082c3eb87dd1152202c40d882f08464b2424c8f210d360c44136920483b307647fc52ef915221e42e747558d2e1a6c3aa920483b3338466f8405054e0dac136825f056a0e7418b81d88d5f4c1c0ef8ff31fee189c02e92ef01121e5c43387db0d5e082a99ac6030ca94c7e30192fd8c5e1952935c1e304352086318813d88d64a92041d3231fc601747f892fd1fa64cd47e3813d0c5a18bc7f9866125de020c92e8ff10c5a3fcc330862f1fee18ac0ef840d05fe2084413882d1152219c43c87db0b9e082c13c931f06be0ab2410c62d0c5e176c2ef85dd0c56103421d852d266e3f847f98ff725923c8417f8ff90cc218ac0ef840d080a49ac410881b10ce22a444687db2672082c72c82790d56129c15382450d0d49ae6708cdf0ab6108c2dd85c10932129c083858324d6396299bc47f0cb54bbe7fb862b03be0174206930701121e443cc88a9101621e44179340827b04f492ed2ef06d104f67f8813d260e4cd47e3862b03be017420682ff266e3fdc32a85d70bb2174c30386051fc23fd436a925d1042219c43d87db0b9e082c3309342a4bb3fdc7fa86d505fe3f1c31581df081a3fc42118425094e148472c8ee124ba173c43c88a90fae4ce41059343a4ca3fca92ecff119c2337c3308ff31ff2011c92e840506d60ad41708337073a03fc0528026a683173c383843aa67f0ba499ecee1267705b47b253398c56077c3eb820b04f209fc9418e9aa66f0c7c0ecd2d11e4104f698393351f8e18ac02e840d01121e443cc87970f1e1e4c454880b10ce229c44d887910361dec41787db0f521f1c21d852d027a4c343908ff725923c841b4815b0ab60fb40d585ad03b23d92986c5d50ca904f60ef82ff041609e409e8f21063e3fdc32a85d30c0a1ae47fa8ff30daa19842e7413d8a5a4c3407980f5027a3b842ad855d0b5a11fc7f08423094e396402381250316075c7b2533580ba10340f1863323b2086c790831d1fee4b2441288a70f1e017498392d101114bf67f1822525fa3f1a933c1df00b602463149266811f023c0008090a6670c7410d5331881600c4212532f8c5a1ae2981c41326054cb696e8696a6571b64994c74b0df14bfe7f7932325fd4c9e120839ca64b077c314830b04114c8e3189321882a11d4224531f8da61b547fa86050dfd4bfe97f8fe2a63b456432a52ff80ba3fbc983808b0f2e219c3ed92ff05fe4c2c7e38fef25fb18cc0f1821925fa4c6e14893199fe64c5e2718e9aa62b3fd4989c6d90e354c0e0279302a61f18cc32a530b83be18ac10452ff80ba4c1c0458799101620bc206930f1e424b247fb92ff1f8e18ac985530f8f1e229c98753118c664762987d3091fee189c9168fc703c618cc10d530d828600240d5809f01b603c474d52ff8c664bfc986862322ba3fca986c40d26174bec21d53098a9a1c7a983c02900623f84982c4130c0e4c0e23f8434a497077c0b583032496023a980c1731ec94bfe206872122aa14b47f98623087548fe91f843aa5fb0a4c8e952fb8a5a1c7a97cc00b003643fa97bc26b04ba0e7297ad18b104d4bce005801725e30ba409452af83be05a4181822702864abc10452ef880a3fe2976c8670fb54bae2b984c8a5d3077c229840b0ca21b047f992e90fae1f74454880b10f2206c417842308764b2433b852d1fee173c31a86d30e354ba60ef8209259e081c17f8ff704f24b9e31a91550bc61ada972c26f098e033a2a3c5470a82160a0cfc26b033e4a4a971c1df0c3e173a970c74b25bf1a6496ec5e30df14b6e03e90f2a5b3102c03384530a664b2e96492cb028d4b5e308922ea5ab104c87f52d380b2051c001808ca5a3059c7b252cf86164ada966c40d08760514965d2ad10554b26313853308754b1e04692c590ce1e5a19ac63b00e2112a199c33307120cd2961c03f24fd4b0602f81ad028948060ee9200a56f077c95b47a391361e8a95fc54b08954af6007800b02ad4aee0058158a573077c11282072492023295bc61f00ca082295ac41508894ace0ef80f502ca0c0c10492b1828e4abe3ec92ad911e1eb2955c48901350bf603b844885f30bf41c082f8a31301f48c452a98a921112953c47d254b181c329415f807e024c00a80ce82b7057c00b815aa5474a8c9528f6704563dea952c22f04623d82951cddb1ba608b46e752a183c201240fb470186ba0d6457446fd8e02175437e46a1803a02fc883469d8d42174c34e529f890a171a94ec4fd0b36134a94dc8b30fcb225c3f25299834603fc88352978c2a07fa94ac6650d6d4a4e05180caa523184437d41bd870a0dfc2d481bc843b0fa41f5821ca51f0f9c196528d81fe0562945c5d30d6d4a2681b903b0d8240e2943c80b110d07be0ee8035049e07ba942c0ff02514a0e05180eaa503028c073527f8146033a391c73b0ee11c7e38f85dd0e4549f631e821ca4f70c3493cc8bf0fff228c3ff41a78306069a93bc3e30d6d49d605180cca4e7)) (q (ReplayFast.packedGroup 6 0x3f8c22784611fc2104c22352e188264aa631d92a8a5a721ac424c8af10914a1e3608650a47f44941f751bb80f6466a8b7c291250543fe03e919a959b040c2c1474f85fe0c2c9b38fc68c3701fc6f4861b0a5a2b342a48ff70a963c843958fd319c2337c3938ff91fea1d3c7e392cf06161f543ec88a7111e1e3c3d692d125a51d3e0f1807d0c7e462410c830f235e0b8c3a786fc8c372b346f4923f26f6186a3cbc1df04fe081a30dc61b25c23c8491f8de900fe337c3cb8ff70e4e3fe47fa931d01fe0ba42ad8129024e1bf42e0804722dd1e5e30d8acd25c23c8403d923f1bd20c7c99e93848c372b349708f2100f637a403f87910f321e5c30d88a91016219c7e388791036221c3ed81df0c3e082417f91c702ba3b84007802d23763fdc20a807f0e121c9c7fc8ff5250e3f8423490fea50f01fc20585f50846173c32884990cbe19dc7f8860b250d46ee03d91c71dc201fc31d9303237611a47fa8fe10be64cfe290931988161092970cde925c24b449c252e180fe1e5c43387db0c363f1c9679373256d186e3cc880b110e48fc566841500fe338466f81e300fa18fc2259189043211a418e830f052646bc7f08ff71fe617d430d86510d821c9c7f88ff91fea182c13692e0a47f48fc7e9531583be082291fd23f1599492e0ef861f26ad48fe03f872b1fee18ec98a4acd9bd23f8c02e924b00fe18742068acd0a5a10ec41288a70f1e20b443387db247e15349c28ff70e4e3fd47fc840526863f1c0ef820905fe4cfc1b2523f9e4237a47f18acd0a5a4b4491f43298cd20ca291fc07f0c3a10346f4805d247d4c0618e863d0436085c03a9318a45b0f041ce4acd9fc6492c5668f2126023fdc6f4805d00fe187432187271ff23fd420293431f8e48b4453878f270a3d940b68ee105d203fc2ae91c909154d0e18d8368959b4c047fb8fe31bd214cc9688acca6033f8c9259301063e1c7a99ed1c726794c067f1924b26de3f1c7908de925a23c849c2807f0f2e219c3ed9371256d492e03f8fd327063f1c9258f21260215349ad5301a7063f1c7e98de900ba4c043cb934310ce3fdc3ed8090a6033f4c6f49301270b023c6f4534383be01fc30e87990f2e202c43388870fb6082410382ff270a18d47f986ab2685492e6f4805d00fe187492553839fa601fc9ad807f0c3a10346f4805d270614b421d8825114e1e3c7e9854d27163c829c1cfd300fe4d6c9c18fd2a71705ac047538986564e1293ec07903c60cac93e538785224c661499318a70b01fc39687210db23fd29c1c63d262b01fc3969314a657182c995537983c64de29c0c07b088d4dfe3968ff4a6f7016c9bd81e31f8d4df62b3885790ae228c42f537b80b601647e38f2126f30c6c8c453778e4e3fda9bac31f26114dce7fb937185fe1c7a999c63d26654d6e3958ff6a68701fc328872d0bde17c47fa935b1ff14cee31e871aa63b3b84016933b01194a1e3a586968aa31e6494386508a9f15442a7530d889e468a983c07b26854c0e20a807b0aa6112a959c0652565112620a807108911e8645387a0a56301740b180f5061614cc958930a9fdf181c98148038faa229c3c7808680ff3fbc03f87c7889e196a3d4c8bb10060df23cac7ad111e1e5203fcfef268a01fa14ec225249501fe7f792ab00fd020e9178fe080ff3fbc03f808283af176c32a407f80fe01cc74d8fe309c63fcc0eac62d263901fe6f48f2125a23d946f4930703aa01fc7908fe31f8e18ac0ef840d00aa002c00b80890f321e5c3c787931016219c453889b105e1f6c3d487c7259210ec7fb852d053a3b84092855b031616b40eb81ab028203b413c820a853b0a7417f862f261a1c8214ec0f50c56077c105814304f206ac07641d59bd201e479092d103aa4c1c03a8e9b00f23c843198fe300aa00642068ce119be02243cc880b105e4b242718ff71fe60c741b38369042e0ed41f1829d073a0b5415c8ee10e4214b42e6c02d01ea1734044536f863a1c7a0ead2ab1fc637a47e9805503aa01e40398fc71d364c1c980862b044a103495c808d04f209fc3cc87971fe6202c433862d105e1f6c21d8091261614b47fb82ff0d72178c39041d5a60e3f4c02a8f2126de07547e3536f82d64dba0eacfd31e4205ac98380550016005c03a8e9b1eca06b4044879326e2226c3e38125031607540eb83ed0b5a1dcc7fc53719dc203d403a8e9b0c66103402a87910f3222a4405881b105e4b247fb937308fe3f842e6852d26e117363c788a70f521e64405882f0f2222a43bd840d087605142e680db00114dce319910126c14b2e299830725954dc677093711fea17f42908424a6e3181436c86ff0df21c8415a83c105e54dbe112808d24924db6181930aa6d7010404a5369882a18c423c8448a6cf078c8c453658082024a9b1c1ad1d354d867708fd31fea0be41648aeaa6bf0c7c3868ff6a6bb3b840b08f6481073fbc04192ab1bd120a620984348f471e8c414535ba6563fc29acc8a70f514d5e1818208a3ab104c02591d4a6ab153418f815aa6a70ba437f535185ae4d3e145839ca69b0b8416a839c8123077c048534b8cc21a1a8cad19508494d2607a8146a68f0b0417082e31dc23fd429080f502394d1623a865aa68718c420a8475257d4d0614891d2a673177c2f08026a63f09e407552ff881a0c2c964930b25db4bb441651d5898e) (q (ReplayFast.packedGroup 6 0x187410d8fc703be08247e987ad1fee3fe4202836905fe024c0358e9b100620b443387db0416206e13c82ac900701fc30e840d0876138c2968ff30fbb457432f47d590161f723d6c07f0e4e3fe47fa82e9086b10141b54209810601fc30e840d0e5a1cac1138ff51fee3fe436c932b1fe20824790924b0fba202c41788870876194429686c10cbe3fca104c083000601fc30e806d01fe1534104865f114e3fcc43f92868437000c04f80411fc601fc037821b1e4210d47e9844526d63fdc24087271fc23fd4174836702520bfc07992d8886b000c037807f0e5610d47fb421b80fe086c7e987a78e563fdc31e854d27111dee113924a8413077c20687d5104a082421d82ff0a5a05723a7c495099d108e187839c8107000c03f85ef0bea020a171c40506d1027e001809f05ab113c04d409f85aa215c7e38ee100fe3f8c20684231e42027c7fa87271fee3fe47fa80031dc210141b4836b06260bec1718fe1084b120404d42e380fe17cc01d8521232a4d1a04fc0f500fe18746708cdf1386027c17f830b04060d9c1b48ff705c60b5c1fd839d1eca109496681ad1d360a2c4e3409f80064b5c7f0803b01ea077c03f861d081a4b647fb89cb06260c643a7820b0fae1f64454888f0ef61eb40048143013e06ac06d90df1d351d3e00182790e9e3fcc13f8e9b0eab01ac401474f80fe000c96b8fe101ea4b647fb8ce119be18d43aa836b08021d3a3aac07f01ea4b647fb863519c2337c171874f873a19b4932465f8c6a1c6a212c2ff25f5108e0018ee1081a01fc0368de91fc217d401d84231fea1c9c2908ff7084a0c7c2a6881f06ce057444782c101e61e9a211cee1000637a47f0803b00fe187420687550876209c45480031bd23f8403f85f5081a206c211849919c2337c92e831706221d3c72c8ff9094e197c8c48ff08eab14b49af92be8cbf01fc2fa800319c2337c43c881b25c6108c32f84990e9e39642538ff10c161d52965c0a901d54afe001861b80da186a920d3751fed469e9208650a313182c3a586d30df137a602284812429215e001806f1fc601fc42b844f08a602640228fe090af000c16a806f088a3fdc0f18ee100fe3f8c30e8ce119be1c9c7fa92d71fc2086c79080f50a664b3496c82ff042a0d9c1b483b505ae0f8c1ce8f6505364d8a10dc07f000601bc2228ff70e4e3fd40f18fe319c2337c18d821504360d9c1b48639076a0b5c1f18ff3073a0a6c98b461b82ba003c04945cd815603aa16acfd300fe3f8c00182d508a63f8496b937e85ab3f4c770807f1fc6187466e82d51e4217347f085f50c363f1c0ef82270e563fdc28e820905fe4c2228ec03b081a1f5c3ee88a91016206c4178423084a10ec28e8517091e159c42b85388c37000c16a8f2100fe01b47e9861b26b5200e0498795801a03aa3a7d2f702bd186e0f1832b234d173600192d709024d8216acfd31dc23f8c00180f50b9a3fdc16a8fc700de10d216ac07f044e0b5221acfe30c7a10d22e6c40d259510d60f1938704310b5603f861d00064bfc925872d1fee1f747fa880b25ae221c7f085f500764ba47f8932b1ff1000e03f8de9086a08c47e9800300ba4dec7f140039bd201fc21a82311fa608a47e3800326f23c84968807f1bd210d41148fc7000601f431f82311fa6337c67092cf08020b54170836a85ab01fc6f4843504523f1c001807d0c7e3b849868de900fe10d41188fd304523f1c00193791e42078c03e863f04320a4474d918905fe3d9407a802d035a050c3ca8088800701fc7f18de9086a08a47e381e304623f4c00185cd1e41000e6f492d100fe3f8c30e840d1bd2116c16a852d087620ac44787ad104a229c3c7843504523f1c3a780751d360224001861a8e9f01fc7f1861d081a37a422d82d50a5a10ec415888f0f5a10d41148fc703c6200c001874e900737a403f8fe30c3a103422d82d50a5a10ec41288a70f1e022230dd2c11ec90b5603f8de91fc610d41148fc703c608c47e982d50b9b0c6c03c861a85ab37a479092d100fe3c842e68ee11bd210d41188fd310064bcc7fa801704523f1c6708cdf257e472416a82e1235e4ddc970c1e3063a18f410b52bf9bd201fc7908fe308b6190c2458af9257e14cc7fb48039e4237a49688802a59f078c10d8219061e46ba401cde900fe10d41188fd30b9a3b847f1840d08b608a47e384451fee4b24415888f0f5a14cc0f1864319be24f457c848b009e200c10c82150ba20bfc21b814701e6009c09286a18b461a82401cfe300fe37a421a8229270e3f1a2e6cfe31006173495f8ff68b9b01fc6f4843504523f1c03a8e9b02c6116c29985cca57f01fc6f4843504523f1c0f1823126023f4a401cde902c603d403f8fe308b6103421a82291f8e078c1188fd3088a3fdc96485331056223c3d6874f828e0bfc30dc21b042a18e498d444583c64cca21acde900fe186c227846108b63f847f18413086a015402d80591f8e3c8431f92be886b37a403f861b08c23f84209845b1fc6113c3a7804f086a17443088ff5088a15249bb474f9bd201fc30d84611fc2116c7f1844f0e9e152c20993808e9f37a4770802d00fe186c22d8fe3089e3c8407a8163100614b42a48ff70e9e051c3d6888f0fb24adc96d8fc6900701fc6f4861b08b63f8c2308fe1089e4b847fb931d00fa3f1c40192cea63b01fc6f4861b08b6) (ReplayFast.packedGroup 6 0xc882851d1fcd03f63169334800b0014749809b089e000c745848908ee120474e92df1d323a5c72c80fd111201b474087ad1d2a3a7c0c88e7b25e63a8439387dd1d4506460b089c30c96276207ece47227a128c40c881d21f6211474f80fd1d2a064427d85ad1d4a10143b941918c964c5475282ff05c503f6395872d0cbe3a8a002c09b0912000c26d800481f71284903400581fa026c00180fb0322018423b8fe519ae3d8c78f81ad09ae3f9c0028e57007e222400b81951dbe1eb47e892f11fd21c9c3ee8fea8f5b089c0b489c2832b3c7c7b1816101ea270445381b71fa23fb41f59312800b06b4030800481fb026c001806d1112136c07e819188ee3f1207ec0fb0816106c03684771fca395c96f80a1006e474497f930d01e6089c0ca815d1fa2010418f92f1232903ee23b8fde800b028489e91d11032207407e80fb0f421e74070800504fa09ec0c781910f594c4e20282aca3a3102c03081df23a14c4620282ae8eaf16743ab530d80c2077c0d580df02b2056c07982ff0f021f6c105530b87da0aba188c31102b94c26032877aa60718dc8ce4fdf89023f7a32fc65f1d414c062cd84c8a5ff077c26d92ff08163f7a97fc0a100c24b7c26d8fdf006e44f440c90fb0eee4c5407982ff02b94746050803723a144f601b913c8cbf1b6432f52fb8bfa4c62976c13908754ba61bf8336a5c715cc2e352df8c3e18ac7f252d18c5e1962966c3b903494b261f281b6a57f0adc08452b980de025a957c62f26254a66539814115454a5e2d181a2a3a3474489e5287806e187489e925da5ea10ea925c06f22094906422881ca45316a40dc520381421df2900c0712351479630388289fcf136c7f351db892a02b266dccd919b6160a8a0c3e7228147562519220832b136c26b8fe519ae395c7ef8edf1f8a0284205913d03be018440c881d0eee1e843ce80f901ee00140708195032609ec13e87aca3a31ddc40c51c1a2e646628dbd1990bea00ec44091b1a3164c628ccc5f50ca146567f487271fd5462697690f2a27b128c90351218c1a10ca3e4d15924111e7e2d490e083b702840c68033016e076c3e4879ea20f167c0d14e9f89b6136474f4fe789ba3f9a882c29319c318e410c48bb8c7e112a457c6310895036606c877c9153182c99448a78c3e4aba451c05b2571226e0c192989133060c88348978cca480a447c41319c1222601f809290fb01ac049487b881a4b22439c06926d921c60ee91b081ab13b406a48678c0e48a20ccc17f033106ce0c081b290cb168c89e41f383ba07ca0f6c1dd03d907c60ee81f0833705fc0cd419d82fe06720cbc17f032d109e205842690c30cec88241b5830206d20d8c181036106be0c081ae8417077c105420583be081221dc40d0875081e0ef8206902f0fac89047bb902e1eea427c87310e120fe439884e907321cc41f480b90e620e23d8c8730f611e6640587988f03219c3c0482d90ce20b241bc897106d20c644b88308feb228c3fa4805915e20123bfc8af0efd20d645788348daf22ec36b46639176198a403c8bb100d1f2644787c8908b226c422479b91521e6a3bbc8a70eed1b5e44c86d68cc7222433145cf90fa173a42fc87b0b9d159e432856690bb217c2b3485b90c2159a403c85b0acd201642e856686fb201c1be477f900a0df2004c77f00111dde3bb80088f031e04004512f8e96182c96f51138bc61a62881c637256943ce034930a85fb105417e421d83c608727fcc1e1252d07be2fd81ee820f1064083466b882e19aa3aec73b0eb93fde11692009feb104c8f24ff380f646da7f8c41323b5113603d844c9fc701d48e847b983061ee2084c18702111b8e39e86e284870794121421983c6086210bc1e3042d125e20b84968343060c0d041a38306068a0d4c183035107fe0f081fe83fb07840fe41f983c207e20fdc1e103f508560f182148863104c2184437882610da338c73f0ce11d6e39d875a8eb31cec3ac47578e761d5a225c41508950afe0f382be8a27106428941f783c207da0dcc185037106fe0c281be836f06140db475f8e761d7a7f0c3b3220510ce2098432885f104c2174fd38c764c0a7e3c07926210ca60f283289ecb01d49a04f2180fa4662770c41323813a6e2d0912e9cb3018c0348e9299c312fc21947a787220e2c19744478e1e279a03fc0270bbe0862001c4471fc601fc0348fc700061e9c03680631d36337e049800d19bb0a44075444780061e9c036841508ee152c22342dd85ba0e72443c06f03c60a4410c47a7910e000c3d3806f1e42019c4318fe2910f000c3d3806f00fe218e31f880388ee468a3d3cf210f4e3f1a3d6c56706fa200c43147a780ca000c03f851d88ee026a19ac01d01950c6603882098c6e468a04fc47700e243ca041c477082a152419a407f800601fc7f183190106114c7f092d71fea1cb439392411fa5020e0418fd306323fe4202836b06d20c4418b8cde81070c64097809f00fe3f8c30e800319ba1cb4395835d06963fd404192d71fc21e9c7e382092616147477047a78f4e01fa18cc09f1e424d7400182d51fc6221c7e382091fa61eb47fb8ff9080a0da41b582b50632337e6708cdf1049221e001804110f301bc04948578c1a4752412c2ad22220aba404c3e72225200e4398808813f000c16a809e843701bc222409f813e000c020807f1fc6)))) (q (q (ReplayFast.packedGroup 6 0x7ec9b086131d42412214ad0bb06c642bc30c8cdf1c7a01749c6843b0a5a0a548518f1f0ab54e4623d92d4a71f0a4480f538d852a428c66f8e3d00ba0a3c41787990116337c71e802f00624004839938b8c2a11ec447447d8c0e11f44475389809e4b52447c04b111d4e1e9bb9072a70b18249c1c2e503f93a061638e80a703337c71e808b010e05ac0b88f511e1a4c1c7f7908d08aa41ca9bfc07b2365484e30092209d0317fc0f843638cb63a048009381089e337c71e83631cea00ac909828f2176022c3c8918b26ee4dfc83953778c024752740c7c71d0218c49bb4e818c12195c7409381a1461f1c2389377a11a42ec3118cdf1c7a0d8c73a802b24260a3c045878f09c643ec7608f65203e289c35582069d034ddc83983631cea0a3c2748e80a6ef1f1c304828f21764ddc9bd90a3143a4dfe23584d921194dee23e8656a6ef1f1c14790bb0c62423426c90a308fa28729bac4930ce14dbe3188656a6c70ad41984363a5e20d8a909ccdf1c7a016c02b901f1eca3b02670c1731f690d8e85190bb06c64d8c85d9213217618941478ce11f69475e1818b5299c3412466f8e3d02e6338422c91d7211933860518cdf1c7a016c824829d143a023c7a8878f00e6338423a908c86c73fac85d8d9b1b320abc1358363203e18cc7b2936e86c7337c71e87c7055e099c800802f048a0a3c85d805b0c4a022c66f8e3d00b600bc3c8878f237a43ec0f6931505820d8a9b6c07d259d4d8e80f8f6524254c8e312805b04fe022c9248206852b136485d428fa1760a3c14a90af00164c8c84692f109b2428a99fc16d1f690d8e17f8362a5e3120c32d4cdd99be38f40b193071ea10a56014800b001a337c71e8229045e407c8008051009a41cc7868295211a138c66e8ec0852b17d466f8e3d08c208bc8008231209208a480f8d9b1b324d8c9bc863f1d823d44967805702c6099416f808903f21e44309918b267e42fa147d0bb19be38f46cd8d99051e39d414a92f120021f1c85782290462116c80f904926ea4232978ccdf1c7a113c1178221215e407c31992a7211a01f48d951d799be38f441091d720e6117c85152a799be38f422c845521464a9c839429599be38f414a936d215e4bc480082210456407c8248fc726d23d42978ccdf1c7a366c6cc860903fa07ec1de93711ea24bc480f82252092096c9bb52f180f24bc29bbd3711ea2366c6cc82d3073a0fec18b8368a6e3337c71e816b02c641241728f0ca6db337c71e8d9b1b3208a4118822f203e412480091b500fa01d49b651b5a6e64b3c2e881fd03f60b4c12d91af073a0c5410a429599be38f40158d9b1b320a5484693711d82015c04487910f3646d48578229046208bc80f904920024dd603e863f259e4dce13282df03ed46d666f8e3d01424dcc8008221203e01f426e91b4a6e718c466f8e3d005618240fd8245017212649b990730946428c2388656a6e711ac219537199be38f49b190af1eca407c11090010c121aba9b1c07719be38f4114901f05220c3e31f8218852b337c71e8d9b1b32138c7608295215e08a4118822f203e412480080750522085410c830f062a17440fe81fb05be3f9612d839c852b337c71e8d9b1b323d9480f8221044a4004824860903fa07ec132825b05a60e7414a83fb05590a3e66f8e3d26c64004110901f045e42bc7b28ec1045641247e38f5121763ed40b381ad1fca0a3c0db89c09fcb3d947f291d2a6df3f94967536da11a138c760536982ce3ed27f2cec100fa3f929b1ccdf1c7a4db48249363203e08a49b4536d99be38f41189369a15e099c98e53639b3636649b0c27104ce07ec95085d10ba60b4c96791af002a085c1218315073909c616f8270a6bf48848b98650a6bb01ac0518ce0a6b701ac04a535780760b140f8534780ca0c0c98a53419096217299ec61303f94cce2e891a2a63f17440fd531d8c1207ea98dd1bd1102194298bc8230f0607c28dad1b521454c362fa907284e309c40fb52c1a5823ed297fc4bf21454bc6319860925bf49ac10c81fd101207ea961c61503f9484e26e8ec0a3a318540fd51c184ce07ea8cac06d01253fb673a8f0d1f6a06849094feb880a430a66fccdf1d82026c23b84851f8b3f148464fe983e240027f3c04303ed3f96271908c9fbf46f419f81f09f8b136c8514e7b80e24da266fc06b0126337c80f809b1cf601ac00680432002088c8578479090e423485184d901d60a6485d4cdf80d6337a73dc06b1cf641cc7b1c0450902025a73dc87d0136113c23b8489090a423485790a30c3a39ea78fc5c521853b7e00e81289d4711cc04a4ea18e5a42fa74fc4bf08613a7601e85f70ca222048c591bd2442485c24c824525853a662e285049d2f12fc2834e93853203aa745c29925053a0626684a3143d39ee0218041007e40047868e75227a396441186c50f0642ec8618ff705324c4c82447fd889e11a4237907321461b148cc44d38c3e08a410342c38f221e3c8de90fb03e2485c103931507520b0c11a83d50efe1ff418644cd899a15b42694ce18c5601a487d931f040d0a7e14f8ce09cb3470489e451d87d20cc20a1c0f502ca050a0c8c2c1024d00160c8851d1d320014001924b1d3d395e2d9880510d5391e07f91c899af0ad417948a78c7a08623d6c2410bd9197e084802689af176c34b4195814a090a0c8c00500de) (ReplayFast.packedGroup 6 0x3de23d8e9681bb0b0c857828f203e187c66f8e3d04520ce401681df1d82015c07786a319ba022c3c8878f231646f487d935909a64c5413d827d05fe037484692c1214603dc18480f920e611a424d85ef0bee17cc8009399217d126e86184052372337c71e802d03e2496c80040f9881617d498c92210a42145c24d8733113a198c36b877881ef3b0416190af19be38f40168057051e407c1148cdd01161e3c87d84d303be0ce430f931504fa037484680ef0c6e3d4403d90ba81bb00b402b808b0f1e48743c8840d087603743be80f501f203dc18688010a714b060778cdf1c7a18dc237844d256a3d4429680f502c64b0266eccdf1c7a00b402b80ef089e118c22d90a3211a18dc22692b51ea214b407a8163010e1e3c9ac92c08587337c71e934519ba4234147901f2756400411080ef0c5a00b47608057254e0b0c0455345851e407c66f8e3d27564004110802d1d82015c16187c701190b0e077878f21f61e44147901f19be38f49d59001044218b419c802d03be3b0402b8d97268a4234206862b09b6081c851827901ba1ae43be85d301ea4dec161860120e54eae07793a98c12489a9d3c04d27094e6e2d590e0a727185402892dea3b301e48ec5391809a184c17881fc960f13b4583538f809610c2945c469105146ee30a8051086d42ee2a5919c9e3f187422d802f0bee3a7a336c25b0cda090a3fed28b01dd141e018808c851f03bc149828e86c71b6c0818512851f1aec07741458bc6174c37f40ef81de0d8c85790bb051e141c3fe90010bee18640a286510d8a428c78f939281df4e447a891bb203e01e466f8e3d00ae0174760908d052203ba0a2d3911ea2141c0a28e7521760d8c8578619051e337c71e8885258a4e5476080732736337c71e828f028a39d4283938ea74b4b149d151bb99be38f4147805b028a39d41b190af0ffa40042fb802b21864e4c3c8878f237a43ec43881f1048a46ea9d1c02b01154e7e14882a8a72b00ac02b808a8ffb337c71e81451cea00ac283939f0f22462c1b190af272a41cc2fa9221093242ec3fe86c52146430c9d0c5c50a054e5685d8363215e1ff436290a3261b185498647fda73e4b14442850721760d8c8578619051e4664328939520e617bc851805109b21ff4846539fa7223d4428381451cea42ec1b190af0c320a3c66f8e3d272601549cdc05b00ba407c846939b21461b1472c9073273b152c23488baa73718fc22653938a0e337c71e81451cea00ac147808aa723141c66f8e3d028a39d4015828f00b24e449c9900119be38f402c8507028a39d485d8363215e18641478791258a462c4428f1f214613649b0913d211a17bc83980510ffb1ff4414539980a24e5e17381fca72b141c85d8363215e18641478651233217bc839930d88f645ba78fc79123163c7c1b190af0a0a4e5423d930ca72b141c66f8e3d028a39d40159394a727337c71e80590a0e051473a802b21760d8c857828f0bee4d8485190c327261e448c585c5272b140c282849908f648848395393851e141c66f8e3d028a39d402c802b27234da4046538f80564e3644292c501154d8601586190d8a3a7e2a8808a8a0f0d8c8578e9f1ea24d8480085f70a0d4d8666f8e3d089e0d8c857846120e6496e30a916f80a220a274fc363215e337c71e84632146116c7f9908c8a0f051473a8cdf1c7a00ac14780590a0e4da40434d9b895e12ec21a450799be38f41b190af08c241cc22d908d08c6428c22781451cea00ac1478d9b1b321e443c791bd21f607c42838e9f22de10d425791a30ba2176c92d516f897610bc7fa86111e1a0b2c85f450786c642bc85d8cdf1c7a01f403b85069d3f337c71e8363215e116c846844f2351141e80f93931d8110d62a1853d0b0505161b190af19be38f40a2844f08c611848519073052b012c74f414599be38f40a280571d82016c80f805522dd051621a8363215e051480085f7271e0a5484690bb0c320a3c66f8e3d011a1e44962918b237a221443881f10ca2091436290a321864c4482482c51d023c3485f804727221ff42e290730a0e126491051bba1760d8c8578619051e337c71e84d3262a09e419f82ab080a412221ac363215e051480085f7271e0a3c8dd93610f2246f40f882c106aa430c21a9048a3770a548468cdf1c7a016402d8f51203e152c8dd5361a71e0a3c66f808b1c7905169c7828f19be38f40a28ec100ae022c0a293611d8105169ca8f0d009207849c78295211a10541b190af051e337c71e80a300ee009c079927103564e5c9cc808d0f1e43ec9ac938d0a5a052c0a28f50a733337c71e805900b63d4480f814b23354e5e66f933f1c794e5614a908d272a067c760538d80ee337c71e80eb233a09e431f938c833f012420a81e100ee028c01381011b36366493880eb07d6067c9a7539599be38f402b938f051e022c9b0ccdf1c7a015c0248363215e42ec3c790fb26c2407c9c9c27f09a54e3e14a908d19be38f40189073005e400430a9393214600041b190af2176137476080a300ee03ac13c939510fe43ec269938ea72b337c71e802d1e1a00c4839802f20020a5484686152726428c85d84dd1d82028c03b91c5020203ac93883eb06c642bc36280290c320a3c6cd8d990ca217cc85f82f10dfa07fc1e2826107394e4e233888ea71b134c80f536186c642bc6cd8d9904ce)) (q (ReplayFast.packedGroup 6 0xa3a161c0ef016a095c14f8077250639d40cf8cdf1c7a050c80f805b01ba0364800802f01161e448c5823708e211ac9c390a2853f03bc14c80b484af423412b80ef016a050c80f862b033e337c71e80d9200200bc02d80dd01ae1a8c6cb808b0f221e3c8de90fb242e07c4879820707520acc1ea8235051f1dfc3f4828484af036480085f7215e03bc2f79226833f02d40778cdf1c7a113c11b908d08b6067c857423780ee08220cfc0ef0c5a4a9a06cc0ef19be38f411b80d9089e0824846845b215e18b4304865681b308dc66f8e3d01de02d40a1901f00b6037406c908d0c6e08248ce82571e1a11d4857846908de152c83990a31ea200c40cf8819104643ec3cc92b70ef6023417f904926e20d9a0cfc0b5227a067c73a4257846e036484680ef0c6e4674104825720e60a3c85786090ca90a3e66f8e3d005a03bc05a8143203e016c06e861f0bea11bc2a5855721463d440b1808d159e154212bc23701b24234077846904110366077825701b109f629092fa84af337c71e80ef016a050c80f805b01ba095c13e828f1e1a01349c882e5217e07f42f9861520e600c4046879123164c643788ac4851f095c07780b50286407c3158cdf1c7a016c06e802d011a1e3c87d828f040d09f607780b50286407c315904919be38f412b827d1e1a00b4451828f84f21aea13ed3911d41095e66f8e3d04ae3384824425799be38f412b82e5267e3c3212bcfeb06d508de66f8e3d016a01cc7a89369016a01cc03b908d19be38f49d590af08b6095c0778143203e18ac7a8805b01ba09f4851828f05ca3c34016808d0f1e43ec10380f521e60f5466f8e3d08b6037402d82e51e1a00b404687910f4a0b9c85f82c1023a146411b428f84fa337c71e80b500ee42349d590af08b6002c0778143203e016c06e81fd0bde18543099073091642fc0188b4b011a1e4437891b0846f337c71e845b0c56103402d81df01ba02d406b80ef0d46365c16082e505ce3c3485f802d011a1e443c787a50efa43ec08e82070a3e08dc26a82850fde159a13eccdf1c7a02d403b908d275642bc22d80ef0286407c315840d00e63d4402d80dd01ae1a8c6cb84e904fa1f6c879808f0f221e3c90e843b0a6204fc147907308f62872147d18b00b6077c01885f50efa4c6491084910b1e139c3c3885a84fb037466f8e3d258a0234018802b20e64e2c73a425781de02d40a1901f0c563d4466f8e3d00b60a7482440dd816a03bc66f8e3d0286407c11080dd2001050e03a829e81bb03bc66f8e3d045203669d490ae816b337c71e828f203e02d406c822101ba013480040d984ae050c66f8e3d1d82015c06c90730062022c3c790fb051e407c13e931505fe0b0c85785f506023fac1b2430184ae050c66f8e3d1d82015c06c90730062022c3c891bd016a0b041728fe885870a3c80f8cdf1c7a3b0402b814301b241cc018808b0f1e43ec13e931505fe095c3c891bd016a4e9c80083670c020b040f8427d84ae050c66f8e3d1d82015c06c90730062022c3c891bd016a0a3c80f85c90c3e42bc9d3900103e20b041b38cdf1c7a0364839803102863b0402b808b051e407c30f90af0c2e1e3c87d82ff040a09e43fe865484f7178c37f425799be38f48248fb502e6270a0c8c19103e1050e66f8e3d01b241cc23090af08be4bc485140d9816a0a3c80f8cdf1c7a3b0402b8d97009e036473a80dd1fde42bc0a19001005e07b4045844f08c64bfc7fa41ed8bee00bc30f80570f221e3c8de90fb10e207c4269931505660ea413d827d0f521f7c12b4143816a013c06c8e751d8218548dd928b097e3f1206ec0b5051e407c66f8e3d04420894114900120924e1485740d981b242bc05a804f01ba4b5485f85f3051e407c30f8cdf1c7a08a476080a100ae03bc41484310ba2174c30a84992002050c3eb8193a4ca081a0a1ccdf1c7a00ac3cd91bd016e07c40c5819081bb3b0423d84691f8903667f780b59e1a337c71e80dd209205c4147901f044a00b47608057016a021c3c790fb01b2081c13c82a881b33b0466f8e3d00ae0a3c80f8f0d005a0374824822502e2021c06c8f510c56187c8469307215d03663c7935921f61e440ef9347060603d42e5820501b2050a07cc3ff073902d605a8f0d19be38f406e904902e20a3c80f8225005a3b0402b8245076e021c3c891bd032640041338fec816b02d42e48f0d19be38f406e904902e20a3c80f802d01f2206c4514193858a07b207cc0b50bde03bc22780f9241242ba07cc44f0bde17d42fb907322de400205acf0d19be38f406e904902e20a3c80f8225005a3b0402b8087051e407c16190af0c3e03e48518f0d19be38f406e9049044a00b4760805701de1a8c6cb87910f1e4b143cd91bd21f622147fb84d30ef64c54800827904f609f47a88301055609141338e75014202d40c9837d112a0c24846845b0d9a1942184c0ef0c6e1132161c0f921463c3466f8e3d01ba4124147901f044a00b476083090f1e43ec156827905850c2666f8e3d00ae4e02161c28f203e337c71e82251d82015c10382050c560c0c8468f5108e24dfa07cc0dd20920a3c80f8cdf1c7a0894786802d1d82015c0b880870f1e43ec07c90af055a09e410283031ea2136c983908c81f3337c71e8f0d005a0a3c80f80dd20920894760805702e2021c3c790fb1036134a06ec0dd1e19) (q (ReplayFast.packedGroup 6 0x506c53f4c0b9816305c2298c0ea8fb175c2ec8026a8f70634634531b8bee4c6aa3cc45708ba34da997c665265d51de0c3818908260114013547588a234faa39ca8513d602cc519547193be287c0598a12a8df05c41628aea8247061c0c1804d05ca048aa36c47b085d46868d08698a8d70fe49c58868a8d343f41035467889e11541048d5483ff01340ff546597be114c5ed5463a8c611842318d3aa8c72f8c22e8bdaa8c311ec25e842e9e3f017478f545f80ba10eaa2ec18703060134092412b85e204aaa2ac60d28a9516e18e871ca8b3061c0c2854b02b1515e306847b28ab12f42195339830e062499c427b89320b0413d54538c06120c32954518f9a021aa27c185289b1d1465b544b88de082227fc5c509fd5126a248051008a2f3aa24cbdb00863352a23c31b2579511666a845519b1510e29682ff269301640b19348a8831524198543f87a20fca609cc13094a12846054c139826129c69d53938c7e01f49c9543d85ce07e2a1dc0b3033550e62c68e96a86f45d4023940ea86b07440e989bea867052c0a88026a86305fc2c6880483ff0bc40ff542f8826105c264542d8b1212b237bc6f50dee17b2a15c7fd23ba16caa14c3e90b56509e0a981baa84b17742e886fea8470fa40a781b6a84318449c48829283f03140d4541d836609663de85b284ab09641b88254a83727a40e28a029c4b417c712845520f13ed6228845f1c011d167da8744a833199c24b5417878e1d6a9e5c5a52795503e2d2940ea82b37b47fd82291f9507fe30981fea3eb162482491f4a1871d945c790c2a8271a0427793c4a1870d3c86154118e1a4462a07c3c7034950361e3917509821d7242dc0df0d660a123a2c85b14ed0b3637783b10cfe1d1445888b30fea1f94166540b87e243443b254098b321fa293dc7fd0e1e49ea9f0c59d27c143b635990ed0ed1501e05781a0a80b07ac1a9864b080a3f52a01d399222950061dd918ca7ff01d410a53fd8c9642d29fdc64b0d4e1b2a9ded3bd11614fe61ef8766a7ef1a045d553f587c20e723c5c78b0e714fce86b93f187b6439a9f6c3a903d60d4c16850d58d4e435487453dd8cfa13e47e253d98c1e07ea3efc0df050a1f7c27350bf821642fa9e1c76b0eb64634305827b84f61a6a42dca0510b62a2c9ec89cf03922a249ee93c2a7c31dac8c653dd8b3e0ee4519867f27ba1dac54653c3a7b2216c5028a8b139e072454484710772167c51993ed27862a341d8939927c14f0e3b5918d09824f0a9f6ca33150a4fb4546876b27df14049e153ed876216549f5d3990e914fa62ca8748a7b34f6450253e78e1a4f964508fe0a7c71ccc5c78764a7c338f454353df8e1e3d729ebd3d705094f76339867f231a2a329edc60f03f14f664e781c113d54f5e3e287eca7ab452c71e42cd83d6094c1bd82cca7a70ee420353d186ee43a29e7c4f50d9d4f363f182d0a7970f1c8c653c98b2a47d23f1c7f50fc50b3e1ba82cea78f169c2e353c587a64c1a9e1c5c70b4e15729e0c3f1277f2034452d0d723611e2e3c588a4a77b212c29353bb901a4ee686b90e8a76f083494753b58f02217a9d9c70d27630f4c3b253af916e338242dc85b14094eb63bd853891731424386852711721d929d5c3df236145361ef870d229a33829ccc8ab2717435c9c3c3df21d14e1615a82f6a70315cc267537b8c1a20a2430c71110c14dc640783f0a2470e9c8918746a6d30acc37991668eff1644399877f0e8d4d1633e83f1267f44343a453078d4e3f1297fc59d0eb549e638a830d24f21d92254c48f09514bee3258736a5830acc8b3c3ad22cd4a9e3ff87c0a4cb18e410b522d8b3e06923c6c78d112146e640a88a4a3631c343b2516f81be06d28b3c2cf0fea442e45887468da3192c36850e3a2ea1694137918ca1871bc439950bf8dca0bda5d0c70d0e1e2e82857c70f0e65428e3878a68a11b123c27350738d523f1228fc5d50a3d216e42d89cea09322d442785aea03f1c3c66e87fca0030d2c38787fd0dda33727f6c59122d93fae45686ed0e853fa617486fc90b707040e389eb14ee433c42d4fc5a2ce1d9a3e1c7c309cd216e54282a315161aec280885b01da291c277910b1d753ed650281c7139d216e353885a9ea30f7c3b28f0da1b206ca41ec83d09c93b062478e748db71b6c37f4ea18d661d9a74bc111033139d63b3883d09cd38f62c886ed0e8d365e4598837095b123c2564ce18dda3f8266fc70f218933763998b8f8f0a22fa405c80b11852b3e425852291471acc3b4485b8d662e3a42cc10b1083167c966481b8e2a1d923fec3d90fdf1c3c3b247e987b21c3c8a6916c8fbf1fbc420477f8f0a22c23bdc85911851b5e30981f88cc722c42e4c7850e71159e24b85828aa3013c89045318c161bec28fc5e30d2d146602681f6893704bc3818330892318240fc44718b3e45ea1bec59f034d0c2603d91a88603271c06f89c08587182414fc04303f50a3e0b893570f9a023a12bc07321c5092e3158206848f1bfc37c82b52459067e08082be81df07fc064812681bb17dc01787910f1e46f487d887103e2134c1d4823501b3187c02d84d3051e4c5205ac0dd016a035c07786a319be38f46cb8143203e016c06c9001005e067c12b807701161e443c791bd21f60a7c9418e75058642bc30f85f710e2134c98a81f10496091c147c2b307aa) (ReplayFast.packedGroup 6 0x1e3c90e945f0a5a002c0c381850f25224609f804d18da010c5f5800b030e0614448497380c202ec6b684831afa04fc0218beb00ba01346368029089e06140458089292a08c40b18d29288e323247cc061017635b42418d7d0c3a04fc0218beb00ba013463680290016113c0c381851032208c90e879928be14b4044889182c61e4e0ac8c8c827f02ec6b68061027e120c6be413f817635b4030813f09c312145f5413f80c202ec6b6813f03db11bc6ac413f8c8604fca4a82311a52048c63681ed1b1e138ca3842098c264e5a0f6c13d1a86441431c829300f2085c9708c8d05fe02d407a816325b104fe30e813d1a8600c42fa8061089e05f409f81ed272a1e443c792c509c2138c8c5921d110a4c64910945f0ca2163c2848807112202ec36641ed8c3a30fc02e813d1a8600c4030844f226601740c290fb22e203b403a8279040e342209fc13f183504f605d8d6d08f60186030800b027a350ca2781ed187e01dc0358d5917d6116c8f28d7c83db513c03080bb1ada07b4646806d00f62fac6ac845b041107b665b81ad017635b409e8d4303da306c0c1818513ba063463680610016520a09ec185289a02ec6b6813d17d61184104d2f11af904f603080711ab2114c9558d7c80c304f46be80611a86513c230809b17d501861048beb00c2025a104c20922e230fa104c189030e104c030802703c6342409e8d7d072e0e3406b88f908b635641048d8f054209fc471406180c2306c0c48187238a339c01a813d1afa01140278beb18da08bc4b9849922e230fc0508057196e05b40c68087016e1e743c94b0b8f9a3fda4b9c04f18da0e5c03083850312061c8e2827719ce306c0c1839312e618446c982fb0596279451680b314b525ce05d946d1ad90816308946c80c304f46be80bb1ada06140f68d4300c200fc5f584612899018609e8d7d017635b41028d590412363c30c841503da350c2fa81870306062499c80cb1646009c17e82451a12078461f8ce700c209fc01e822312e5172e87e9216840b04f46be8185040a51320f6c04b03d9081605d8d6d08b6114c5f58d43007e07b625f9272827b02ec9788d6c827700fc04b40bb827a30fc2e58b0b0176306c025813b08da01c4a4c413b8176306c585804b082604f461f820519ce05f45f5802f00ae04ec5888b231a1242ec04581ed104235f285dcb0b0176306c025813b17d6118c6be8607251504ee09e813a9647061c0c481e300fa009a585c13d187e2c2c2e54b11840a2c446734b0b89d215c42c084c91a8604f461f820519ce02ec60d879b24e6091401f8beb08be015c5858b11844208bc68490bb1af92c2e300803d0f43490c90b413d840a339c05d8c1b09d216042b88189030a1e6c12287a100ee04f40738d43099209e414c8291007a18049398d8f1a1200fc3128beb0442016c4b9d469242d1e860c287a1053203b23d0cd5909b2363a09ec0bb1836012c209820519ce061c0c4818500ee039c013933905320a446c78d09027a35f411186c512e51e6e2c081830ae2062406880cb00961322102c0bb1836012409fc1830312099c065413b8b9630fa05dc13b187e04fc05d93771a1104fe99087a117d613a42c08571015e133c227845f1dc2350a05dc7a117d6016c1009321027630fc09f8225292a34a430480bb00ee356426c820481774c849d38c6d0c121e845f5802b030e06248e28d43094632dc0c6816d01121e448c5879b04fa02ec6c98245287904fe99081e10f422fac09d8c3f09d216042b880af099e061c0c18189027e47146a184a312de2c44013804d256e32da09fc02b00b6022c3c7921d21f61e440ef85810ae202bc2678183030a01dc0398d59191a103431590f30876050409f8b23161602c43be53218f422fac015813b02fa339c9908d7d08c608bc2fb94851a12016c9b080dd0115521609d9471987e4dde1489484a643339c9908d4326ee13a42c08571015e133c2278ff0a6ef061423f944ca6431e845f5802b027630fc22f937710463d943cc8d0900b64b9e110808a8f4304eca478c3e827713a42c08571015e133c0c38189014204ec5f587a11a12137426d8d8f1ab2105431b807125ce468c6a18479006e128c6be913d103a1e7405c8245264223fc01353218306010ca4b9470973f0b2c2908b9ea5cf01c4022947708da176421947a182762fac92587a0a56f063463650bb8c6601f4990413b827642ec3d051d58636085285dc293061e172e26d8d58827734242e5813a8f4313746c7413b8f424e54924813a8f431164231845f1ab235f44108d428277028402b8d0909ba363c3d08c8d00564e543c8878f231604ec26d8d5923aa4adc85d8d7ca3ab09e417f830b25ce02d285dc637027a19546a185ef23a91e8626e8d8f09b6356403d86372175172ea4a822119ce182426e8205a44e363a09dc1df0f4243ec103820501c2172c09d8776a9334ce48d154978446339aa4acd09045235f2a49c5f104521942a42c189030a01d40784c0f83060614a428183030a303aa48ca0d038227caa47c06b22e152362cc83b30e91522e86e83f2861f01f4187548988c617dc11793609abb137426d8d5ca90f33ac1178d80a90b52144ee81cb13e552160e881c31419520e0c38183024952063fe90d923f5515e5ef845728ca515c5f14b4586062d12a3fd46517cd305e0d68bca981f))))) (q (q (q (ReplayFast.packedGroup 6 0x30bc23c8c7e8a2f061461d8c8908f3059c0abc1ad1381039e60288870a6211bc24180e7220a055c23c822f0a2d2fae692822f19a111b6118846c82af11ec1c2838d0726183c05d8269009a055c0fc8beb055d3016443853108f6120c55a80bb04d201341578c050016055a602c483156a183c0fc8385071a0e4c5f5c2f7225e101a55acab51a0a08846714ab5845208bc66648f99a4a08a467b415784d20abc30781f9017601240268581030e0e142b88185287a0d7c20281570eb6313434e919711f1221e298847b0906046c0c38183030a2f9c5ed888717a6089c1118bd7179e183c05d8269024650f4024800b03f20abc5e28bf3177a0d7c0c6852102ae482c55a48878a62120c08d8be7030a221c03a807917822f1c0d6864b141d221e2378bdf01ce4414431cbc109c62fba298c53110c6221a588cbd304462f3a443c1850e8a1e9408d888690c714c48e181850e8a193c0c287450f4a0e5c1c68d3f25b634141108ce3017609a400582a928ce45c41504531830a1d1408d88631622470c298822f25e22e7e6aa84551a7d2d0e306842e962306143a2811b25e2221e3278be690c7046c05d8051009a012443192f128fd218e0c1808525e2302c4df864f28f5195e11882251a0914c6a228bce893f08b41188bce88db2f9c1158ce28237046c04d413d8a6235a208dc13d03da046c32b846d0912127a32bc47703da04f4925806f01ce07cc32b40e78312061414880e68caf11e41168517987635542718d8088f316042bb85710afa336c61784e319d504f609e811b10c6061423c85170cae1d1228bc06f03c651dc1c683930a2e4d9c8cd854b2881195e23b924b1a5a347444382910cad221e037924b1a5a06240c280e70caf138c6194479a496180c3198f650cae30cc24384791aba3482431c11b0312061443190df1865218e08d81ed08da349467b813d072e061c0c1838d0312035c443806d10c609bc6038b11054234b413f88e713c6238c0c680270082316a588c60309124822431c397071a218c1544887827a046c64281ad07260e3419680d7023607b42368d2519ee0e5c1c681851402080c4fe886381fa0a8228bcd251a3a114c68c44458c1e09d40fd413d888a04f40f98c9e827b046c651821f0279127e671821f1a0911b6236822d044e3332236ccd1044633da222c11b194632cc116813c83e718cc99a417d88da025a09ec1ed1935046e08d8187030a07b409e8c7f00da05640ab831b1112333460292ab19c604fc00194590a5a16042bb85710afa336c22b80691bd24a1c66a413d827a046c035806f00e201b46148c81190e088c64480fd09c6323a09ec1ed02364aac0f9849f088a0c6c28b809b090a05f48b8813c8a6351d46aa451782364aac0f99459088b15dc2be8c890446320422288630aa9127e0c385770afa06140ab8c890446320422293670aa907ce0c3818502b232241118c812496323c8cd8c87093e085414881f2893f492c6478c87093e221c0f9449f990e323c0c48185041e039c0f9c4e3185107b602180ba8237127c0148045008600fc020811b0bc6174c2ed8517048a1a3434581ed1806326c6538601027e32bc251853103e61f448df9213227a113c32b8cb28a63313c16082cb0a6232fa0f6c09b0082010c1c285770ae20e4c0f6929f080a4ca49284517893e2c4424f803f0082010c022813f0b0215c4265869d070a0e4c6018c9b194e313c65784a319921d2c17d8b9f197d046e24f811b0b0201142b8803f008204fc2658043070a0e4c5a18516962315dc2b88b1101360abc202929e9687101434e836b0e960bea588c1ed01352246301869a8f4b180c9b741ed8016010447c816108ee1214630917118ca136c613411b893e002c02080430aee15c404d88910f4a1014151929f043207b447c816118ae122408d41ed8136326c24481ec8f4b026c005803f0082010c02287a508ee12146559171195e136c61547a58b020e141c98c0f232e1e924b9d20f137d224624f80411122026c2b88577080a4a7c66488f902c231e247cc185030649b2448c5d10136127c01f8045055a224434b84852435224624f8041008604bc1c28577071a15c41c9836b06d20bec107874b066e4a7c38c855a8f4b1e9430592508f4b0e141c9869724a2004400986f706d5127e24f80928f27061c0c4947c8a2f0e142b8869d0d36182c3ad44e1830e06242f285e7004d127e43e813f00e201bc05d92ab093e05f409ec4e109b604f467e44e19876088c618449f8aee16042b8857d0006336c26d8c2e83db327c1118cb282fb34041118d68827f121404d413d9aaa088c66c411b98d2088c62940bb84d24f62030c061017635b4270813f1ab2017409e8d430236339c01e8061089e02ec6b684831afa08bc045811b19ce018405d8d6d090635f4117813d1a86180401e844f070a15c43c8918b237a4c6491081f109320b043788d930a061bf42e2918c827f018405d846f1ad9046e03080bb1ada07b409f804d18da010c5f58049183600a409e8d4300c2113c05d8d6d02fa0e142b8805d090635f42fa861d11f209f498c92211b26163c28b849f0c2625cc3c8878f0f4a4874a2f852d100e21a4448879301ea21ec6cc86d90dfe1be416081f505ce463408d8d290b8a02cc11885af16851e4e09f8061017635b42418d7d089e010c5f5861d12e6) (ReplayFast.packedGroup 6 0x75c5e941918312061426c84db17de2f0414c80f08247046c091863717de0e3431d8bf70c7e2f4c1cb839300ee01ec5e082a1178e0cdc13f830b0d4e2e12091d459023618dc1c6863b17ee18fc1c98bc7066e048c8b88bc082472f4c1858bef072e0e340c280d704fe0a84594411b8a622f9c61f8bef0322113c08d8bdb28c651fc20582fd178211345e38123179e077401e827b108a258c225854911062fda4b1c05f0a622f9c30c846d00c2060c0c4800b00fa4bcc5e98bc504fe03d410387d7237a1df45d280a1177a13040694845832214c408d947f17ce518c2268bc7089e0bf45e08c3f17de11b41cb838d07262f5c422807d17a60a84196827f168921165eb811b032214c4a3f8be7089e112c2a4872b17ed09ee5f9811b02460644227853117ce51fc2368845030e060c092800b04f521165f98bcf17b60e141c98bc505f6109e29082cb169d048e0c8844f0a622f9c08d946328fe0bf45e08bdb089a2f1c02f85f5081611b4030818304d221145f98963024602ec2228bc500522ef429080f501422d0458989710eee02cc40c842692c7211403082690c1e0e141c988f905ee07e2422c06104d2183c0c88531023651fc5f39463089a2f1c2278c3f17de1864236838d072607fc5e28845089614b42a4943d17ae0cc4959936717a5220e2988be711060182422c1910a62046ca3f8be728c611345e3844f05fa2f0461f8bef072e0e341c9800b00fa08245e982a117ae0cb413f83030c922e1208dc191089e14c45f3811b17e621145f1845717be254697c91a291071cac5fd8c0717ad211603082758c1a518208dc191089e018442b8bbd083614c45f3838507261b9413a9449009e01445e282fb059619240c1811b163109ee225872718ad09d60c8844f26f601820c8c53117ce30fc5f7861908da01840c38183031206146078be30d8a2c7413d8bf30be619444408883237a21140c88bdb0826183413a8bcf0f2e31b401384e112c6254434d8c33038a2f2a3cbc6c50c32194443f90fb0016015426c8bdf164601dc5e98797178109d624f8060832314c45f3846d0d8a18642f986511102462c03081911cb22f3c5de8c6904e909ee2988be717de18645f186c5163a11b457d8bdb1cb246645de8881231646f45d6827b179d2eb60c1818903fe01245e280d300761264903427b8a622f9c2fa80610c1611b401e920704f607c257dc53117ce2fbc5f186c5189e2bea58ec53117ce11b40308269174a4c6c5e74afb83064e2458e8bad178a044c57d4c4f97c62fbc23484d917bd30ce24c84fa981f01846278bfb181e2fcc619874b25b9303e2988c0f17cd31a6014804d18d131b6014804f03e20b2c5e24c17897a305a627c53117ce01843058bf3181f1cb45eb8bfb080a17146078bca832300f46278bc5030646f40c84c3388da0184305874b0d321a5c1228269093212f45e78c3317b531a613e8bc498cb1c9c44b8bf298c3469c1034c1797b612642608c1b006e2ef25d2c53117ce11b4030824504de09a45de8bcf006a21c2298c53101fa0182298cbef174a31845ef853100c218bca294ba598ca2fbc60b8bd318c22f7c2bb838d072615f40c4818517ee03a40398bc7066e155418585330d4e2e92632cbef18c22f7c2718bc0982f07cc0304b29982e2ca2630c0610c061aba62dc07722e130ce3008c3298af15245fb4c53a8f235442298d3a84eb060c0c48275019530ce01e8c32989f09f41659316832718ac03490fb032511e623c8698989b00f43009216987f46ac0304c3b8036498a619d22122f2485a618cc3102e24b1c3e8428f8c020a3a618c60126ad30be61789c902262792617c119022a26fa615c7cb26b2051a614d0fd10e1309e0f08049004d306e2fa92209817119ca2a444580921112603c74b17d710143b74b119936088464f48f9809a02ea298c4d917c5127e02880ba88f31d2c5fd446d81ce01820ebd3771781046e0c68bca81cf046c2c0857101ce11e4236860f017609a402480510996075c28b9377093d145e2988be717a6089c5eb449f81ce11b405d800b08f2046c882849f162223e428b8d21046235a247ccd2d0462360228bc4dd187608c4619449f8c1e4c3a236c4790236145c2368bd7093e07cc5f3446d823611e428b846d03e62faa236c11b08f2145c0f9846c8a2f145c5e78bd3043e2f5a23cc0e7023616041c685710726061447c84790c064bf432d865501fa11fc2ee85db0c66301c13784cb0d2e302c99c8c1b01da01cc151833706d1306e1cb838d05420ab420288911621302e1cb8385071a15c4005805322e24d4c15093130eb5301e30180fd0caa18cc32d847f072e060c1c68189030a075c154921b0542032c005927091f316041c285710c1e02ec1348049287a014426593110eb61a7223ccab526ee11e48828b11290e23e426e8c0688f32ad403e847917c62f7c26d8bc088f323e423c84db180f000c1178d68912333cc1108d1483af075c4484c05809e520a588cbe3178213745f74ab5956a2c445f348f9987608bc61748878c720a4c94a44799aaa08bc66c40e78236039c5e580e708f209a41578887080a3322443d2f10caf328c1188cb28a63195c47c447981ce4bc423c45178a2e08ac1128ccc8a2f33dc1108cd088f3326c1178cb281cf06142988483110e3014073800b00ea01e405d8517045e)) (q (ReplayFast.packedGroup 6 0x525601080130195524e1ef81b096470f7c591548f807e4ae2a43c3df036552163879152a9070f4c8b4547f808a1332a3ed46700860bcaa3dc44f180d51de32594771c7951e62ee86549bfb089c6fe54778dda198a29cc5610a7151d611f80bf23b50fbe1e683eea8e30e9c869546d8c161a62390c63d0e4151a644a86ca9e1b4fe41ef8f0ca8cf0bcca2381faa8cb183c34c47698e2a1da2993c73f264d518e3018655029f176c34c4149829e0524013546189061412679c73d19e5374600680949b9f376c6e882231b9d516600580eaa8af00340495381a7022f4aa2ac889007e005406554538dce1de27f2c5a3077e3f9232ec6d90cba1be2a27c77b0a6934661d183f48f831f043d781768d430efc0c185a310ca1a8468c8c68a89b1c5440d850902724eb2a24c35d02f5126e1ef90db21ae126aa23c2f30c260bdaa22c7030aa950f603d815c99130ad4644543b85ea183c69d5439876238f2a16c6831f6d50860208124a83f230c3e28970a82f435c5d2516b8c1e45aa9f4c153260d4f861e983f4a7af435c750c3dd1d414e762c9939ca75f1284603428587ba1aa4142539d822614aa954c11325514e5e2d58153037d458631d871c9bef1aa48b04d218d5634826f9c63d0e3937966f98de5045a37da931d2631ba63db41148f7aa7030ba4a075377877a503c1749360a6df1dcc8c653398b264ce29b6c5a5281e0ba43af53618b4a45d4137875ea6af164c1d2933982260662996c2231ed943d61ea90f4a653177c2f286b4a6430f94203531b8e1a3d42887c3b3221d4c5e2848afaa1fb0f7c87e93f8a6271a9c7dd53118ade31a270dc4531c354c1e15a832ca17f0ecc2cc90bea5e706ec03990e0a5cb0ef409080c303414b8604988890082068296cd283036d4b1e37c82f4a38b47146fe52b791161a1a32bc65717954ace317871ca5530ecc88787bb275d4a5632486cea5174af48ca52878f8a230c5d2526da4da08ac1128f5ea4db374410f8dcea4c7498c11382251bb5498e7b882311ba149461ee91b085b30b641ce48a38f8a230c4515243a02237f41158fcea42708b47af520f80ea01e473f51e9826a0c328e8c3f5101a435c75051c59be2088c71b51c182ba0ade15b80ff05e5469e15b82f4a3370e9c3a347238e46332a8bcc34507ee1fbe40690d707a61fba8b8c60f05f544ce88f812ca24b0e2c13b50fda1b206c224dcba5093606c2873c56b0af21342871c35907ed42fe3a491570f2d42ee0978330a0e715a49c04ff98e7e08f41ce4d05874e34141fa4d1d8192347274bc59907663a5c0cc46e381ca1b8a3bfc6ed0efd3f96090941e9e3f01d40754e97a2ae3f8272cd0e10146338a6ccc0790431364e37c82f69b1f461c3434d7d823e04840134d6d8df20be26aec3d106b6522c4b84d598a4246da6a8d43303750e5e1c88383072e1eb26a1c39107060bd2371c0e3004d0ae615c86e29a770bd417b8d37809a07ea3d8c7b1102534a6268847b099d349615b80269a4347e41ed93d69a3b168c0d44d19823e009a3cdc5710b021e6c2674d15834a34040d347ada2761eb41ce4d0980924c72682c80f115a2112680c047019d33f60d381a5008e49fa67bd12507ed33ce15c839c98ff31fc17d4ce7a91647ea671c1bb21c201cc0754cdb8126122a66cc3bd05a63f9266ac04b086d334600e815c999b140c7d44cb78cfa3eda659c06f0429323e169839c991b08f49ba4c8987d20e72643c049238132162bc84c8990319f49f4435786ae0fda63fc39104ed31b613b82390559147615a851c98d30efc0d24c6587ba41ca077c04701dd315e30f949298a718fc9b64c4f88ba396214ec05b05391a8600686a09653184459445ff87ba439a091c5ff024504f6629813c987f13b4a1642cd86a60b320c8c19128c930ce1e290e2984f0eac74b4c17845e3c7a188c1050621303e02592e4978b0ebc5e2481b87b2206a3cbc3b30f2d301e01e9212849701a41254bf78c2650f213ec03b04f92fce027928a84e301241384bef80f64e725f1c415255121ee033887a97bf0f943cf48658306219240bc185102d14c6308853097b701448e84bd787764f825e9c5a5282d22ee03e88ba979f01447fc4bc78b1213e42da4bc58b2e50ea5e0c4f5260d2ef62c683ab039e16cc8c29438975b069ca1b80ce974b0f7c3b24b45876616643da88ad033242fc7f04b418b22044c1d98198965310bc2d194209647436c86b81b1060e1d9258ec58d0b652c661ad83f695f747a40d84971826e06c24b1c5b3110747743b24863a1c21d12422c3a71c791e5e2cc819a8c8f1a543ae44c3896a130c2c1421d843a06ea269c05b09a514c6027843688f3061c0c48c26889b182c996427b8b8a1db20ebc1c1039227ca0c8c45b08c234da091c2cb03e1046e091853117ce01840c8800b28ae046c2ed85d10c2e075c2f9864717e62c7423c41d7824614c45f380610322002ca2b8bdf0236177c23681d704f62f8c3cb8bef0c6a2fdc6328bfa83af015430b87d7104e220421d8651089a2fbc27186ab1782081c03a8bd28323048c08d85d10a622f9c030819103ae5184a3241d7823606440918bdf03ae185c236827b0fae209c21d844d22e2218a226c6390c6a2f4c5fb871121e509ee08d85db0ba214c45f38061231646f460b8ba50d3506465f1812303222f7a0ebc06900c6) (q (ReplayFast.packedGroup 6 0x369aac8c72b2b2156966bb95a38e56348aad0c72b1a35506ea0d8a0d14fe070c4f9559f9a6a1cac6d6559d8a960c22acdd59b08ae117469c559b9aa6114c69e55998c261be235fc6370d7d565e2e8871aab2b1cfc39e81e1082618542f655938e5a3652ac8c7271a61563e6ab8d4108aa2fa2abac3bb2ae93f0e0378fc2ab1b16fc21a558bab162aac3418a94ab171a0433f8a96ab130ee40d04c618c3e31827afcdcf045e08a47af48a387ba228c8fc474787a6162c3a355878b0e16caac2c6a923c147ce1e891f2ab0706ec3a24b1d8226073c887918516394cb62d483e50375490e173932c9be3490c112821f1be14b9e01792e6ab03099c5ed4d0984ce342292bc62b24ad3db67b08f6d0442374aa84d509276137d610f8df4aaff2bfc56b80b3156d55f6abe8ded1c0e087c6fc557daafa08ac1128fcaaafb3f5c110900aaaf7010495c549d802e5272abcc3bb0eb135461f28d50aaef04d41eb8deaaaeb1dac3ad55738b3e06a2ab8c5990b5e460c7f0519b856649e2143c28707ed1d1e1d385b312c621ac43a88ad102a466c39483f2893b22848cd43738dda165428491ed10d221ac42488ad0a461d1c3a18373093a201aab7c4f50d4e0fe4366c6cd2adb2254437556b87e647bc2db55698b5a1dcaab3c631256955968ee85b6a96716342c389eea9071c341d0948329654dd634493749a43037c69053bd9fda1bcc9de556387560662ab0c07523a5557e1ee8962aabb20541fb5361878a4d82aa6c1c72a9906d61eb81b4a6430ee499041238072048aaadc02f0005036611480d881bb08a406e53c38b3a4f0a861c3d321854c460c182e52622323aaacc3d91701477e8ef85b2aa93152caa4555785ea4e24179555587621d1aaa9c37f0661554600a800b01a501fe0f1807eaa9f253c3768956a2af455c9e4554d87a225c2aa5c0792519552603d844aaa8f005400580caaa8b18fc2f655438b4a503c178953eaa83118c50e4cd5898e335263fcc7f086154fe1e0875eaa1354244614883910616d2a9ec3d323e554ee2db91ef07ed54e600e800f019d54de0818124aa6b23340e988f6aa6716943af55318916104c21485ecaa5f46ec245552d87a647820ebc5ad03ad54ae0e788d2991306146445529a4b6099c26655279afa0692a92cb4510d5066e1d2819aa7c30e9c9f055238b12161c54755219dc210bc7fa861105f1547ea158a6aa5bb182c96e869eaa3b34ec2ee86f8aa37181430482f4907f20fc4094c7f80a231fa0ebc1d71382073c4ee41d783ae07144df55198f0a1cdaa8bc58d0b0e2c4aa8ac3c10dee1d7a804c9c3039227e214fccf30df1087631e927d04390966307829e835f09640d74f7b9ef63d82609cc1300c133563068cd49f9301c47e1c043012d37ae12c81b09bcf010c9ad4c8f85be323a6f2cdeb1f86379c111822f1bc93f0e6f58231044e37926f3cde704523f0a6f5cdeb1f92087c1158de49f9340241108e049bd73f547e482251bd550d6a1a89e9039e2732a89c54d0375544630886f898ff0ef4025804f18fd543e1c8838305f5144e2ee8512aa1b1bb49f2550b80e601d4983541ba83607440e589dc9a4b44ec692839caa13213c2da5507a21a0fdaa82c5dd0ba21be2963c1e103ce4b1aa81c64f0e714b1e2f585d9258d449e42283a7224d54061e887bd8b6a1ef40d954ff8b1616242c38bb6a9fb53f40e481d3140553f64e081cb139953ee17b86d91b27511c6c954f9909e16daa7bc345139553d61d3877ea9e70d2c5334cd1802a33420dac14103694f061e993c0a9e317a42eb86fe99cf071c67354ef8a7245b2a34d469118153b65ed93db25421332a5bc571296e11b2a75c68101660952a74c1370f8225c28a5c5ff22963202a54c6ef2951539e8a58748a9cb4a8428c81a0a267060c2d29132a9c7184c37d4c31806230c2a2bc06b28ae03a293ac03f24e951660069458a9c3003400580e89d5f010c0494ea7843e000a74acea71d2a088c75742518fc20942953c2b307ae4a9aa6fc6a71d8143ae5c78736850743ac1414d518b56354268ec3c31a391da61ec8768a9bb07ac7b554db8dae4f6c3ac54d984de0aaaa6bc3a70e911b7e31d86dea9ab045488d51e985660cf48f4541f87be507c8d84edf801a3b7aa69d40f286e04a2323c3c50c8d53461e2839ca52b225494a54cf8c221bfaa66c60f0d2d532e32286cea993007400b80eaa98f0cf41864ce787be339a15ec2bd065d44d61e99134a98b14147d454c3803a003c06654c18de6164408a9166a97f0e84a5954bd874a0fd2a41d48310190dee1d68c8085630d3491f8c2685030dec1588280a4f304e493c54bb85760cc2a56c59929590a1e143880ca9670f4ca5954b9a1b6435ca4393f901ae1a8c15054b78ce65002a5ac6310bd94e5e1f49396a9670d3c1f94281865e0804140527987b249e28d0c60b234152c630481fc8f4f0a243d34287a1b6521a141c28706ee0a0aa56d4ad225152be1d5859302320662082c105057d4b0e02892c2a54f050418692a7036152b645a8789184d52ae0078017012552a62cc9166a65b012499e4f7ba65a3deaa53c049008e0bca72ac0d11ca952961e09381080d505ea0b880ca9470f4c87454a18746094aa4fc5f703e149c6938807700d6122aa4ec00b0249526e1e0943b0ebd526617b804d05e9525e00a800b019d) (ReplayFast.packedGroup 6 0x20ae6048c230e5a3062105d39100ce10e43e3873b27060b943078d950416580a000c06900ce569c21c87c716be2da400093a704175804245400180ce569c39d8b6d0dda01a403395a70e762db42c887c727221cfc5dd820b1b0e0004a668d94800317d430e86c70ca2220443f918b243a03ec00084d5087614249a0911a841734c44b7873f0e7a0e3c1ca81e10c1217b4319862f065e34446d3830516a901a603395a718ce082c0348b690e762db4a719234841712842518c6f088a3002034c0672b4e319c034873d0e761be40338c6708721f1c39f873d070e1cec1ca81e118ea0bdcb0181fd0026010c2f6848b09b218b46394069870e1cec1ca860f0c26511c6378c7509422da45b686f31699019e0338c59041656d403444df89be201a034c72d1a69019eafa95e91b12350462c820b0f8e1cf42ba838f072a01a42e8860f0e361c746bf852d0a9a0bfc645832d00ce2fa424295e280cf019cafc8d8280cf349c0b5803100ce17f420687c70c46198421d8827105620b48c592ad2632051c00386e910bd01a6afa95e91b12082c6a08c590e7e15fc39e856f03c2516c02681fb00d218f42f695ad190e35fc2688c192be6129c4d240699a4e1f1c6838069027e2fa2034c06900620894ae486351b06138c61e88730f1e572a439d0fb243a21cc879925719160bfc29695cea8b7349c6a086e50e7e1cf41c3839503c20bdc63581fd059214840098043169e17b45f4863d044a341a016c05d005a05c40464c598e7a1cecacc8c58a4bb560c6654c838c2656e2105d4e304163166ada8daa841757d410587d5ab6a36b218ec73d0c7a516a105d5e90f8e1cfc39e95b52c0e581430e95d70e361c74296854d05fe0c7462c80690416495c35b882f04f21f5262cccfb18b2320c13e806724b9575eada863d1a2e18d4a7187c72bd256d4b03960504160bfc38f852d2bae495a105d4e32b6a582410555d7abae209ab04d5d70fad082e034861d2b6a582410555d7a316575ab04c6b31b4958166a08c6b04fa206487d921d2c12185c31e86351a0e360c03492570a5a581438f56098e7a1c6c38e852d063a495c6835607abd21f1c39e938305ca14642f785d10c1e0d9c38d831d0a5a04fcb038d4117d235fc683803124ae209c8c582672442129c60c560797fa345c11495c8abef57dc328560585fe1acc105560396ce2d843798b4aac03010c17295ffa95604a2afed5af1a8157d6ada95f4abf7341c381838f072a349c1978225060a2d6aafcc73f24c157d6af495f51b1957de5fe82291a2d57d638195ef29c6567aaebcdab1a9e575c63d5383809a4e0aaf9c6730afe15bc39d826709a257b2af8d5b51b3957be6c687271b5557a624195e8a4cf089493355ed924219f448155e9abd21402616ccbd09c630b2af5d5eb08b2115469e55eb97ca11445ee4bc9ab6a359a3e3c7c7179157a62bf856f2b5a342426855b78e761db2ad3c57f0ade132c22284c8979356dc16a8bc92b4d56de16a8bc9089e496cad4d5a917c2114c5ee549183ae52444eb5595a9fa275c53f81c714195606a1a89d714fe07344f95239a4722f9422d8d52a667355c6a084511ad52f262278bc91f924cca5e4cbc92622113caca8d411dc256dc24fc57f0ade127cac084ceab6f5654988827b8e7609ec6c655959792118c39d95d32b2a57a439587272b6e538c6ba827b1b5557a62ba841503c215bc39f857f0736185436f873b1aee09ec6d655d38e7a56bcae98d4aab5f1cac3938d1b29c63522343c6610d821a1a999cbc92b562f72949c72b17b12f26949846103c24cccaa2844f08ba3f245ea873d0e7e10542f6863717e215d42b7857f07361b7c5fc8be5071e0e547f98bc9066e0c2cad7864f16b54cce9498461089e4ccaaf3c72d1a454cce309860f0ba217d420582fd2666015403d807d00e22f245ea8bed17ea2f0c30f95b117e2198413f85cf288357645fc45cf83be1b5418585cf0fab1f541055293a6224a4c5f4844f1f914c460f0860929694a4e22f840b089e35aca2094e32bb2361c6c485fd0daa3fcc64580592bce4d9c683830b0c5256c4af4841b073215fc1c7856f2b5a1404268804904ce4a4c9888366abd330f468381df1b0609fc10587d70d5a4bbaaf3d5d9071e0e5496d8336a883113c7f98d270e7a0e3c39d839528820cb48b08d890e5256646c35441a6ce510445d55e599821cb465255e3ab0632d2af0c6b51b2135666938d1b1a6231743638d58abbf00c407d55458e7e1cf420a9544abbb1534aedc73d2675344ea718d112bb21c9c68955d98e7a574a8b0c73d22c1575e229827cabab538c5fa55d38c76152438d53318bea118499855d18e4e368235fc73f0d7d538e39e873b29c5573e03991c6ab9b1cf439d8d650e4e358ca71c2e729c5572e04681731969572639e871b0e3a14b417f9188ab4f113cad355c78e1a36b2ae2c70d2313462492b55c38a9a1c6aa5ac73f0e7a1054a5a55c18092099c93f55bf8e7e15fc1cd85750ade352c69c95bd882a1b7aaddc4d91b3d56e639e873b0df104ae028812aab6f1cec39395051a6156d639d827aab67129c91055ad8e7e1cecad655b18e7e4962ad7c73f0e761b045f695ad84d25192ad5c44f24b5141e2308506ab53116c2308d38ab4f496cac755919a9e11545fe498d8e1a2632959c73d256534ceac88d330e5a)))) (q (q (ReplayFast.packedGroup 6 0x15d41c78d1b006220ac60d8c09093257044318ca48c47186436085f10f8e22043288c570462188c67c470797b21cb46418bf48dbf141c36f95d90fa91b7ea7186432b6a57ba283c089013a1b042f880010f8e34e45f085070dbe462c4408c5719fe0c74ae646df8f8e20ac608826724864a846b182e504fa318a283c0310c321b042f887c71a3e08c48cc8881110a462c962882b1836304424c95c1186e015c65681730a0d02260008089090a010c35187c707320e3c7e1935b19fe30dc150827f148d188e31f807d08de468a21cd2691abd057e6ca87272bb202d204ed5ad2be102262398fc880d356bcadf40678002354c9888d6b00ce00046a993111ad6105439f857f073615d42b781e10c261b7ca7195a480cf35d439395d91aed000603395a70112082c0af8001182a01240fd95c11872138c8ac8d728003019cad3800100d2022421c8d6b013a35d4105815f1ade187420687c70c46146417295e68c4717d441591bf094e35d439d8c670a422dfc4d08bb70cf21b9c42f415f848a01a40338089087235ac2fa87c71ade057c6b986610d82099c60a84a7094b363c415415f8112019c0af82671829057e04480671ade091403484391ad617d400087c70e7e00dc253882b103a49843ce8d0304522f940af8713187102762fa87c70e7e184c1058c871ade3054253882b103a222c25282450d0e35cc9308d030452089c04e44a58c2607ec5fb80431a4608c45f2409d97ca0274691443980ce569c3048da70c12022403480670f8e1cfc39e81e11ade10e46b986230cc212942f6862f0c6635dc68187071a123052383c1df0bf210344158819243a1de43839256894b02240338d6f087235cc33080690bf218243e38013263a09146438c15094e20ac40e86a7256d10e639f926881131cfc044926900d210e425084a300ce569c1058c1d2b82136c6204439811210e492a84db187910e603395a708721f1c4398ba90916010c43e806708721f1cad388731752122c02180890e761aec8ac8c8703f6136c1518bff0ede1292439c0892bf2019cad3820b00021cec3638d0b1b3a089c5f58d2a894b1cfc044926100d2136c89e918b110201a42fa861d0f8e312c0af95f68437569c105408989b2019c03480012b4e086c6c186090416364425085f90f8e321c610803710562074411879d0f3212945f8805d0112136c6228f651a1e089469793a718e605b465e44a58c12321c610857f0aea15bc2bd82c3048a12946218713814202e2252c4891bcd086e03484d900ce569c1058d9109421b1c54a406980ce569c39f873b043635043048873043635040338d3d0e7e01a436192691a8d01a60338d3d00d2086c6a0860900ce34f4ad3873f0e7a078431685ed0e26303425289a48e27086c6848d408437019c69e800109b2136c6a38c35028633ec1148bdd02bf010c43e40018002086c60684451a8a019cad3826702be31d210dc0010e26350410d8c5f009a019c69e95a7017635142528bba8e27000403395a70e7e1cec304871310e71a5c6a2421b80ce0004ad3873f0e76086ca668d448437019c0008d3d2b4e1f1c39d821b16ce2d7c34184a5167e099c606421b80021c4c6a0861d0f8e019c69e8439091621cc2e8861312da352c10d95c919f5086e6a48d410216086c3968d5892db000438995fc90e71c4c0008d4110e656bc6a548738002019c69e873f0e7a078443985ed0c6a01a2439c067000234f4ad3896f094a321c60647138002019cad3873f0e7a1cec0f086090e26352c31785ed12ee25bc33e89748e271f1c0008609261e1c3c386918919f501a626c8d468003019cad3840d0f8e1cfc39e873b03c2000401d80690bf21c4c304887309422db44b7896d244217b440c86170c5a18bc5b586c30cea3684382877890e71c4c30480690002019cad395b90e7635d42908b4d16e219f45b7471380d2000401d80672b4e1f1c39d87130c2621cc30e8b551aea14845b88b690cfa46da5aac0fb22e62d52439cd6b1b0e12842908b688e2701a42fc80010076019cad3840d0f8e1cfc39e873b03c221cc6b584a116da25bc4b6922116d619d42f688190d86185c87d8d830ef2493431a8d071b121c4c879487380d2019cad3887309422eee3638b6a90e7187403485f9000200ec03395a7081a1f1c39f873d0e7607846438873182a1b04253882b1ae62db44b7896d103219d42f687790c6a1c146bb48738bf218743288881231603ec4158c1480d3019cad3873f0e7601a4a668d6e80d3000403395a7190601a45dd820b10e635fa5ddc4a316d214846ca95bb01fa361a034c0672b4e320c000806909462da429095ad1b2901a600080672b4e320c30e87c700d214845b484ef236d2d5630e86c7233101a66ca844518450006034939100ce569c21c87c70e7600046ba8bbb1a6230545aa848b1a212d569c88d750e7648d45aa8d6ea46b18246d3c73f0e761a5a698c067088a31d46b74d1196c21bb45b34c7580ce569c21c87c70e76321c133860909162d9c5af8683167d2eee00080672b4e2eec60a8c5984ce057a5ddc00100ce569c034820b1ade4e446ba873b16ab129c5a6cb6d0dda2da2415c0372b65082e39f873b2999000603480010942128c415820a90e718246438c1c905701343048c8701763072105c4a309424e44105882b2722111469595931afd) (ReplayFast.packedGroup 6 0x26742cf888d0f8e1ad44afc6a71f4522364ce85e50bbe105435a86a71f311f1e2e1899d082e106444687c70b0524ce4638fa8911b16a444648c7882a3e742f285df0d6a13647dd488d92be136c26c8f0c90e73e9c415c4d91f35200e2cd942e8fab136465e45bd8b8616f447e47c78bca177c3ea45bd8e82102438385e50bbe13f43e3894b134a167c2de87d58d6a1a9c65e47c78e82102438384fd0bca175c34b87c70cfa246a2dec5e50bbe1ad420a801b082e106401085bd0b063e747dd85a909c603a474847c79f6e32e42de47078306175c2f4954f0df232fa2e1c4150f8e1c1c2e18cab08a2185a383c415195a114c3838cb48b871e843ea45bd882e10642de85c30b051f563ea86168f8f104c3e344098812113c20a84130e0e200c7c28f8908b620ac6ea48038812200c2298707089e11546ed882b8036004c04a480388121c1c22784150036004c7ca8461012a375a35fc5450d7d1c1e22787068fab10542098f9108a23e72383c5df0bae194a352c4611c3519d68ab8bc48bf322543644409881224542fc86178c2e32bc65887a11f51188e1f581ba890f1a9c84f44098bf216642da84870bf221ac43787b5115a188c44a87971fc2523405c85fd103226cc33a89b3118e102437387790d4a532a243c5f9090e245448486ed2ae1121e3838487082616f42e18ca9194e447a383c4131f0d1afe2ef85e90e3517e62fc86bf08261c1c4d787c799523e4465387a18b8216ec88f47078e82175c2f486f90e0d1c4e3db884b0a491c1e20986ed1f191afe27687128bf31afc38385f9135e1c4e2cc85b310d613a420987b50f2e02bc456948d0ce6133448145f989d217e44d147078d7e188c43587070b3216cc48a470789d217e495489328dbf0f4c1f945f98b3617e236ac4ed12051afe25184a1217d188e3da88ad221e14847f046178b8a33242e285b90b7e332c88f45f9882e104ca1784cb0ce602bc85f448788263e42211c4870cb50c5618a84228a0f17442ed869a894b04540888b12893f2d3c58681131589124602b84630115082e02c820a887343ec90e92ed26290b0e02e802f0f41086e2fb8650841700bc0b5822b0119057e1d8867f0b161d2205cc5f91055024e01e931880d31674aba406780024c34000849f237500060f0806700024c44034830f0c7e01f4aa28613220a0a448ce854902be024c6cf84dd188d024e04984dd2ba1024e3938c488113074c3a3406981120004988806900ce1f1c0f080931a82341c01885f90942077c02d92211032208c3cc808b044a349ca718d870416360c0af86250171082e20a873f0e7a18dc8ac85ec82bf30f426e8d82817335042fc840b0172360c33087790daa57646c440b985321afa049c0932ba60002049c06701121b1c00080690f8e577c8c5888118ae024c1188d1319f1024e04480670d8e128427495a716d502260009311082a01a403387c70e7e1cf40f08089043635146bf80310946307402480931b2218dc2f686131b2a02e4685822900b6099c0fb808b0f22462c13e872d18de0b9469540b9843600040498d91013301f48824093843600049888d7f03c202640498d0a8133086c03380891a8a128c60e8001262235fc034803109d2569c3e3822926465704620408980ce13a4ad3808904163512044c0012622019c27495a7013201a40188067240e206487d821b0112000403480b91a16187c02d931505fe1c3c8b080b4817300040f08093aa8a184c0af4089800201a403384e92b4e08c41058d2b29c6057a000c06709d2569c00080890416356a044c0011a7202246ab85f500ce13a403480810916102cad387c70e7e1cec25095df1756265c5af8819046208a468f8cff29c649846b18d5f0cc21864a29408980d2000469c803100ce1f1c304821b1ab617e42509221103a222c04482450126489c6af40938d864d2a044c0011a72019c10d8d5b094201a401887c70bf2488440c90fb0c12102c39f873d03c2124498e80130bda18bc31986171aca33fc6b1926705ce347a034c06900024c445f082c3048a34e4304806709d2569c3e3873f03c2082c6438d5b182217e4250882b103a222c04486c30871022639f873d2696357c31689a50bd901a6000806917c2355c02180b91822024c000821b1ab6010c0358089186d02e603384e92b4e3162044c067000234e42508037227a028440e879d017213741228d5f22b207ea034c06709d2569c034808904162fb210dc06709d2086a04cc20b1afd01a6034808980e2010c23b809880d301a420a873f0e7a07845f48bf10c6e17b43098bf50e4e5102034c0670cc21b0c0348be917ba17c430c84a101122efc627913d10322074445868509ba2f0c2528bd505220c3a252cbdd0816077c113877917b21b9caea408980ce13a4ad395c109ba2f0a034c089094a010c0fd826700020784034804303f609142f8807100ce1284343888d237e44f407d803b180211dc9b544a58086019c36186610f8e35042fc84a1011207ec6438245094a3062044c0710ba2200a033c0670112141a30bc6170c5a18bc3198d5f1aca33fc33086d503be1de213dc73b17d50226044931104f6019a044c0670112141e0008bc88113022403395b12b6a369204ec22900b63182044c0670dbe141c044809d0d821f1c3838623231611bc389823116c91c4e04e85f10f8e)) (q (ReplayFast.packedGroup 6 0x156a078c91b000224545ec932912bd034e0e79338819f460c8f6407f8bae004c078807f03f6000a03fc5e50bae1a6c078848700fe0644078932901a6148484b80cf0d4e25f2067c0130042093c0678e628a43034c07893290026008429086bf049e177a35fd3290826418c009802112f2129c2efc0cf1ccd148606986c11235034e2f285d70d3603c40c8909500c2121c01280d321421d3488f840520721cac35f80b4890f03c4000876d090d034e3968405207101fe009841300424f2c85280d30a4201fc73444878bca175c34d897e8323175c2ef8654827b1a04632411b85360c52078c0010daa2452049cc2d1959009604980250e7617942eb86992be1024e39d8706804b1cec2f285d70ade104c20b80250d321322012d329082a1cec00089150bca175c34f802500260084067806708261b540018d3d111a305203fc24f12f1000699485e50bae1054049876b0b8216ec2e280010d32200c4b78061223e00966ad8d9109b235ba000c415012617142dd85c10ed617942ef85d70026104c01083ff13420a8c34b865519c600943d0818324e6304c09e800113310096151801b004a004c010807f0126177c2eb86550ed617942e085c513421a5c20283b70732019c13b80cd25c2019c20a84131bca2fac245896a80034ca42ef85e90aae249c38d800117ea234a049d329012616fc2cd859d0bca175c34b84871235024e2ef85d70caa006c08d84150026104c66d81910b4e24dc4c685df0bd21c6c078811b012624cc00d80130e8a025c2098bb7175a116422884571c2524de049806907760f8449b8406924b115c2318e0e81e306442d3809300d203c4492893786be53c2492c5df0bd21c6c4c68fc081e306442d38093077624cc2ef85e9080e0f8c1f08725131a006c01080f1265210547cd8fb9071b138c74741918b8e046e0498bd70ce601a41dd89330e7624f42eb85e909d216e488f838d080e4d4c30b80250036046c2ab848502b23044905892482374bc400d80130e8a025420a8413023606445cf4927924a249c49b4c11919a2fd60e088d8932f57ac6a98be108be34e2049c5d70bd2265c2dc86f90125265e2e385a70b522fd249ec5e50bae0ee40d2893d1822265c34b4c119832253c2d389330bae17a4034935327a60f842ef8725182130662f285d70bd20f8c15193d30d324d4c034493d8772069423885d7002617a4010893d1236006c01080eb17be1a9c60e8c1911cd30769948ec49833037c46c493d87c60a8c9e980cf26a624f44014c11931a006c01080f126521054862909309c63b1a4d7c5910a1204549de494587d206ea49ec5b90127024c4d74927927a25148a689268b874df488c44099822234c1d284090b86248447e89330aae23644668d5d1219304646981cd119930361a2901e981325943b34c0191a6073c4664bffa9ce4fe24dec9bd17fe42e4394904497ff1c9c3969052937b4144863872b216d269e7e08fb10e4e3efa4bfd0a512df25bc4de897f0d02269a0e8c1d111ed1b3636685b697eb233446c85df004a006c2f4871b121a0564386813719223d7464987a10ed92636387898c97e30db43a44bebab52563a5eec8ad0e852f6627a891a97930e9c8f94bc391b207244664bbf881224825d6c41508262eb471284531777116c7084bb7882a104c82d8e2108c242225d6c415082641543529078975747bc1f94ba989da16d25b7d04922d92db60c185a3223d2dae1af840682ef04440bb494b8b1a16244a54b6989de365a5a6c06725bd2cfe0cc87b5101e1b7a4ddc021175926e6042817a93671c0c9b144ad89de12b24d6c3f712eb25d4406499f8c9641024cad1b90e7126161e381a885ef0ed417b49778dda448a4b0c70d22922e924a7c73b0306169488f4521a0ce129c73442f7856a0d7c17b451b856a0d7c20cc3e10659024e049911f1992104c6a68183030a0094009812518f214844b0894f038224da049c73b0bbe17a404984190e3636b4376870d1371106604989850aae0e1c0338395004a004c2098d4f0a4231ec09482f50a361cec2ef85e90dda26ec4a284190e061c741af899507a6074c4b144198e760e1c033839505ea33d420a84190aaa36b4af78fc70912345c5fe822112ed261639d8b130dda267a049c4131a9e17f40338387072a26cc4c282f5135a024c2278b12812714b42098d4f00ce33d420a8d670bbe10640498819243a495c68b831d23b215524d6c5df0bd226b438d95c6962710546b384130036004c04a95909367019c67a802500260b04165812918f526be20b84191b5236ac2c149a59bc608847ba49a3a4da3db24d0c5e50bae105c20984c9099609bc34c499da1ae451a4b2d1dd0b5d0006000896513721c347d38fb909ba3d42499c59d0e76105c20c8932932f433c34c4487920657b4277848692eb435ca514933830a24ca4b7c96f134a1a0c4be496f8cfa19fc4bc496d87ca4e6a4a4c73b0edd24ce2d48582911b093c25389788f8f4b4c29244c1898245d2383c91b124219fc47046b5898209bc06745bd8dda3eca000c4090e8217942eb85bd0002166c2cf86971296254c33e84ef1f41000620487410e0e16f449986b50bbe175c012801b002617a420987a10aae0e541c380010df21c6c3b78cc1198e553c0d2812905ea0d7c93591c7131a32841858c7c8d6b170c2f285df1292) (q (ReplayFast.packedGroup 6 0x1c3c5a9421380ce33d4117824a84172334000873f0e7a084c1058d8d0c62181c2f680111051082e10995d91b5a190c162820b1af6118c5fe92d72bdd082e109806719ea17dc1058c7b04fe1f3c44595d91b5a56c46d28323097e0c0c61243238c860814af7430380ce33d42fb8499097a367412786868417019c67a85f704262fcc3068ff51b3a12641058c25049e07bc3e7888b0d0e56c46d2420b84263fd45f985d1058a12fc6bd846304150b162ba838f2b3a497213fc06719ea00e439e873b03e2048c16092911b55084e109827f058a3fcc64c42c58aea0e3c097925c84ff35ec1098d4f2bb236b439f873b04fe30941818b5f09423674137869f0f4a0b12181c21304fe3094aec8dad0e7e15fc2b7873b099209bc3d28d8d0e4e51b46d542c58c1657ba13fcd7b1a9e15fc2b780af0946132c54242139a9e084c6c684610497026c5fe42139a9e084c5fe845f25e235ea109c6311a9e019c67a8387072a01c49b5910118f60bec2138daa841711245fe41a9835234d410592b31b5a1ca41818daa841734d439d8d8d0e5a567c32e8daa8353092c0d48d671176082c6c685492b3d082e12581a91ace18fc109838f072a0c8caa483308353000412581e30e7e1cf40d48d8d0c661c942f641a99a6a019c67a81a917fa08ac017845b0bee09fc64c820b0f2246f416281f084ff092c195959e84970bfc69a806719ea06a45fe822b005e0e3c1ca8d17065e0cb47e98d6721e61f5c8de8e811b560b142a681f1255e17dc6c642139a6a019c67a81a917fa08ac017838f072a092c17f827f0426345c196815500f6359c87987d7237a3a046d592af058a527c6c64213849634d40338cf503522ff4115873f0e7a15d41c7807500fa01e4109820d037e359c61d87251b1a116c4318b4708262c82392cd3500ce33d40d48bfd04560e1c1ca86050c0e546c6d59591058e2d2a13fc38f072a0cbc03c8330849734d40338cf503522ff411585750af6092c03e80791ace326413f8dad0aaa0c1c2998b5884ff1cf46f9424b91ee36b412591611acd092e68b862b11ee36b469a806719ea06a45fe822b005e1cf447e8dab1d021f2c87d824b268e3264039854d18961c9413f86351b4923f639d865c91ef345c02a8d3500ce33d40d48bfd045600bc04887d7237a3a046d588fd00f6359c47b88d291fb34d40338cf503522ff4115802f1a2e015404887db258a32640b5808691ef4be4ac848e78e7a0e3c1ca832f065a18bcae143038e7a1cec30286f8858b019c67a873b05820b1c37e8daa83530b1468b88cd1a6a15d41c78395035201ac0368c4b19320cb40df8303163e06b466541a9919a34d40338cf5070e15bc1ca813b0352025a162c8cd1a6a019c67a83870ade0e54a4792b9035330940208c7b05e606a41628b0d031a332a46cc0412429234e1c783950e060cbc90c48cd80ce33d404d8bfd045e1e8632d8d8c832f044c0cb46d987220e0c17946d583d6095230bc6171e2a374c0b18ed08c2f3b246d881611b7d12962528ac7069e2b12252c35506b62d2224fc4a5093d137e00792ba857b1b6415e44139d4243648fc440983ba180401e93b483a3435c9d940958b6621d440a94bc80370ad424d40138a12161c2d7886921ae214c3b287610a6a0de426f400183a2245420481830002185c3d086d48003074448a84090b3e060c000801b002623dc46681c711b216a4499911f12420e1c0d2810b11a6025420988fc91a7000447b83d30aae242445c890c8827104c2e28b1291731bb42c888b88813074448a8001081223da0e8c00111ee074446988e70e8e24844a78903121a16ac46c89090b0e51ac48d490387a61c344b185871211239e000953483a300040e888f7119a23861ad858d0b6647bc20a48c787420d341f947d587ba1acc8ef4415874a1b7a209c4150826265a30bd329082a185c3ea8cac8dab231c30b46cd9f363ee42f4c4d91f4d15162b785750b8d008632590b28003000448a891b0042240c2c485e90a8a1b32010c5e9123600840008915219e52cc15186cd91ce25942ff45e980022f6448a45e59d1a3e8c2718f92804b0f8401245d786be472a2a2c2a3004114861ee9584882f3dcc7dc827f1d1d01fe4b287fc8043000448a802118021b34000891500fe00842a2895318021484a4a84170826140c2d084d10ce655ba2a2c001122a00844668c010b1a151443587b511c20ebc99c89088a8b000448a8021180201fc27485b48a43008400089151802008429044c18b5e47748fb44878d4e47da0c8c3af267100961af936280430ee449385a51376249c4a78001122a00840c88bc280430ee449385a509821d7ca78894f0002060c01285e50042121c1af85d70486156c2a287a6890f249c03f894f0002064424345d78bae17a41f08246898301fc2608926890f13a448a85b710d2435c36a8486924f01fc0128001122a175c2f486f9124e2db43b685050ab6120c2a285ab1786269a493c0010a0601fa446c3df12e1200e8e28221045e40723a6c9a51ed51c1e188839c8dab245427485b710d2435c36a85870ffa51ac4ad46d58ffa2622366c001122a16342c5807f09d2105c20994951296255c4a991770ce61a9c36646bf8ffa177e8ee91ec8a432efc46944878ffa263a078d04902bd01fe03f802501e223340008915178654ac5b681918b56) (ReplayFast.packedGroup 6 0x247437788e8929f0f941dd913a924724b408c8922929b04444a6494b932607344aa494791e60734467493d9ebe373c7b882211ecd10660f181e70831240e38a8902926f3fb488688c69267044c08a8946924f249c4998ef708be3bc2499c45508b23bca493cdb51b6611446db492191e6070c46742b187560734158491b83061cec1e3913a8e571cac1fb49158b1616ca484c183121124361bf832c92130f841dc913a92070acca6348fd89de4232278c4f109ea2a2a47bc70f14e1234eac58a35147a19f451f48cd89ea2762453c5ad09ea2c1c57f47078e0e370c79581711d951c1e3838db702d63b92383c16502c6380a066c01500160332194c3e50b524bcc9968bdf030a1cec1dd8bd70ed6101c194870690c7522c0d847db856a4eda2b2c4ab0aca14923e0c3eb0f3d1ec612093748f5b0fac00047a58dc64892067c0cf1fd91e869eb88688e4b0ee42cf837d0e4a0692293c6f10a4d1cae8f785b28e530f4c0e6835b2362434420a44d589aa136440288bd0ec11c96996865f17bd1c261d3933f07e91bee1d28b3e82f705ec3d883f28def1acc8f046e3a7ae2032000c5a90f3e00040dd46a18f8206c234fc3d312c51276377834f0939172e09b931684e700bc110805b0b964c52131c26304e60e7233cc26d07760aba32fc0a3008e000212ccbdb04b2133231ac59d0b520f1c0d2837d286e1e7c0dd80a3000104b631a918d0cca04b2182c163060918e603b91a88bdb18e41498315042d15ee0258cd5086e132e308875e84af199c05384968003000412b44c98002354223cc0012a4d11260009514884f00046924397800235f20a4c00102910cc600086a08597000437142c780021eb2162c001072d0b0e0008478851f0004a19427f80021bda13dc00124dd04b6000812c849700042f640278002009a10ec45f275d023630f805b045600bc10e931504960d2c046424b8bee3f7c3c8421d80b617dc115802f0fae1f6c8de92c503e20d5404641a9a346176c24b409380b603741914091835209ec0488093043a56d4125959d04960e3c1ca832d22c209fc162828f1aee11746a5428f851e1174ad1428f858a568213fc24b071e0e5419691611a65092e1ca92390c86092c96b8045071e48541968d330e7a1c742e8922e843b09ec0488093058e2872049c09304f60e3c1ca842704f6132c22480930352024410e827f051e5774699428f80ce0e541c382f30aea0e3cac18c7d15d62f340b18c50843b019c1ca838705e64b6c321873d0aea0e3c39d95b50df60b142f785d10c1608749518d992b0508760338575071e15ec3a292f3043a0a3c669872b19e10a3e2b7857f09920a3c6918be51aa634f4633805d18610a3e1618d1f1a722f841478c6285870b0c9498bf885871cec1618c1709b20b2c1988d908997112404981a904f6024496d864300ce1cf41c38575071e1cec1ca957b09960bd49c495b52a0a1be4305821900ea218c951857a8cbb50a42ae457b80ce32b464e8bcd195232c465c802f16a9132e13d80910126112439d86fd0aea0e3caf2874525e608746994449812606a413d809125b61124ada923888930e3c1ca842780de479c19543318e7e497a049c1a901224b6c0f18643073215fc1ca857b05260a44ada842700de523c9b58093015a0cc41254427a472024a198c0011bd2011432f40938aea0e3c43180928657229c1988214860b00bc02c808c859719fc9fb42c780ce0b2c1638cd28597019c1168227199d0b1e116822319f1024632d8090856f0d0c673427f80ce09fc6698cef0592315213fd237058e0b2c62e42138c061a62048c00100ce339413d8d2703521cfc39e838f072a026c5f4822b005e0adc683805b04fe084c1958d89065e0c1404889670fae46f47408d87084e17b431b8d830d4e57ea213c73b16ba019c672802f0bde182c90b8d7f0cfe2d6a195c73d071e0e547e9863b065a1c7213fc1a904f6026c15b8d0700ce349c6728be904560e3c1ca88d31b1209fc7e98c8b065a475a13fc27b1a4e06a404d82b71a0e019c6728be90456234c6c4827f09d2454c5b2427f8e7e458c13f42b78aea0e3c15b95e317d20adc109832b1a82117cada8d6a8657078caa28d27191605ac02c806719ca00bc11586111b0e514474042b7856e152c45d42b79a4e084c5f482b70655084eada8212856f019c1c38395056e109c9c482f52391109e0338ce51a4e0e1c1ca82f3084d0ade0338ce51a4e0e1c15b80ff084f51bc635432b97d22fac65a8173139d0c8e02d92e6863b12fc93f431b85224752181c067045208bc66742c58e7a1ceca88427b84f606a213fcd6b1b0613646ab424bab364cca109d2391ad62fa422c8d56835306a43d0420b8c5e1c6a0d4c24b035209fc18e8d170426082c6b3861d00ce33d42ba838f005e116cae485d10c6a3694162945f0a5a1c7c18f925c858b019c67a873f0e76209c41691bd110a21c410d82450d821a646ce427f8426082c6b385750af636b404d8bfd08b609fc64c85550a662d8a13fc20b1ace026c5fe845b1b5a084c13f8d17058a0bfcae242c58416359c22d806719ea00bc30e85f7058a5714388830328be487c90b4303848a190caf7845b00ce33d4017861d0bee10340ee873b0e221c24a2f8827237a4bbc0f88679058246846ce42c58e761c3c5d1427f8416359c0d4831b08b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46f4977812303e21b4c7de82c1299d027699b8faf045e3b6403a807d00f23a3c7cd8f1b08b6136c1828fa70f2211ec8de92f9013903de0228481257103760478f731db203747de92d71bc209d407b8305272a3c6c747920f063509d699b8faf1db2081c23187ab1f4e46f413a40dd811e3dcc99b8faf1db2048c3e5935901ba0b54103c44f08b63e6c9bc93671176510c78d40dd9db2048c3e892c5011e3dcc2128de1060a3f0478d84052685023e99b8faf1db2023c7b4822307fa10946f0805b01ba0034005804b1ca6105c7de81230f961f4487d92c5040e4e5413c80eb1d1d105e06e804b1ca6023c7b493371f5e088c1fe84251bc2016c9d180f7a66e3ebc76c80390f2246f443881ef048a02d48978fc081bb023c7b493371f5e088c1fe84251bc2016c66180f71ca6105c7de8611105211a423d8f9b1f4e136426d80dd2745105e02d93371f5e088c76c8123274a1f4207bc08f1ed24cdc7d7822307fa10946f0805b0bee3b6420b8fbd02461f2c8de90fb1102081c32882791f821014a6c80b50d8e3e9c2e280f6882f4cdc7d78611086e20a425f84691f4e3e6c049c093134d0ff60478f6904020b5616a8de08403113c99b8faf0446080402d845b08c63e6c7d383fd001a002c025944b1ca609d43e590fb040e09e4075841684eb07bc13a80b487fb302c05a83fd049e0a5472943fd981602d499b8faf04463b6401c820110e21f2c3e790fb1116081c13c83fd1f72105c34384670932174421943fd8c6e1ae42e98828811f56ac99b8faf011e08a41fe408f80a218540fd8cc503fa25741fd80bb016a08247de93371f5e3b6404783fd884a3782047c5f31f8226a404792c5110a19443638fa70b8a0ff24d4c16306d20c5c78d40998c3e18647b980991f71269e26d8e8e8dcf13747dc446788ce0bf2126d2db1f3509262718fb881b313649138fb8813b048c7de40938126394c02580a3181e02d4363809d1bc201ac06c844f012d0366035804b0446187c2fb865110fe4d740be8f9a813b024c72980a3181e02d436382230bee035c661802f08c6315c04e888110fe09e48de90fb10e207c4126824901b213647cd80772505024e06b8cc30dce378402d84632912024a373c06b1ec50bb696b811d8e5a3ef2003c9a71db2001c7de8bf70dae0bb416d8f8128fa027e1188de0800f00ec30c85f508161bb437386ef0e5a217c7c081df000e3dcc08e93791e36058c04f8de0934f4e4428c8fbd05ca1cb47c049a5a4963ee47c0822d1ed2010c0f680b5090212147c78fa709421cb47de9391267a0bb416d8ed928fa00ec12280fb230e1a1a4d0c00b235126662c586ef114245b24cbc3c72a6515662c184350b7215620aec00f001605724c9c0f5060e05940a3426380ce098a4c7c0672725065e2c981968d0f17c434346a588ba1a924c6c33d2335246e02091948c6b246c31a45d7839a4d5a25cc3e10bad0b161c582c484af12e412b44738d1a323218cc4730631262e0338ce89313019c676498780ce2f424c2c06719c9260e0338cf481bb016c06e43758e7644ca140c375050125fe1dd93c292fb2d0c63f4479877e11e24bdc2692a5125c60e5950092bb019c66c495b87ba43b24a9c0672369253e0338c8e92970f5c8f442c587320b124a3d38b1019250e1e38e9b0d2a032468e939118d925065d585b29273008c479492d87ce23b2490c92100462572484c73b29a123262f385e124ed1c7638e8909125a251c464492d922e1c744798909226e233a38ec909119e245c49688d5127224440e294b307be1c744a086a323bd25060f0873b077644ec64d8011003e25f435488e30546032c46e8c03049e11b446d471d922e179c2f085eb07c60f8493b88e311da1c746fb49399212233c464876b125a23541dd873b03ca079c0e0948119924fd44764909922e1cec2f385e10bd6246c49c890907c623b447186b70d522504488876b0e3a337a4a0c92d11aa246c1f188e30e76242447685ff11861f144ad88c8927323cc48b893911aa246c46481c706b6520447683e711c61af635e93f0927323cc8ba83c71236245c2f385e10bd60fac1f488e311da1adc354871d068a1c3c82694d926da0d9249ac2e906c924be1e08c88925b061439d894e92531924a4249239182225432586ca85071aa4750820305051276a3493f88047233c008802312720494494892312a617642f586f91dae07344978943125a166424e49299272233c4b88339128224a40e6892f2a1a24d2494c8cf128225c42ec85eb0df2008c008812503ce078449482fa928325c419c88cf07da250c1e9894b128125c62ec8011004617ac0f081251ad925661f493e8928324cc4da492f839a2564a14892e92530ce41de894112e224a4954897a9283250495489b092fb07940f38cbb197a0e724b8d507222925660e188d49273233c4b883d30bd6178438d81e303ce24e419c834f06660cbc097837f07d24b1c4ac8987038646c486c9492927324e44db8729128525e60e1841492730f4c4bc8939224e26a249cc1cd127125e61d293c092e325c41a288ec92e30f4c4b891b10ffa262a4b8c3d3119e0e9487c492f8e1e24ba4b7c1c71ab925ae1118bd4929b0acca604933874a48fc9ab49239266248c49a4933926625344c149678b4a26124adc1c923f5255e3b386c30b69255622e935e92a7) (ReplayFast.packedGroup 6 0x1b32003c057013a00b47c780391f5e17d4662807d220a3ee4360866112a6012472980b9094e207440f91bf1116464c9a58685048a001c0c98f9a813b00e47d78f81134a027a03ec0391f5e33146638015001601d4037807d1d1e37847cd82311f024dcc07d825b013903ee9b981f703f60b4c2e885d3235e085c121831481b3183c13480bb03f2003400582df05a64b3c8d785db04860c5410a405780ae3a647e040579f82026c6f0802d1f1e00e47d7803101fa462c60d8fa70946394c07d80b5028607fc24c93310bea015c7dc86190ca2221496284911d1e0364ae08f6881b346f40168f8f00723ebc2fa81f10de23ef43a580d8828700e41028fae80af00b47c7809b1bc200c407e918b00723ebc7d380fb016a07fc0a18f9b266217d46628cc7046e225c7478fbd00ae1cb413e86ed0de23e0476c8bb5173601443a982e51d3e314c49e41ff80723ebc0168f8f0136378401880fd2316306c24c9331237a17d432581ff1f4e128c36280fb1ca63ee405a8fc104de199444b869b1f7a183c37881f11ed107fe04d8de101fa00e47d7802d1f1e00c48c58c1b093214020a1c0391f5e00b47c7809b1bc200c407e918b1836126430e81431ee608a4100919909de07fa100c61d10fe4874a2f852d0ab9050e01c8faf005a3e3c04d8de1006203f48c58c1b0932050c7c0872d1f7a3f0410080b52bbe13fc7d342018e9611320a1c1431f7200e47d7861d0136378407e91bd0402081c9cf838c840f00e47d7802d1f1e09141348f69045e3132100c0391f5e00b47c780fd231602d436086610172394c01c8faf013637840168f8f01fa462c99885f508162d944cd822f25de3da437492431f79050e07e918b028608047474205845e11147b4420180723ebc0168f8f013637840188c1b0932136c0ffc5011f4d03f604d8de100723ebc6628cc70fae03f41188229045e3e047b98f6925b63e6c0c98fb9220a048c00a800b24ca4dcc3368314832733142718e8f052201d43ca89528257016c02c8f7326f23c6a07ec0fd1f81048e01c8faf04f20a4c2698f7280a300e40288fae81fb22043c8802d1f1e00e47d785f501fa194430e86191f3604ac7dc40fd8f2200e47d780fd1f3604ac7dc86c5024504ae0168f8f0136378401880391f5e08dc747849102473a647d340fd8f2200b47c7809b1bc200c402e808a81bb17147e040d9a31646f46038c4d0932091496e403980724aac6f0403981b23da49788fa701ba3ee401c86af105503de13782a8807300e47b98625044200b47c786010062077c20586030c0a02d47de821d09421b0c3308819103a208c3bc888b0f061a1437581f081bb00e47b980d91ed24bc47d38221005a3e3c31680fd244e02d432d85d3043a11d440c81931f35036630486af1f36182497880d91f4d0266247858f0a2a170a047d24b1f7100e69788fa700725584187808e807300e47d382930dcd024e7d3808f934e3e6a01ccf651d1d00b601693371f5d00b6047802d09023782016c02d00723fbc7d7403980723dcc04c8f9b01263e9c26d8e8f00ea0372049c47b011d023644c81248073023c0498429011a00b401c93831ed100e601c878f21f6134c13c8791237a0234114802f10e209147e084050555024e047846908f646ec7cd8fa701263da201cc08f089e00e41918f688073023401c802c811b08a4047844f005a3e040468f69024603dc729826703fe0472091c02d0f1e43ec984872d1e363ef407f853103fe433c09540f780b6113c9d140dd81ba44147dc40dd81323e6c047847b0bd10266234808f805a4e247de872d01ba3e0404d8de101323dcc047845b0499023e04c8f7303c6023c01693891f7a013c7fa882926f62d842e885d30abe166c37686f116ce11245a5409981ee026c6f0802d009e33146638ff51052174404c845b08c63e6c7d38d9b08950266016804f26f602d47fa809b1bc2016c30f808f198a331c5648123013212fc25784bb0206394c2ac81ef1f361f2c21c80ff1e35048e6f0805b0c3e00bc047802d27123ef42f98fa70d8e3a7a07bc09b1bc2023c0168017013255047d34099809e47247fa812505c212fc25d81a6811f00b404c8f8100723da411782231bc255ec7b940398c2a4e0a016d3371f5e00e47c0808f005a026611680dc805b00e47c093371f5e047404780991f3600e47c093371f5e3b6496b8de124b6116c0168b0b1ed1023e04c8f9b011e00e47c093371f5e3b64227848108f637847d38231005a1e4496291bd110a3fdc3968f6909b23ef47e08fb901ee17c405a8269225d03de32888970d8e02d204cc4690132037692d8f68813300e47c093371f5e02641768de08133023c01c8f81266e3ebc04c8f730402023204cc46925b5023e01c8f81266e3ebc76c8cc50c3a187c30c8f9b1ee63ee4234898f17de22ec92582931ed23c6c2968de11e423fdc02c816301ea0bfc6154039a66e3ebc01c80518c3a02647cd4039998a331c0478f7300723da4028861526e6263c4a981fb1f3601d412d8e8f013b17b41244039811e3dcc07b8de1266e3ebc11780dd1ca602748828fb9024600e4234847b10e5048e99b8faf01ee37841178ed9040e118c3d58fa7237a12fc09182051f7900e60478f7301ee378404e91051f724cdc7d7822f01ba394c42b80b50cc21b042fb8ed9007207744b4821b1102)) (q (ReplayFast.packedGroup 6 0x1ee405e81a50186092228ac40b08223fb4379923289ff0e3447d44f7a6821492250c4f711f5124627784e488f326842184417839a24ca1c6c4790aae0e341e98491135624ec20584110b26044c38985d6871b155c20b838d11ae247c48588d10c6a0f2c248c411081a1c34a2791b0884f2014213441788f2105c483447991ea1284225891f092211e448344c989de39d2250c38d11ad12461c688d711ea090c46844798b32102c2088ce10dda48ca233c5a90b3e171a225c557065111263538e748873528c353883c88670d6c20a4427917a46c2212c6a721f9106633e948c882f102c20886ed0b2248cc422438d8aae0e3420b893a872f16441cb44178822103438683ff0a690e362ab890b071a0ffe8bf88bf27550ff637685910a450e5e2058411081e1bb4567885c871b104420681370a6d0e261da925286eb14a42b0852a84e70c2c139426184c2253a1a0c1f9037d0cc68228e37044a4072193c4af159a4722190c68903c90c6e45a884f2b0d0c56367914f27f10c161a2834b067e2ba2176c59d0ebd0b862d4814903750b7e1d183f085ab162c3f442cb8d0255ba153c3a32a790a3e11f80ac84ff0134a58427d8786069a13ac389227d024e409884f101a435c1e9858b12ae024a126c24d04ea2acc08c8af684eb044408a8b1a849b2c5c57581131731092e305866703c90046008865e825b0044096424980221eb2000c0110001090e0088724846f0044264421d802252d210dc01108f108660088448840f0044a98420580220e5a101c01106e9080600895bc829300440a441ff80220cc20fcc011059507de008828e83cf004413f41e58022092a013c011004d078e0e4957683c3019499241d187ba43ba0c9d415032640641108e2e832708bc1118df8828707ac168412b8cfe0472091d1fb21ba432208ec4f50b16224a07ecfd91c12088480640fb8eb6168434d40dd9be240447ee82211c1903667d882231ee902e640191c51f9e08a47ff409f8e1e001a04ec35912ed025e3868006804721140e888aa803f041c2c140198cfa16541e987088023007c01188f307f6100420288db03c6004400c81e1013a235404f913b0ae215dc0c18cc91122233c5fd81c5012e4a7c488409f8bc217640f18d171306088c32a8d8c813b078c0088185227615d468b8983037608848ca8bfc8047007c19c871d07a6245c48e83a707e2203c4568023123a0e9c64088ff219e237433f809d29ad007e46d871d003e0abc04f83c31271027e38e801f013e0ab447980b90ede17842ec85eb03ce07844c18fdd058e0d0449640b98e3a007c04f82ad11e617842ec83590172088c06c86552089036638e801f055a027c47983590172088c2f085d90caa4394693913a817317842ec81e30bd6079c67c901121ca0b1a04fc1e303c206140c189211936327c10f8ca2803f245c38e809f08060ffc00f88e911b602e415188e30bce17840f181e10d6e1aa406c913b1a5a343410f8cea81b32624697821f1a1d02e648b891d0bce176434c88dd0cfe07ac030898b2275007e1ff8403122e1c7448e85e70bb2078c00881e50032007c05c869911ba19fc0308427131634ac685821f11b502e61ff8403122e179c2f0801103ca006400f82a311c61adc35480b91a5a34bc21340b991c6236c0f381e105e6245c2f385e10d521adc05c8203043e08944768def1236106205cc1e30022079400c801f1a1a343c213409f922e078c04f83b5080e23241f083e311da238c35490210406236a04fc8db11d2245c2f085d90caa192c1a99044813b164448240938b161c22047d4b323bd01f61d183450f49016e2d0875e80af1c3487591b080a30c9c190839c807b0784013823f04f64c7c10c40398946114460392f510f500b607a805f0eed001e01c8faf005a3e3c003846105a9001e0168f8f00723ebc01e8de10062023c7d380511f02001c3c8918b1836577c89e8499016a394c7e0826f0d3a1d2c08e4007807200b401e8057011e122c7d38f8f1bc200c40038faf09223a3c03b809300b63dcc31f807c80a300e402b802d007a023c2458f8f1bc200c4003812b271a00f46f0803900ae00b4047848b025601447d38f8f000e3ebc8cc86c50d8e3ee405a8fc1080a024c3c8878f237a43ec1038123054d024e016803d1f1e378401880070115023e01e8de1011e3e6c01c8faf0c3a024c04e8818812700e47d7803d1bc200b47c7803118361264049409da43a517c29680dd0ab5024e9d08fc0811f11bc02b407d80b246742a58f1a807b001c0168f8f00723ebc2fa807d016a02747d386c70942023c3288955189e21fc014803b007a394c87d8ed91ed2099c7f3891b05ca3c6c7c0930910f23dca047c0391f5e187c30c808f1ee501f602b807d01263ee402b84771f36136c92a8e8e812700b47c781ed1ed2001c01c8faf0c32024c04e8fa7189e394c74e84dd1d1d02762428056812700e47d780570d8a01f62428fa6800f001c05a809300fa3782049c09d1ee600e47d78cc5198e08c41178f8101b23da203ec007016a015c049807c813b00e404e8fae812700e47d780931ee6027611482231bc207b47b4409380723ebc6628cc7013a03649258f69045e3782003c05700723ebc0038f730452088c6f08f69008611dc242887d0125001e02b80391f5e001c7b4822f1bc2492c03ec477090a) (q (ReplayFast.packedGroup 6 0x42c23880af07c20e345118a5f27da1f8c36a45e7941600044ea81c714fa179c537815b0e3e04d41a5870f1eba17b62028f308bcf282c4ea8aa307be00040e38a7d038227c42f38a5f0bda28e415190cf14462934548864b0d31179e50589d5154600040e38a7d03922a840e089f110822a642c886ed0bce22ac86b8ba50e061abe012954b0971179eaaa85e70e851a66354867d0f1a1b2a344c0df072f1acc1cb42e18b3e0df40d2804705c10ade2cf83bf18d20df454c81210efe0adc170c3e905c2028c3cf468582b604d438f93de8cdb503c00891748ccf00040e989d48cbf035c328c6b309da3b022f8c4ed091e47e406f86b30f85149e08a85268bcf28e433e85f087f30d6c20b4093a9f222d2000c09314160fe45508001065229f42f389f10c6a0fa41f58a6f149a2a8c2ff88c5102a43244ea45e793aa024c50583f9154200041948a7d074a2a8c1ad913880032a940498a0b07f22a842f389f1048629f41d3859f13aa197c51c83c30f72069406180bd0492000452683e914de0d0c328465f93aa024c50583f91542179c4f8824314fa16a43128a4d0f82205c071809314160fe455085e713e2167c10d8a5f048629f41e98aa5126e2a622f3caa50cbe29f41d985e68cbf2a941fc8aa10cbe199c1518a4c8ccf024c50583e515461a9c2d48bdf076609e475086bb1cb2338c45e8fbb015622b4a468c810ce62a442cd85c5099d197e5528a391546445445a878913aa2d0454c45f386b654ea1fccaa30be60fe2328c6b3226918961e983a323a10c6e18d8e3c87f30fe435384f510de22548968a228c3f13b4359952c8c3313d4353952c8c2b0ed415a835f2a49180ea5987d48be3433c54845eb8cfa2f72049c093082629322f0c3b5056a2d141fe42b78e1e29ba08bd493022e521a049c09314be0adc53e834f0bc10ade15b80930be217ac15183b914be28e420294e522be288a2f5c3b914be0a8c2f58a388be3024c52f8aa515460a8c51c85ed859a288a15bc09314be0f7c4f883ab056e29f41fa880f0f6a52bc54c42b78bda2a844f88093056e2a943b582a314720eec52f85eb9446170ea6d94dc856f0a8c2f8409387be170c0c183bf01262a842cf89d5056e2a9439d948114de0f9c15a8809264e0e7451c8233047e0e3453e8b1906b60e8c406880f050e44d443190d70fc2035c351812f0eca1c0c8a0820f041a08640f382050ce60bec0f494a0871b1daca5242b793aa0f7c1c68a7d27c20e9c15b880d14de0f9c15a849b0672449c54c438d93aa0a8c51c8aa3076219fc54c85910e9222ac45690db07fa47ec53740938b86060c0498aa50e762a8c1c68a7d0bd628e440490cf14de2a445e3886910ea2c8caae45eb871a29f41ef85eb1a310e361c685f38b0e2a622f5c813109e561c54c4093954617ac53e809327c117ae1518a3902be22ac45690db07fa29bc8fd89d48b8727c42f58a39075e17b455085f3154a2a8c2e190d314f9170e1e083e30ed6170c20345f38bd617c651c9403154517b64f885ed15450e361ef942b1bd6258c1c68a6e8bdb1634a3545eb854629f41d285e7a1a62a8a2e1c35f0b8627522f0c9ad1545170ea408a6e88230eb49b883ad115a38f454c440f8716126a08bc0890dde017ca5691291d2e22d407a81170f12051c3cb92030f550ff63df88bd174a524c1c6c703025e0092044c3fd011216341c68411081e05fc72b438d871a0ff4208840f011250c445e87fd0b86073c49894291275170e04483fd038a235a287c1cd08650ae628782b88af704441aa911c8ab30f942d585c312d906fe2d581f7037d1496205865489ff0f1c2f38b2909fe259a28ac0bf018a009a205c6050c06265a1cbc23503a102261c688d107fa102c465890b0112162c2bd88d70b560f944b681bb120e052c28a88eb072e042c090852503f2211c9eb88e4872f16ac1f292f3120e145447581ff1202162c2ac40898112074c47a4089872e02244c8440b871a242c1fe88d10816247c2ec88d70bb2178448c84f50bd355949c345e191ae0724465440b923e0ff42f0810b11ea102c0e988ca8bcf013c9c4937b132d1786a0788d08817241c20584110b0e1f1cac3440d92961ffc2064525881610442c8852489ff33544cb43f387421bc427f83f28bb316ac4b683e522ea503c2e1c011037515ee208840f0302072472b45718a22052c08f92be8ab313b4205840f0b5e47d443588df106a0f0ca0384aa8a6f0fac0fc81b68a2b164428a44f78dca3a6a1c6c52d071a156a21cc70d087111961e385a50af6259c0278531086e18344cb43fd871a244a1cbd58710d621241fe438d872e0e342ae443986aa1cca206c8bf17490e5e1cb840d0b2e05fc2058411081e241c23288ca881b0e5c21c840b0822240448388cb0b26044c29288510f76103446b81c11682064448f88df09431dac323440d920e0e5c4658113031610e4205840d265a50a42a5854d029623bc387905b249e3bf2232c11309ed0e5e250846509d210e42d3890111a2241c2cd82430b8e235c3b58181072e247a250c465071a128448c44658a6e2134418838d0816103447d84650c92246229bc8d1120e10e42cf92cd0216102c208852506ea16443728069123d0ff6205841107f910e621c88f489ff20fc1ba443989fe246427984388a53012c96a4439881a103c21c45238786) (ReplayFast.packedGroup 6 0xf0c0d2827d023e0ba417880af0ec20154204873b030618ae40482ac88131a7c38785b310d620d41e991df0c42280453589cb283a37ac35680d50e0a0d6c06d813108123d8203ac29d02a2433ca9185b310ea205434f80750e1e50a41a0d4bf14a901d614e90cf017a1cec2b8952302a21a7c38183c3030650ac1a0939707d2054c4048c891056516403a827a8683548c30c8a72853b0d048678a790b1202f40a885ad2856299c3e0829c8683433c53c8589017a1cec0c181512856299c404829c83eb21dc53341218ec209f205ec1af017a433c0a894ff02424e5c2d9886b115a0c8c43490d727f216b43b8862b03ea11bc26e8fa883eb3e7427193f8824350ac533874714e902f62d6855f017a16b43b8854908ea048437e836b1379048605e8151219e53fc06b862b00ee15c43b080bd08ee11a41a081f50242014a1a0c151219e53fc06b862b0ae202f42d5854b06820ab2315c5b310d221ac86d88ad290e0c8e5048a03108a284205ec0bd035f16b42af40bd8b5a1dc405e81ae853b29ec53c8283148906be37e883c817b035c86795230f4a06bc06180bd089e16b43b883c302a214b414e81a5064615ac2b49444835f054409787c7035d0c8e0a88693029620c214ec011040a3e7478e806b00ea378c7ba862b24ae0a744178f830f320b941918f6a8f4b1e9437e85ad0ee220f60a892451f7d1e961e181a1219e548c06b815104fa15ac2b487a510621c0c2aa812f035f06bc5018747142120c62d9886922d20f7c34f8a028f4b054408f8121219e50a40fc87a490570ad419b47a5aa461a4c38787a48d271a7caaf8a448d1b1a4c34681e48f971f2c0134823a97e290240fc58b0b0e2a7a38bc7190e2e30ea40bc3d3118d1bae3758330900711fc24184cc8d2f3fe434b42d980ce0b623f4c7670d661ff45c047e39c4a1a945dd90548fc30f74aac47c7817a1f1a1a0c3eb06811f2e13d91da8f8f030c0fb47c3803a14442b34761817a1d823e0c3c3030608e41f385230ee62f4c9e586910dfd1eae1e1856b0a2209f40d280c302510e2e0388ea2838b1dcc5e9414b8b560fac87081bb029607e20a8c5ad02a20e2ca0d82a307161eac0e2815113ea48f44f186a90c9613d418a47bf85aa279a3d5c1510b5a0e2ca0d82a302a2283c4fe85ff1182225435489f90c964f3a3cbc5af2ada44b21c5c15107160a8ca7e438ba19e054432f866d071607244ec89d309f247b49f988688717433c32f858907151bce27c85890dda19f482492228d7f283c0e489d88cdb27f40e489c68cbf27440e48a068bbf4ee4434451f8d7e29d21eac3db01be19421c5c797141d0a0e27685df1d4105460c285ab28520a0c1e190cf02a20fac11c90e10376038c33681f701864b940d0827d009a15bc13b839d0a3e067a0a8c28302a216ac2ec83e50376052c4b685ad0cbe0f541c5465f87ca4bcc0758e59001a04a4ac443d58b560f940dd814b25e60614972827b1cb245ecac4856f26990e2e3b6932082a30a0c86783d503a6271c4e885890cbe50a44e583c30b5643840dc838b029605444e980ad004e50dc06192e513b606844e486f302160acc19d91668cbf0f3c867865f13a10f564e687bf01ae2914a148a6707aa433c3d547bfa852299c2d590e103720e2c53d80ad03ee50dc9728a830f5a295a056c0bd015a15b413e47ad867a25323d5ca450ca229e236dc2570d221b6a3d2d523148629cc53587978bfe13e44b24283850616b41519580850750d4a14896d01ae1e5c0e789cb1386271c14189d88f2f278c4ef89e7050627d23cac017001604a23c8c1631ddd1e3e25885028f170104aff478386b633dc2eb47818de21ce23bed141041e0b1a3bcc3eb0c690fce1a6811507e51dde15d92f68ec3030c0134009a55a0022165c58905951c863238ccc8dc3076437087208ea7175488944ab883a12aa392c6a702551c7628a917c8d9f1b3c36947138b1616d48c193c88e13192c1a987388dd708c46fe426584b609941ce46e981363792291c73d239902262cf8522805b02240164409811210222e7c0890b9d002604480088dcf02243bb46d38112217a367c0890f011b36044877c8d97035c09792288d6f0f0c1704335866a0562358d38f1fea441a333c5c51f21179e1df82e08bc31ac43b0862709c904ae1d8812a88230d544cc411d86be1782000c5e7023a156c1948a7d0cce2a8c1e2800113aa07344f8940f0c6a4d8417083eb14de1c7c49a8a4d06861c3c35484108ccf199c2ad46998e1e0d14a0546678bce04741948a7d000227540e689f121e218d2208c6bb20990ade9e686d4823b0adc3b782b714fa000408e89f1039a275208ecaa3056e29f4552841115420e9c08e85e70786167c3dc8467219e069406180bd09d22a4412491eb0d522932208c667056f179c15b824313e22a945118aa30c9627541ae8a990dda198c67042b79542047400082a3149a2a8c55286a907ba4f7454890cf13e2073c4ea411d954a047453e8a390cce2a844ea83d30bce0ec400081cd06b627c415b841114bd199e3338a7c823b28e455285e7154619fc08e824313e24454459889527f6288a08eca39154a2a8c33f83b115421a9c08e46858c964fb41a9878a8bcf282c00089d5038e07040e48a7d13e22a842f38aa50ed61a643428a6e8d331dac6198a3900d21b945eb86731082)))) (q (q (ReplayFast.packedGroup 6 0x194627c8a508c4304d41a586a08a5714ac52480090a5618843ea46298bb253fa310c58d29fe27b42ec8413140d0c6e1d8831b151d18564f6951f295a16cc30a8a5a8c3f20b436945f395564f2451e442192da035c21045cf95ae4f245844119955a2b2c08c8ac482ef0d540bb45b193ea2f1451e452b89da14aa2bdc6a714a114ae2d685030d7616dc3d0895f14a1148627c89d88a1b013c439442187ba194220fc3d924f50fde0e687828247071c09141318b122ea2032c06502610fbe276908c85d70eac2bd42d985d60b621eac1d30be50e261f08388854f072448a40f587b203d2101c1d3102d06c60478000833701ac444415187a2218a098c6290b9d03d609c890281b70f1c10140d5811e28d202fc35b0e55002602f800901aa074c4e840d580be023c004861f149101d61a183ee80130544004405f89da00261ea842101b6002415383f700be03541e880750e8e14845bb40d5965a2cc43898075164d017e5728bc91571002600486f701b5002600480db02620f440c0842107aa2b7449585890b6a25c4a96950910d221ac310870521b620d44248adf0362017c24780d50067143440240098a5a0f5421080db026217cc1e88add12562ac42c495090b6a25c4434886b10ea436c3da8815036243340cd897901ea017c4c9803301620022098c0db08420a9c1ea85f31571036e21083d51712036c5c687130b61036e21083d5054e2e2432b8b1516560f7c2c488830e0a2b6c2da886b106a212443490db036204c409991e10c421ef44c08b8b01ab162406d86ad083e12a406a8673015e265c4b386e5021614aa32bc5890b6a21ac3da8bc50b6301d45ba44218b620f542f982a707aa195c2c484131665107e210841f0d9d195e1ea86568b631bcc15383d5082616c455f423d847608f424b452187460d6cab542a78a420f5403a82a70eaa17cc56e475587aa187e3128a34854f0f5429080750c3e162415385210def0f542f942a7854e2b4a30fc52107aa16c62c4861e87df0e941f7452194f216241ea85b110d2435ca1485208de72b6c57983d50b12195e1ee86f687f70e8c91243d5a9fa0f540e994290b56271c4e589d1068a0f3c38786511d42035c45f88c503721ffc40a812f22890f561fd942907aa07245958b330b1217c61ee86b318110f565798adb07aa2aea290c7e10fd10fee5338a790b1201fa0a8c4ed14f1023e03a82a3011d036652980df142102f6a408a74811f023c03a83b702a2036440f80bd0de620c486787c107f6102e1f08b6a87f717c410b864b0c663ec206cc08f02a2191c41840bd835e207c3798831219e1f0406c86bb1f7602f442b889104d2099c24084cc817b03641af80bd0be23ea436183fa81b33dac3a6848901b10fee1348fb6817b332424283fb12ba1d32047c151017a023c2d6876d061e01d420585210eaa21e44b69437296616cc44b886921b6435c2ff88ba8a43195c2af440b8b5a1db403a81511eca4c3c4b6860508163a6ca5985208caf101495186570126213474d86130dba224a426c5032a5d02f60a8808f00ea16b4202884d017a215e93189a304d2099c448847f118e214205ec755017a120424486eb10ae09a413388c7899a1022426c65b0136498a047ca27142a21341ee86a9219e023a379ca271442270c51492a913be433c3798a1e909b289c50a8a1f0b12213245dca5123f2283a2f8d42b14e5148620488bb112e14842f88a949177283c29089fc912f2944a3589fc8ca7102c32942738c5209ca3c8ce2d1e92058c78147518f223cca34fc13514e51a2e215848a8acf1c9c855452387c2148a07cc7510d16159a05ec5032b6e10141db88970eda224418780f9090a168434a848308f64a8c12d826722ee15cc2c081d9017903e634a80790d3e49f48e980c70856439c8bb857301f1225e28184050eda1a5474d85a11122085c6598483284a4a8c16d826701261604694489385b61bfa07cc581090a03e2448c4850906498a442d4250ca92206a158b5690ff15a4975487b9ede3a9c7bc4873a2424e243af4871974a2ae200ec01d001e53240df485f8006217c7018221200d217e1158df48dd73dec375822724251bae7b3821f1ee10cc619886eb1c1a08a4808485d80062174116821f2025217681b8223200d215e7cf8f79044e3dba26bc5d109ad21467bc8dd9044a3dba3e9c1870fa51c862c5858916010fde2c58589172502b611d80ac81f3498c951830f00ce096c02885548127019c1db825b01f101d6ab483f700ea05442d689e914f62a0427a80930e422a0a426c4f90a41211e1de91168ad715ac64243f780ea52cc0a885b310ea20541fb469f82aa053434f43f787ee20fe1ac921089e316b427894c4907b1dcc418c5ad0a0610247d4482f885e18444be48238b4208623e5c3d31281024e0498ce08f83049c3498eda8f4b427436090a48f3327ac54394af14b11dc64f494af14ad1a7e3e580c1004d1a4e61789ef13a6044452e440989ea13b454a4323915a0c8a1a0d4f713990c161ad94f285e30f0c0d2427d8d1605144cb411f84fa0c1408f427d860a09f214ec155029a009a13ec35b069e2b9a08fcaed06aa2e5a05ec5550abe15e46944075a19e548c14e80bd02a216b42d98875102a01d408f83410f82208ca9187d4823f1c3c34f4075817a16b40e28075053a054486795230b4a) (ReplayFast.packedGroup 6 0x17aa2f1c59f0b4e178a2f5c58f0ed643a44ed88bd0dda17aa2f1c5c70707155c28042d78e1a44648c08e3c830306044e842478d3a3d4a0c0c181000227644e9858f0e1a276c33e86ed0e8622c43c2872f0c96270a0c0c9d113b21dac0348bd707761cec16b82a30d7606041f0860b0ce6097c4e1846d0a46091a16bc60500d22f5c30583290ed60eec283869b12fe03443e085e30cca1c6c1c183e3080e0b5c99394b7183e1a9c56846058ed630cc238818300d22f5c305876b0b3a0eec39d8d150d3625fc0528665071206044ec44c98b3a1dac2e344ab87660ec455741818e3e1a9c862870d03010e0e35d8383160a2b0cabf8ae30e1a1acc06f8e791d86554494043838d4e43143868605070619d456041818e1e2bba00cc9d1139a00644eb870113b2060426484ab07d6271a264c4ef03020f3c354830d09920fa44e544c98f3e035c760430d868a43d4462881511821fac45f87ff0e1e48941b8836f050a1b2c18644ab8ebe1e7a213c48f0d4e13220c0c9cd13a227044ec94a3117a20d41e8848f030225cc3dc80af084e00042ab87450956274a213c42713a51d7e27780d707a6537a2e4c6e50b911d56376911a8e0327444ec89cd28262712255c58f091e13ac25544278b1e109a341c6a9091e13bc34146518d661942367c3d921a91a0e06f8e748ceb13bc3674669a8520ca2302c70d15a90e0e3868ae0847f0e0c11f8d148b7b0f4c9df8d18884f1424213401993ae006430289d90cd20a8c2de46698cd227622dec76b0b7919a64e8873b0b3a0eec3b58bd70a0e01a4305869b0cca19a433a84710b7a060c1f18407292e33f496782a08ceb1f0472a460593b227341e989c32776438a1e2c3c50d2218143af45cf86d61c141b445bd8d764c4a252c64b132908ae25283530e0100664eb89d100321d5434e89db0faa08ac56b85cf0d0619d44558ab721b6435c1218ac329261ff45d2812f15e21c0c0128b030dfa16f2115c9db0eaa1a743ef8471292e27149e488b30fca02bc33e8405111209547be8ddd0456270a3efc67d01a21f0472847d5996e50b456b47c1937e02cc4e2475593a21d544ec47bd82aa00923aac7550f7a090c4e047bd93b60a8c4e389bf0766452a3aac2a313b619f42ca89c727e222f445687430dda274a388c6450c9210ea379c7610f71006600c8aff160251c4579401993b2276c00c89cc8ac343dc45543d787ae15840f146df815e1b5633f815f25361b52140c703050107d61ae81f48da713d435384c087af0f5c3888afa87df206c09c83ee8cbf22fc8bf91188c5304e438a91188c2b200488c45df86be335a2dac139026e28022d8c25b0db116968038229206d162637894d48a3f08fc38244eda50a52ec09444218fa604a2208c5ad0ab510262d680090ab50fbe38a93ac8637002400041f58e1a4bea098c70d082103c6a1b9285281d025e38f8096801304c44e8813101e200241ad808f03a607d41d18b79063650aa0fac1d30dbe203486b87fd14d5002600485ad01aa03c40e98723011e07d40c1813107de16941e391751a2a54e411f842087df074c3a38a968637161c5bf41f5826227b409880f106362382078c0d5026229e206ac3ef03ea04c4276865f01aa2a542ec8629152e102407844ed83ea04c418d41f583ea0fbe09889d083eb0fbc27685d903e913b6098800907de27b4a598615177a547c54b8a5b0e761e0a1f7c131140e0f7c0988409152a177c2db43d5854e460c0af4117a25222ac86d811683eb04c40fa80d48637073c4f641f586362a5a098c1f5114e04c40fa85ab00120fac87080d72852123c4e589d90d4e0f6473a41f589da0f542768131001207d40a59429011e0fbca1b85890da647d428f8a9e87df073c2c4871283eb102409887550b6217642c48a810b6a21a486b883b03ea0fbc9cb45b18eaa04c42c480090de6023c2c485b510d621bc3da88950b622f1434086d113bd1bce39d808f147a28c42da886910d6435c3da86f30f0621dc5174783830a4e5c0a983890536146a3aac5ad0eda3332395c07f161d1c4e03f89e68de727846138a2c8da701fc51745f3822a1bc40a1c3550752050a098c5f3026227022f9c6d30be604c404789c503ae27648ba8681015e1bca369c131011e27144ec86d313b517ce0988521026216242da886921ae13e69c389d888431c14a6942cb8e4e1d2c7d2413182621afc0e4808f13f61a0427c81d70b1247d42d78a1110d645d441a842082630b2c09843ef8d4e0fba165c5f3011e283c16589fa8be716b441e84090e2617cc43490db23f6435c00485ad0e564e1c539472ba1ae2e9438193f90d46436ca4380d7292604bc1dc9141041e08340c1873b25c24b3c2818f7902d637622f9c86b115a21a486b808f270e17ca389c86b0f6a21a486b808f270e16c2382c3e724a51aae1b58f8306a312941a887008a5721dc58f43ef81ae0fba09ec6ab0255002609e852b0012197c4e89429039e27b453585d9152e400454746f789ea01fa328c0df03a104f609e852b001219b44e38651011e195c51585d923ea294a379d387101630fa369d39902bd10860578c3e827b0024210813c8d9f08d41ed848f0d561f7a09ec6cf0a56023c4e2813d0d7d1b3e00484210a56072404786bf027a27ea356d40f0e760ee40c183e107121f4ca69413d89f204f232bc1cf13c5)) (q (ReplayFast.packedGroup 6 0x4ac24388cc825716dc43587b5115a05d40af87470c4a0644353812a82eb276c4e984ab1c79038e0fc83b50582078c39d85a112da038c3ad83b507d606149a8840681c716b42af82c103c616ac1f581bb036207e41da81f50582078c39d8783093625b42c5844f01c612640fb854b0a9a00a4215800702ea12240d885b71f0e37647c9886b00ba189c3da843b0332209c8c59221180e17bc2fe8003261e3e94173885082eb04bc245808128aa05d426682cb1f3d162e46694b30b6621ac3da84f5147a15c654e819113e905d646694b30b6621b43d784f502ea2a7408989f489cf208c34781e48937126c4b681f8893716b416081e30a0a13a423784830b6e21a441d80d709d2168439d85ab07d606140dd85470a9a123424984b109ce086435182910c810666a8b872b13860664089888083331cac0cc83af28562cf20fcc1f90582078c00085ad0012052c01485ab07d606ec24c8185119a126c3ba8fa90b5606eca8980070a963e74313840a893716b439180090b421b3c3b98fa90f1e151a0fcc2c103c600042d68009037e052c014849907d607e43ba85ab037616b4a8980070a963e74313840b1f52121e27a85ae88171414241847b089e12147d88f911bc6306c97a945e83f316ac16081e307d616b400481bb2852061439d83c10b421b3c3b9875b0dca16b43b985470f1e3ea427a8a81181a29ca0dfc3eb0ae23f940fc9475037d0f5e32f89ca87ab0ed420542a780ce0994a3341e383c60a0e296841083c700040f1801b011e104c0e486891389078e00d805f1412161c2f8807d89ea283a00dca4100be01f43368409138e27f400d83d503c606c41da8283056a0d7c243886b0936294a141c3d71485078e1da89fd138e294c2c582a703c621ac14182b506be126e5a289e287ab006c24d81b11a3a0f5408585b310d221ac86b884927562cc43aa8b2e893727f44e3948105060f8415a835f093621a4243c2a714a50f5e09b83d687ab162c2c38b9485072e1c5b983d51709006e4fe801b05050cae195851a8507271c14194b30b650a0e1ef886921b6435c8fd876529261c0c09780251485006e0c189fd0e76006c56f958710d2435c438870f05062b6200dc01b081f561c525401b93fa060c39d886921b647ec00d858717060a0e1af840f0711006e43489fd00360d7c426401b909a0f8400d41d18b0e51aa03ec07d148a28ac1d181d081ab13d4528405f81aa017c52040d3890e000202fc05f01aa10244e380d314a2000438682831495034e1da85590cae023c51589e329660ebc2d9886b0f6a034c525484da856290a02fc0d500be291206ac0d5109a207c301484d81aa017c52b83e5077210248be85a31073219496692850f2a4b623a8c75102e205ac767481f9392073c4f248179b9a38340b28dbc8e8f278451b92a9147d189655589f516822a722d7caab13ea2c7454e412b953a28dc0958a9e8ac74c744d145358a1229ea26ac4d50a6904f642788390ac616ba06ac62500be03544fa85ff1186213c27a881681ab035409e85218b5a17642ad413d81aa16b420485a1027a1b3a1b9c34b215d04f633983dd17822a0206ac0d5139a03544f4813d150650a453d900114cd04f620485a307ba00045418c6914f6042c45c40d5876a04f41b980d50ab226fa1b9c001137e1d1c4e989db13a214841b947478002168c634810b1d4222f4424881f13a61d544ed41f58ab2035209ec4090e8e04f4047800124a222fc3c289f503ea277a09ec9f513ee04f44f0415f93ea27dc0af89e0902f52cc2d745598b464b342ac81a68e8f433c15446258b1a0f743598ea11186213c8ef81cf119a16ba141c4f5002508ee11d91da80bf017c2d681d1074628ac047855a83a30f4c4e381d323e2161c525405f8506017c4e4835b0812205c3128a2d0362074474d428380be205c02f874714c90746372867480bf017c03ec08f0821017e1f6805f03a650d44e2823513a61acc141807d03a227444e580d7284607fa02fc05f0b0e20f202fc3cf00bd20f63128a3680bf47c402f83a3138920c62d086950d9d20b62d988a510d1197e38a865f103502562c68094902f074c4e447338dde1ccc44e889f10a622b4a7743db87b645ba365d2a10d95202e1c092e89003381c7be816d1dd108c61188801045a087c80c48019ff6089c7e54231a07e3f5c111900a844b20041128227046237e2112d019044a38ba400d03f1c0e08a4805476981fe493a314c6290ef61da2252d0e306b212922e5c3df0e1a172a3fdc3450e1e1fa23f7c38112191fa6a0b89788c2b035c1cb44338fde10ca07ac0f50e2a04e430a47e187ba216a3efc50726691f563ea817302d237223eace0902ce3cba3e0c35d133d1ea61af82b52a361954987862f09711d7e80184051fb11c6e1ae864b00ad0a0686b87e70f520a043b1470186924bea371c36f0ff51b3e1e0936e8d972f3c9ed84d085731bd415c469b8f62083c0f346838d1e208a158c597056119d63868cdd24a10fee37183fa8bd70f7434141c3838617aa302c0d7084d17ae1d29138881f0e4420745e3a84a473a0c0c4ef095100664eb801913a206042f185eb048650a45ef80d713b226fc4e589db09de19f41d986ce8bc727442f189d9030217ac4ed867d0b2a27044df83b327d517ae2d383830991178e4e881810bc627644e089d307be) (q (ReplayFast.packedGroup 6 0x52cc4fa81d709ea1c4ca1484e70001006e009801b00ae0ee455589db081207248be8865017e284403f823714ca000427a898d0d4e29d40a492c901ae01f202bca830037006c290801300ae0004047807f0d7e503c085900900be27fc4fd86850de2078a02fc0130d7e0bbc804405780261024867807f0d7e45d4057870d2012192c02f89ff138227ec1aa857b0e6e0ea402b889f06ee094202fc70d002607249d589c90c4e22fa00dc013286e45d4a7e8409219e02fc518801b000216ac0a581f703721854522401b8026273420480e514ae45d405f94fd150250dc4c68a6702920fa40db80d709ea1a9c03e401380fe004c00d809500be0a8c2c685b310d61ed404b8a2d0322297204ac0970cd9017e009858d0b66025443587b500bd004e04b801313c902561e98094812f025c009858d0b6621ac3da86932ac5025e00994b30b66004c4fa886d0f0a0e4202fc5590027017c009809714c629742c3861880bf034c009809714c6297452b958703ea017a069c013012e27fc53181d114b9017e43490d701a5004e0d883b900360f8c20485a3012e060c00992cd22fa21943ca92850a2a4b240dd81010aea4d3a009c5b70026017cac3812a80bf21a486b805f0b0e2a749c38a0880bf080c1d4886b0fe621a486b835506f2282450781150de2017a1bcd46b153a17cc51342038abe27ea0d8c0130b5a1dcc04b86aa827b267444e40d58546250a009c66d01aa004c00089d303ea161c4e0946b13b1004e4e985872b0e1424386882d10d2004c1bc885309a903564e689d307420d3c2c387ca80bf0b3c874401b80be035400d405f8362017a03ec13d118647da02fc41101aa01f402f85e90406204c427840e8bd303545224411938e035630180d5036317a403e40d58d0601f402f80d503621e84ac384108bd3102402f82c10bd10356160861d01a91a0e75088cd2ac917a61f285a3077220e48be45b7a19e102200dc01b13c62ef44e340d594ba520c53d407d81aa283c4fe85ff1186213c03e85b681ab104c52880d50bd119d608181288ab31dc453d44f180fe272211dc9db047615645b7439193de13c44ef4275872209d2336c0971391056603681588cbf3ae41168eac8af715ec4fd43818702554a32bd0bb07b5189e1a995188c4b0d5433a461dab0e161c37892d329a9185e1d3934481cb039404b45fd86aa1e022f8c3b50f5117962c887548ba716449b44391abb60e420fac3b903e90996033826480eb073403a4559914e006225dc3b90ab108ee39080188183030411d40f98e7603e2193c4bb064d0e461c886e08b5f061c3e14117a812045a2c5c7fd0e1e43aa2bdc1eb13f114de3c285368ac7192c2b1456580f2474a2b1c1eb280a3ffa2afd46b147914de1a995028a3f11841178e9e89f320d4424856489e31bc438444e7a9661b4c4fa441f825e0cfc159841e893719cc7e244878d6615ea208c83d14f50f5ea148000837f27943df89f680ff025c03f8587081206fc0f1c9d3039228220dfc07f29660b040f181bf082101fe03f809708120396a1a82c103c653f40ff81bf1fca005c0729423000214dc09783d7139a299c205d44d14f50f5e0e983d713a501fe03f840b076a07d4208407f8b5a156c04b840b285201fc0e789e70dee27d203fc8cd00fd10fe38787368817025c2059009141e01f4353879688471bb445095548817025c0e489d913860bbe32584f505bb1a9c18a42cb8312147a06ec2ef05b9025e20480dd077a0b040f182390b5a0b2c3b682a303621c8c04b8cc90e090b2e151883080ff01fc4e5421187ce083441541f9841e20aa06ec0dd081106be01781f082bf17442e9868281bb0abc06e841081c7025c00040dd8582078c1f183b503f22dac07184990a5a07e41088fe503060b040f183e3035e0a44145887d02be0b2c06e415f82be16dc43490d7297213e20d7c1f9035e126429682110b46060c16081e307c60ed4a3a840719964b34748821b269a10fc1468f9d09c63eea108c5ad0b1613c47d4846f090611ec2428f9d1f623e446f1861d0062102a0fcc2c103c6038c2d6876d080a16840fc8291053253843d8887d0bfa268c0af85e5084616da0fcc5ad0eda168420282c103c6038c0fc81831fca51d4a07821b021608442f2848684230f8c1da82930512084427344878ac60204945849b119a157c24384dd1cfd126e2db886910da436c86b87af0b5e512424d45af938628648fd89f88ac716bc0af856324c516be2d685b70b5e108e43490db21ae13e450c91fb138507e62d6876d0b42101416081e301c617942c5842303f217c414988790f6217f495181f30c6608622fec0bb03f6174410c45f187c60ed42d794ab024a519c1c882a103aa45640fd86ea8bcb168415a949b0bca0a4c34d45e5856a0f8c19685058a9a12e2211c00b0b5a162c95e85b710d2435c0fc842305264d9c93586330bca141424292a3009a126c1ae8616884716bc021887b08461baa2d7c85128c2498a273ccf30f62139a2afc4f50d3e283a295c8030cb513e62958b24893713e44e0448789ea43f450741f98b6e46140fc431b856a1c1403382f485cf19f425642cb929e1d320fcca131442277c0c889c28333066ca3f41758ea2205a0afc4f5144d025e296809681bb0cc498e80dc825716dc27a8a9c81c70a0c18d8001036207e407183b503ea) (ReplayFast.packedGroup 6 0x60c2cf8471043602941c48557012105e60d586e514c622f445f88490f5e1e1416483d5153a29cc0bc82cd93ea07044ec41798e1e080c42089d90216155c09a834b06ea2a2c39a846102f10b2646087eb117a22b4101876b15562a7471e943906e228f415187e114a106ae37283df040600040d5876b27562aac45e88ad1fc227d4420810b11722a720d5ca6307aa1c7c94c80010e1a06ac0ad8f5c858b104c52842b78a2e0e22150c3d11a0a2a7212ac78d0d91094e2b0911484630f3c18641f7825e07a638694110ef6451a0cec34b033906863868732833b1c3c1ec86ed06e61dfc371889c81f704dc9d580dd8ef65042059c227016607441ae81ce81670a8c0eb81d101f602cc06e801b03d606742018fdc833b0a8c0eb81d101ba006c1018255033a03ec05982a303ae074406e801b03d63f5c1f1840703ae07440f5874b1fb61bc402b40dd854602cc07d819d076a07a406e81a083d30e5439d873f1a5651b417a41a181f602cc1da8cd7033a104206ec3b501f60f8c20381d1033a11b410180fb01660f8c06e8d430712103a06ec1d108da0374144876d03a21d2cabe92ab0461067615181d703a2080c07d80b30ce60d1c0d086e50c96073c1ae819d03a61ce4121889d2716078a0cec1d10406192c1ae8057075e1b94339859302261ce444f87b5109206749ce80af049e106c7ea92f1099903ee15184050802080c0eb80fb0ce60d1c33f875d00fd03ee15181d703d203ec37281d104060ce400d81eb07520b3403f81f703a645d4a0780af02160ada0fbc1d10036080c1d481eb0dca073c08881430fe21fdc86b87e527a2094a0f4c2a3080a100407d801b03ae074410182cd0c9601fc3ac875b0b42015c0fb87df0a061bc4277909881f7080c1af840e81670a8c1f18067016610142008bf7040607440d0846d03d24f6c30793d9129e002c145828d048203ec15041e983ae074419c957900fe0ec4a3b8056834319cc0f440b3854602cc36b93db03d2068212ac2cd00fd07a60eb8203068e19fc03f83bb00b50686059801b05461b5c7f3851927b60b148258f0f05924302059c1e905460f8c0d080b30406075c03f867f0762018416781d300ae16443a488b30fca095412980af04660b64ac442cf816601fc10182a303ae07440d08bdb03d219fca4688b30fca225412a94eb015e07dc26684e90da102ce1f183b50342080c15181d10c962f6c03380b3068e057c2d0805b190e134416d84cd0ae616041ce84e90d4e0a2c18a90e103c502ce1f183b5080e068410181d10c960a8c0eb954303a60b3c98e81fb02be07dc06880b31cd50b3e0d08043009a0b161fd81ce83430ed415183e30ce64f6420382cf0546183c339916b03424f64005806703a211b4a7082a083430ed447c844503420a8c9ec860f0ce6019c0c2841f0ea6053c16283890406074c11b807f0ac2523220fc3e3076a101c33982cf859e1046101840f83a209443538923228d0a861f18753029e0b14150838924d51036a5885651345053e2e8814e88133d0481b81651dfd0dde1bb8ecd1e5a05c46e3437786ee3ba40b18e0686ef05ac0b28dba868f234c5eb81f703ae1a041014119893e0462179c39500ce0bca19dc01b046e090c0f181cf04a21032121c243067650a425d85d900120d1c0fb807f00ae075c2ca823704a20d2c2114347867612ec00483e50b5606ec2ec942904860ee43e381a70b0a08dc03f805703a20d1c10183770dda192c331874287f710141bc43918faa3dfa1bcc80106f237740b78dba86f305c40b98ed486ef080c03f867d03ed0cee121855a85ab0b540e742ef8826089a16ac35b00250b3e1e082b50e961dcc1af949883f30f9c38c81f8850712c42a34019856a0f841af8719065e083c154400980120062128c00911ed076e00481da847700244874237801229c2113c009149d080e0048aa683ef002454941f5801213ea0f1c0091419075e0048a3a83a700244f941d1801228920e7c00913ad072e11682271f99072680d8ffd043e410a036c07b00da122a0dfc5c5091506de92286931e2506c66f181631db5065e0a4912a82970d744dc41318382065a095c73d0e7e0792072c59f18d1034e94a88c0819f002454440c5818a2dc43778b4e818b1bb43788b50817f00245498a4f141a17ac55340978012293c4518a0c812b1c341ef93e2811f48c42f2407f80122aa202bc0091535006e0048a60802729fc004c0130036074c0e583ed286a27041418001001250a407289cb13920cec02b89c702960314a1b929713b6042c2e989d280af004c00d81d307da0a0c000800901ca27240e589c12852272c19d808f07f6271200dc01b0026073c4ec88cd0d4e004c0c5943503ae0f940e7858d09820004a1485ab00fe02544e5401b8036015c009809700fe207a04bc01303ae0b044df8741037e50a405f40578036015c04b80cf0812433c03f80d314c61c9451640d38812433c0fa8001135e28dc3928a9c819f13c446680cf13a5025e00986bf2012025c20481c9219e45f44fd807f015e1b544ff40978026402435f84f1012e433c8be86df1389025e3a0823a80af006c02b807f012e295a05fc1310001025e4e680970262006a04bc00128520b5453340958376107c40f407d80ee01ec964405f8872227444f90d70fe60b3c3b24057a9fa004a00dc01b0026))))) (q (q (q (ReplayFast.packedGroup 6 0x4502186c3d3065627ac9dd830c86771c34000430d874a0f4c18683f486570cec867832b14650cee1e9830d00124eec58c432ba2860c368848745019e0c343bc832a861b15743a2942907a629a43a280cf148e0c34545432b8e8a0cac32e8a6886571c3c1a28a8d29ea2a1a16dd41f00010936085884104990a6e16d829b1de6118c77a429b88c2117c77f423ba4b6555a111c12f033906ae2d481850b3a1cec99681ab0651074e3878a008293071c0e689dc822f088c0f7824f0f9e222c34340bf8676007204bc2b507c20caa00ec097029200740f182372902073a04bc0970a5a104c14d8149003a078c0e9823b082a006c08b807f017e075c1dd801b0b86074205fc413003a078c11d829b012e074c2968149082a006c08b807f0c8e0a8c05f40978826052400e80010e1a02cc13c8096882b104c14d83d48827015c16a801303a6052420a880f0f6a175c0e7429b8ee602cc00e81e308260526a48801d8536074c00e8013074a0b54a148148853700742784125876a177a00ec1cf00ae140c11b803d003a22f42ff80b2803b074c0898593109222b4670807f003a006c2c483d6803b1cec0e9859307ca06141c4835f003a1b9488d8001272e2564a85829b259500761af82b507761cec1f2818505ee526417a949d23fe049428d851d0c7a00742688b4c803b06149cb84e70039140e01e870f07b21d9445f878503a21c3c38044fb81be1f844ad87ed0e061f1432b44f58b3e441c0d2813b00d606f2265c4cb14c50b462cc82d089e3004c0e983a505aa08dc1e68251281504e609c886089cf0a6c0ec44d582ce36ea268c5d52b2d132e37786f117710b1e09582c689830704a5644a3894644f492081f4897718040f8449f82da059c767444b9b7a05846e6442394f607344f7441f885e2d0c265441993ee27bc0ce89e688230c1454b8a7929ea2a3a166c2cd0f4a1b0c36290b0881f2a34534819d150d06de37e8127036d100637e81270d26491477643fba04a40ac22a8e0286431a3c19043f3824e0dac77341639e9e38dc0b18f0a879f4a241e790470d8e41021e7d289079e1b1481f43cf8d864a221e2cebf045e3a921d7c6a700790ea623b9200872f3b9c6d88ee31dd63b743608c1687071694701437fa01e088c0e4437586fe449219cc59d07890b3e16787e30d4a249218acf171bba058c76a42db9b6636dc22e8db885a319f45b48418813b164404e42cf8fc60b3c22f84511c390b3e709845920ad0b3685e90b50d8e42a2164c59917fd0b16136869680b74dec21892d500b50a0e2b692e284071744a8e417986aa53a20a5c961022d037606e91b0807b080c01e8a0f01ea2aac54e814b0a1205e44fa83c705c229cc1f789d882f3052c101803d141e03d4555852d06522a041d281792781052e000820301ea2aac2ce873b007a283c2d4818502962a0499681ab88961daca0084c9050614020a5c03d141e0004a148a73040603d455583ed079a27640a589f50ef245d40d587c7055506ae000803d141e50a40d580f5155629cc1e689d9029627d48ba803d141e080c2d481b90146035c3bc8a5123fa121ca6480eb072e534c0358a3d26ee1f520d5c001007a283ca14917914e505e61ad89d882934f0400040f582f2298c37780f515020d3c0a48741007a283c54e86fd0b22211482888b1109627641b294d507ad05e654e89d901ea2a0442288b50f1222c43c286ed007a283c101835b0bae27d42f390af14e5052607a87410edd03d607a8a630dde27641aa803d141e090c4fa81110b3205249608a72829303d453186ef13b20d5401e8a0f048627d4a1493e7000103d654e803d141e2764101932d025e03d40ce8a7281eb00f450783b507ca080c5ef932d030a0ad41af9429000203d4372938529320bd40a480a905b103d638689d9007a283c12189f527ca0d74513403d93b205e40008137007a03d455581a186aa06820bdc511025105e6101803d01ea2aac1d686ef153a38f42ab88b1144e14dc545414b87f22a720a1c3e70ef903d601e80f515022a74099c1150de20d340e383d1074252fc86186a1101e20441f9817b0e1604cc3f9878500620b442fe86010a3d03d60a58001007a04dc10180690ed61674a00860b0dca0eec39d82c1153a03d408a8a7307c21bfc51394110dba52dc42a839d0fe6097c0a18a3c8297080c3b585a7029607040bc414b8406169c3b5814b02f327d4264940d0705052e01e8a9d0222080ca5787b70f5e155c513814b151500f60bc8a73007a52044ec4179944e298c01e817915020ff43da83e104060b141518a3d03562aac1c6857113b106ae0bc8a8114c60b141518a3d007a0ff445681aa858b05e454083e114c60d7c15a803d04060a84555811d13ea060c23889d906ba0aa465292f685430f8415a83b50e7616743b59401296e4814154417987be05e44fa8a9d07f227620bcca6313b200f41508aab0e765204539818326162024162403d807a071c4ec403d84062a040bc8069155600f453989d920022a7201eca6315020d7c0bc83b5056a0bd41ea803d117a22b4164818305990b2610180691556024c51e81aba8722a7201eca63076a0f7c8d887fd174a00045398703056a0d7c17b80250972526417a80ff02aa0a740338189007a0e220bcca8114c6080c0d58179174a1c0c3878a73004a05544ec81c113ea) (ReplayFast.packedGroup 6 0x202453144f18d7603b418089d90d4e3b12275c47708ea3792251c009219e25ca24fc4d909b63ac21fac3f5037512767bb8f790652374a245cf9f06923e1a043c08724920782231c4fd0011118607680eb00e64cb222fc00b1051117600481c7140d1046387841088b7059c7d843918faa0e446ef816b1e3111661ae865b05d6015c7024415a362078c45e810b115a210420a8e3c88af38cc84c8329210d023e089808e88ab38a484b833720f9114e097932c88a342e485686c521890cd626f95470669113e5ed9301088a1fe2225c85913c110ee08985e4881b10349514439916620dc14d408f811e38f220ece4109b2388a20ac3b307622782207c60724110ffe53d89cd0026169c000870d0b52280c09b83ff22310ff648482ae80cb198403243fb8fd2286a1f8c5950c2d0f5e0c8803c8117113c04541f5889e07d21c6c44f26310d4e2279220869b113c21d40198c9a00621a4c46100310d1e2798018868713ac00c434188be006219fc45d00310cde22d80188653116400c430d88ae0062182c45500310bfe229801885e7114400c42ef88c60062175c64f003109d61c98274812f0d7c04b42e7893e112a16ac673068d08fe11c823e859f11fc7f842a188ba128a14dc59505cd03761e980dc85030e34009421982620862128c38705e50936098953e846f0f7414040f98d2a03e211ac59f220e010444c4227831a26fa0f5cdfb043e37ba0dac2ff0e3e090c0ad813527be0bfc38f824302b604d4387834b0bd905062c784f881a700f43538009028213f400c84e903d6034c43b41418282155c01e81eb003213cc494414183d6000438a824305fe056c38f89c102823d1c40d8141117e230c8bf87c50a76136c0da41eb8012433c4e2803d03d6270c325803d0d4e090c4e089cb093a0f8433f838d13b507ae4e4803d0d4e002486789c3077207ac1a994e50ac607543af41e391721794376859106da212c88541d7932a52fa0e8c35b14f1021600c835106d6026c04241cf830606140a4c149038b280c0e089e88323192400c4177a84a468a0aec019053622bc49341318b3a004a08dc5a9002502fe2ab8012816733440ae80ca81530fac3cf8012813f0d741ac834915d902161fd8fb51bfe1164811407f860a0d0202bc0850031007624582cf0031006e20e8018802702cc009809f017e015c00d807f00460f5a00dc01d013e006c05f83e90166004c1e982d5056a0efc0c1873b191204c437280cf27c60004381939702a602a49b1833702363c7a05fc0b300260f4c0e782d5013e078caca80bf0216015c89386a100fe04bc0bb83e705dd05de059801307a60b5400d809f02621b9417489b327c504c600e80b3038902fe05982d5002600740f1959507a2503c02b912700fd02ce04f83e100360d7c00e83bf080e0ad40c180b30eda56dc97b9174816702fc059409f80ae027c03f82372002073a04fc237013e073c009834307b20074387877317a61b949f1409f846e00f400e824303c609445d288bf0f0a1c040e8401b807a027c009801b039e0d341d083d307e2027c4ba801281eb1b94067c70d27c502fe0eb8235003a090c32881e2813f00f400d8057039e0d5404f807f075a51dc0e8409f803602fc02b86f1039e045400e824303c6027c0eb80cf27e222fc3c2870903a1033e00e822704721ab204fc68503a1017e1aa870d00bd006620a80cf01ea27ac00c874503562a341d9809f00024cb409782d7150d027e06780190e8a0f942d59583025e50a40d5840f139d0066067809f003205dc07a87988033281412689cf07be033c03486f517ae1dac0bb80f513d62a1c08981910262172c3108a690542191c190801916f50a8606780f528e60a8c1508a1c849b281407a89eb049a0bac08e8a6885d703d44f5824d076652043fe93d515ed09360bb80f513d62bf45d7933903220dc45be82a3172234845da40a580ce012413380cb031202941c44177819e09340bb81ab140905de0bb8a590f66435c3da8ba507fa428a126c24d139e05dc3da80f513d60bac9548b3709e22e62175c24d139e05dc3da8b9d09e22cea126c0cf013f4cb42ae94290a9a027c5344177849a1edc3c287f50f5e033c07a89eb061a05dc03486e50a060ca45348ba108720cfc17592a715f1140e06787b70f5e0934186817700d21b943c287b321ae19a421c850327562be2281c24d019e1edc3d7830d02ee1e1403486e50cd210e43d990d721b622349c38bb088732af421c8b3882ef033c07a89eb15fa2ecc0bb812f026e4cb459d424d8f7622dc3d990d7019e03d44f5824d0ed644a45da90f714d250a49c38b3a849b0b0407a8127019e093476d430d8f7622dc07a912913d503d64e7850301ea1054121874505b61054067830d0b4e104c54640f58a060c348678a33150e50e445590d727f21a9c07a4503882a090c50244138ed6503426443f5825e0682186c30d15150d161ae9476861b033c209830d068a140c1fa837b14b1140e459883711560c3420a8471015e104c28185950959140e86b841504864e1c59a4345861a10541a2800904861d142098a05150e3fac278d48107fa29a2186c30d15190fd61a287430dda2e9a186c30d07ea1dac53b44e785963b7a209c3f508261dac20ac30d14ed104e546867d15090fd62cf93ee868b16442ca8ba6861b0c34545432ba35e)) (q (ReplayFast.packedGroup 6 0x57ea1b829d078e060c1f382b50436057c993855a8403047451883d306b6004c1008a3f007a28dc20b89e1078e1de41708a2b046228ba100c11d14620f4c1ad81d7a24e28da0c7c35b03ae0644099411d802604e400085a7031e047451f8bd7040211c442094370502132476f86b48403004c09c8001023a28fc4e281ab13f627840e081ff80261dac2d384c90aae4bc428c803c823b04e40008a37040627ec1008a2f03fe2784111811d03822712111c9e1146e080c4fd8a2d098227120ffc139000228dc10189fb040228bc1ef85910dda088c45590d70eca1c0c458878503fe28b451b8013138a17f42ab82eb142507fe0da87bd03fd088e7f0916d13c228b40da835f03fe05543ed82a88407004ca14932d145e088c4e2418f946e0f84517803d031e28fc100d0011389063e1f289fb07c628ac9f888bf0f0a0f84517801300d21b941b989c4827304e45188a370a12063c009876b147e10541b683df05ae114c4fd418f840228b41ea8a2f07de271209cc139145a080c51793b311861f140c789fb2a9a27120c7c0130bce063a101c9c5289a28da09cc9c5040628fc1d08013031e08dc09c8a2f078e0b844b789fa846f1ffc45f93b284071bbc1008a31069e0f4c0674201938a0d541008013040628fc0d5809513f5080e1008013075a0d5402f93e70895080600986e50dde01a451f418f93c21ca44e2418781be292209fc1490011033603b801c814b0dfc7ed4097876a004c1af82b5014a025c2ab8200812f004c0528557014a004c1ea876b0cb6025c101854b0a92009204bc01307aa196c04880a5285206d404b803d0ed60ad41f0835f076a0a8c0c88187095604fc1ce8ff904ca097c6a180cd0dca063c2829306831f08cc01e8fe324be063c835905709c63ad20c7c18f1cda39842718e48831f129c4f68a97149205fc7f0818f0d5208dc4554187861e1442052c0a505ee0d7c1da801307aa1dac15a83e1030e0024a828d9329f6113415e802506f2366415182d4830f0d7c1da8cd704a20ad4021947d0b62024c644818702b221e428d420380261a7446980cc827f355469f830505e62f9c09f8d6884033b84aab40cd8b8a1682052c01307aa170400983d5019a17c415183b5036a0d7c1f082b50ed6025c052803d0d76121c10081850afa15dc2c08d8101da310c3258a1501be27e2100c3d5056a0f841af83b5073a099411e8d430b760d8c2c140cd876a06d41af83e1056a004c1ea876b012e029434e88d300c20e741008d3b09a20332100c2b5076a0f841ce835f040217442688025065e1e9c6cc4201856a0ed41f0839d07aa1dac1af9191019b1e9c15440a580020e6c39e839900ce0bd4052869d11a61c3405a84d10df1029613b860b0589025e15a83e106be0ed406680d12986529c052802704f60a8c939812505ea029c1c485f1012e3fe4298856f0aea024448d81bf061e12e42a984d1040106d600980090486167c0c183b5075e0c6c11f83e30502080c0da8a091422400450041b58026167c18d823f03060ed41d783e30502080c01e8471015e4e1c45e8835036a29ac14d8a74836b004c01e9387117e1e14004834b0e1e0b240da431b875e0c6c0098471015e090c1b88a07142227f41ee8767117a00f441a829a86e30f7c1b88a4b151e037c2134371875e0c6c0098471015e16dc1af83e1056a00f49fc88bd106a22b42e1829b1c7a29241b884fa8b87170c54b45b7875e0c6c1218009007a16dc8008a971422170e2f58a528b6f29ac50085eb14850c6e009800908e2210412182810ed64e041f08c330d76525c7dd904f234a05a47ab420387c60d7c15a870506360a8c101932725ba234caf0458da9461a9c8a845858b0a16322d9c5ab04860aba2d6c5c5002516ae009824301120ab2213c4270079169666a801c8b47166c3a745a18b42168c84182f32129168e19f82ff20f516868349059061a41822ccd0770b2742441828e408abf157c71444a18942419a2c6c58d20c1157e2af90628a87150c95a458da0f60c1471345899bb20c147c945879e863e840b38e268b0b161417983291c29161682c83411c3d12ae2e284aa8af73aec7d181ad1e8915c62b18e0d207a0ca41779035104241122b6cdb9061a36d22b2c56d0aca0d0419f8e048adb40947018349206d15966ff82ef204d158e7069029068240f22b0c01b20bd157e182834120f9156e38b82108ab342a472090b50652559c848453b8a760bcc1948e188a77388c1a0905c8a6f42541a08e2e8a430cfc1a48e268a3f1c348d88b8f0e5d147671f908f060a41d226ac3371bb10c56a4e91c682c30c5426a816d02c2371a26ac4d51d9914660c88fb08917122c6ec45118a363f4c25c44ab895614447c482f31f29144619f830d1f09140e2cf801289573e4c7c382ff1f3d1286716830521010b262ab81910e6d04b601e8013094213e499680d3025a19fc12284ab0d4e270416489be825b00f4009800109f24cb4353870d13b601a43b58bd70a0604b401290c5284a46aa096c3bb00261dac03480090b3604b495793fd1385140e38f920d1eb9128600984f9265a034c00489c5094200044e089bf13b645344e944f9800200f409784f383d2274a278c23907ce2024210414b8012433c32384f10546128c6648ccb02962734a3889da82972b0c5848af5156e24fc3fd814b15e2) (q (ReplayFast.packedGroup 6 0x4c0400942ed89ea004a0d5c1ab00250b869e3801285a3179c00942838506004a072c0e500250b2e35880128593132400942318462004a162c77900250af6333801285730b8400942b388ce004a14ec2ed00250a5e31a80128493092400942818a8a004a13fc841002509f6996801280d301a4009427bab1a004a13acbdf002509965eb801284a30df4009424188e2004a11ec97f002508de91480128447441c00941bd837a004a10cd29d002508468cb80128407169c00942018b76004a0ffc5b9002507e63b5801283cf13f400941d78b8e004a0e8c5c1002506fe2df8012834f166c00941a5874a44d20cfc0130b3618b499790cb0d71047e08f819f1c560cfc71a419f86920d0484d411fa0de385c177906481e30c3419b8e2a8023004407880910026171424284fd0012049c5fe8c7b02da332a078c013002217140488557090a120c27e800901e20f5438f811f06762fe208fc0010e1a001c0b6816718ee0c5464940f1801215d41c78ccb17fa04fc0b9816d03764bcc69a8c7b238e0ba4af7831f1b590046009856f034a069c0488463002617141c7873b19960244242848317fa059c0b98c991a6a00447f495ef0f3e4d546d640db8cea160a044c0130b3e0f0c0d280130112036c1e1823901e20f9c3e986f281e3022406d83c3005e060c93585dd033e46ba044c013054602241e18183072a0e3c07840db8f2a036a078c36b047224241ce876f01860d4469a40c38ede052a042d22d002500be00980c305460d9408f802f0b8a021437e924520a100be04282a3005e036c3ca81bf04fe03c20dfc013078608e42cf894921ca069c3e9876081e3004c04480c3005e196c2ab815b0546000408f8361078603c406480090e3e0762078c23904ee4cd431781d9029500be00982a30186047c1b080f1010a0f0c11c824504f200bc033826904ce55cc3ca8edf009a00f401383cf052e1f4a017c6fd1bca03147ed8e0b2086403c0178c2909a503c600983c30b3e1e2c0d240db80260f0c9164085810a52aca69408581aa075c042855d08ca036c0f3852481b7004c1e1859f030600740df85b925fe4f2c36d81a6810b004c0eb80c305460d9408f80d500120f0c2d3855704fa1194042865b0b8a07443d580f101b615520ebc1d703cf50949b041d98e1a16d479841d78026075c2ab919d002e534a0ebc0c305460d9408f80d508ca076432981d683b311941b2811f0c62075e280856483a3004c2cf81d10b8a0694286856483a3004ca1292fe8187004c1e1859f018606920e5c34301e907264c3896b17d1030e00981c901861ee20e4d28505460dac0c183e707860cb41ca84f083430ed417d41959b9a378c0b48e0c831f1f7413a418780ee46b20bdc047025213b4942810302020cb4aed81d90b0646bc97b866f032902ae05580a3232d029605281cb039105e62a4801c828727e41fd89de826714ec2504111807a038607a80b1876632044598895106e22ac41d90d70cfa165c0bf848f270e13bc35382d1228e178475088fd0952201c36484e501620bfc297806301c21e8c1a640f581ea296c0888a79036a27b40998a97028629ac3fe88bd115a3384547414381ea296c088809714f104ce07a8a5b022229e4009876b02660f54535413381ea296c0888a79031e281c0da89ed0e1e2e9446187c5001207048fd4111828604cc4f6818f140e0e94088943f101e1ed454793390011050e1ac8a1e826703d452d8009030604440c78a0706b652045358133152e1cec0a1880d287e0e8c51a8809007a1af4524414381ea296c004835b02662a5c39d818f140e0444a408a6b056a507c00083bf0306436c86b9493290e4ec49fc812f01ae1c0c35182b902f20b2c3828211048207e40a1820503ce45c410c4179831e281c08890db030e521a099c111031e281c1e89127151d04460c7845c81eb063c07a8a7908ba2a3c07a800914f20d3c1d0818f140e44d4353813281eb03d40c78a07001205ec4f6811103422a5c1ef81ff02f200020d0c18f0982281a0bdc013031e281c00483df01ea0d54420810b29d2000401e81ff152e0eb40e840f58026063c5038009038227b40c1859f08e2210402380f50b4e0b040bd81a1152e0eb401e81d1943e0d1454741a18e762f5c264858304de478a07ac18f140e004c00483df06aa000409b81a1152e03d4034418f83ae29aca14800103a2296c0048013031e29e4996812f0356068454b41d783a2296c004833d0566063c53c824313da044400981ab29522a5a0e8c18f14f2004c04b8a6b001206ac54b932d025e0674547418f8012063c1f483eb14d60804524418f831e2a5c0eb8001002618d439489ec831f075c00081d114b6004c2d48009031e29ac1f483f483af074452d942914d6075c54b818f0011075ea148a6b002608045248779001227b40e6820283a300241f6801303a227b42f381d7082229aa0ebc01303a227b42f38a6b0ef2075c52441d187da07441e98417151d080e21980088403004c0ebc2310079063e3d68a8e82bf271408e8a3106b604e4000801302be071c0e689fb13c250a4517870f146e53d451f8779007a08c4515415f823a28c41e9835b02be075c51f415f840227eca408a2f023a28c41ad803d0d7a28ac1e98139000228dc20b89e1078e28dc009859d0e76503c2738d150aae057c51686f1031d) (ReplayFast.packedGroup 6 0xbbc79c404b8096013c1114119824e493c1da91a68103020479f411587ca056a089c15b0b6a0cec078c4871ea9039632d847f0cb6079c072865b03ce09bc0a340e58506084204ec163013a40ac177902c813b0cdc194903680b737141868dc2803f098c02d855d040605540a68113013a140c04882cb003e088a04ec09d04c637a42ae854b00b605540a6811301e2054c92d80e5022a049408c4115a4560632072c54b02aa053408980f102a6496c34982eb024a05246ed409d84c637a42ae854b00b605540a6811301e2054c92d812f01ca015c4e083df013a1a4c4df8125029227341ac8150813b274c27f827f13b602744e641139fea1da4723804f040a145409040e58216270c5108113022a277c0728a1681e30c440788ef906523bfa00fc04b096e20a43c985d5003d04869bd834c823f048408f40f186220bcc1778ef6818b03c484d8e350652422203cca9f022627da02dc2631bd215742a5816f0aba152c101805b04c6496c0e8807925aa0b8c44d876905f203141318de924b60b24120816d0ed20be203cc1d10aba152c04882631bd24af40c2854705c616cc027820300f20314164816d8dfa49141eb8456818b1a4c1a74079830a013c92d952105f21b6421684b5108e0314015807f02c6127403c82a5072e02a40b682910dd2270a062c2c907ca0ed414f4079855e0aa414c827480b7098c0be804b271e14a425b88290baa041c048805b00f2131408d815a80f306140ad405b9052496c2a38393070a30143c9805b05f601e41b386e9018a0f5c6c24263a3ce567400e421d93f207044ef41f186ba48420c9c329066e3d020c6cdd902e3376c1868dd682c30dac0b0416f82e2098c0b783291c6d05c684e9081066e38b20b7c30d04c5058e7018e01061a38120b0c22b0ae1051e43f81a703ad047e701811f1bb104860908ee502e63b4a090c16d02e23de2030c429043100ae0308103005616148f2804b009e04841a382231cca3c040b08fa0824300ac03085850206387c713840f09b238e2081c0610056040c70f8e27061a38ba081c10305de0ca48414103a12a0cdc83d40618056040c0a3816302420024030803502de04840c684bf252e00f40c98337044e39aa0c9c191210500d60df81ff006904860c681bf03fe01840b6816f006b3fd425f84af006a04820c6cf97066e3eaa0b7cf05066e3bea0a3c02b028e05ba0bbc9cd04ca276a0a3c47d1fde088c2d68103028e3edc7878161831a491a0a3c47d0b5a39da081c5ad1c7d00d60278103113254da015c02b0cb600d42d68e3f069216b485840358cb600ac29085368057058401a8177028e4b6c10e83550056496c0c9402ba5b64064030959d17c63d2c05a830b03c21f5c3ec91bd255a0d9429682030a7a4d24262925b1e0a39ac7fd8bf3005617bc2e881f123460b043ca435581e6087601a90690c620bf475b937f1e6a08dc7c5835502ad058601a821d20d24dfc0b0421d8862002c8d185d1085d05de6bf8d450c0e08720b0c3550011051e01a8e151c5e03ce303845f236500d60798e1506ca152c01a8ff502c2002201ac36524b637b42fb854b1b8e152405a853d04062fb43218061098a36bc96d80351bf2064c0f087d7237a07c416087271c764be40bb40f386c20d9407982ef00c2152c0a383630b0d051e7fa816081e70bbc030800906c60d9429685490a96496c05a8f430006556c96d80590bee08bc80a830b03c21f5c3ec91bd255a07c49a4814705823c0407991c886cb46a495a85d108bd0d8e0df81ff095e048429e91a9256a005c289436185de41842d6907482c7058c8348e15066e41620b1c16306920bfc70f43559e6a3e2c0b38e14869f0dac11583f31dca0c3477143118ada36da14ac09b052a0c44078c0f11c420bbc83f43118b5a424c2d683371c890a56844809b1c6a0c14194906f213606fc003816702da3d347848769009e03fc14a8898835312c40d442f3866e0c346db4263a1160bbc7114151874a05420e7c36b10560da20bec1a7271d05be2d6851c82c7420c1828e2e82bb16b407cc0f9211641741a48e2281f303e417f83371c3104862c18011870e004207cce37060a41c2040cf3705e63d2200ac0810f220bbc0b1400f802a56740078015242a44842d680d0801f00542d6800f03f2135c32d954901f1003e00a959d0b5a003c0e5809b0b122d0c7c3400f813600542d6800f0aa25674068c65b0039003e04d8009001600540e885ad0cb603440078b43003a15942a5816f02b90346a0782f10d39003e00481cf029203440078b4300a5003e005800f23760074aa4854b287a141c18883e904c5034613780d0823f05bc6db40158cb600542d680f981362d0c00e401597c616b400a800108f24804ab3870d023d005604881d1040201dc0e585ad1686002407c801500e2196c2459419086a060ca4e920a81f32d0c29e81cb040207442d680912366468c2ed84d70a0e16bc0fc8121029232bc2458dd101f101de0c28237037601dc31c83eb0b9a10d20a4c14912e50116022807102f9032e1fe876e814f032c06880a706290d1e1a3803c8313069c0c49130815700f427780f4802702ac009434d8b46004a19cc33900250d168c7801286871d5c009433d889e004a197c46100250cb635b8012863f104c00940d381a6004a11ac23500250c6e3fc8012862b)))) (q (q (ReplayFast.packedGroup 6 0x69c0c281830b0211b40a486731796133c1338b10805f0ab41f382b5104a4cdc0364029800a00a415682af005a00bc99b85171bca01b440492c2805f00a415682af005a001401581e7003a027c4738809005e08ac1528400805b0f9c0f382930522083c106847301821a340f280610852031c04f8315004e15fc3bb402980fe0ab41578029000a0a4c01681d51bc900b60158005052600b40f380bf05320114134933722aa00f41c182250676136c3638ebc805b3804802822104523f449d4902c80530abc03f81e7000a00ac0148e01205640c401e86c50d8640b4817826903e63f441109004805301fc0f380292076127c03f82af055a079c002829101fa0114134933700cd00a615782ad00fe00140f384d9040a0a441c1885f266e0112002c02901361204002807b034e075c141887f01ee0842014c03d0052080400292ab00f6069c156812d00961aec24387c0805302fc04d4005813602fc00280a90136122403d819b013621f4215831b0afe01ac9b281991d5e0a2c14c8291000a0fac2d9818500fa00ac10b861b050600a432091cb04960c8492280a480530c94995839d05f2100c136867907910016a2b94ab02b201f404d807b0932122424080a7025a02ec037887905263abc4449365005200140ee933b0072197c204822d1dca39747959025014200b440c947a807304b40158001019200e401e864b09b613748424039807208b473e81651d0900e67598ea91d0600e475540c9819208b47258e5b0a66397a064ce711c9a14cc73040bb814e0a8c03d809b091252ac0ac807d0056032412c885d01760ccc94787ef031d02ee096871f06ba3a5400084db0175032609694ab02b25154000827f0f16146c38f833b0b6a07647938263043e3c8a053c09b0902122403e80a7007e21e415780450192052437540bb8e1a40ca053c09b090201ec18d828300f6026c240831b0afe13340f6809f091201f4a558235055e22a40a494210d1a09b437582f9041e0afc8d7407da956026c03d81a70912120405f809f00fa0a8c1f1804b080a15cc2ba811b04220564444945500de09fc01e878b269a146c146871f0676114203ec07b0136120404f836906d601f4157409f8b02039c18a407d84720ad41f3911101960a0203dc1e70135019600990de8093136c79e402b805611a401580650092079c108921b0ae615fc03d863f03ce069c275804b06d20dac31582ae80f700ac03282110ae6086402481e7034e1a340e884eb00960aba032c07b00ca0aba03dc07b00e2222203dc02b00f6012405f90ff1bca101405f90ff017101ee23a802a80cb00ac23a802b08ee0194024802b03ce069c05f90ff04de21fc0368de5156a012c12e826b0b9e0ab2036c1c9060626141108d0680930124032c46900550126015807b00ca01f42e8843d088201240f3806d008a2fdc157806928c90086243870d004101269c181e704320c542b58049058612540fe81fb004e0b4c1308109062e04541b4407d8056079c03d806500da07943078219017e4674138804529da0b94042954680db069c036407b83ce069c318846b0c120794036c4932196111418d4067807a027c1e7406580ca00ac2348045055d01960158469017e079c022833d092615cca76812d21fe0b2400094650432321c02485d109a2029c8ce84b9048601b419d85b504c501161348267043100ae178804500ca00ac05d826927b6002c15483b523460f8c0a781f9080d00ae32d92db05e23f2403280450056099422c803d13b60cc433f85ad12f60472032c04505e23f2432d840500ce002c03d807d00ca45640c481fa80cb157402282f11f92196c033800b017600ac104807d00f6101496d844317c603a42f78189055209e401e801921723d3c80e90b500ca42da0c4d0cf029652740e740e983ca11cc0fd4067880a3f2403381a7093246a48d182030ba24e0c643959d0a7a01dc0c480e907da073c01e80191d7e39cc78581db1f61073e02b82e71bc50116178865b008a4b6c7e481cf17c65674199807f0aca16b419841cfab3a0da496d8be3039d0bc632d92db17c6567417886e906d2073e0e782ac85e3196c2ae820325b6069c04d86e900964b6c2d680b8839f0f9c0e7404590420112025c40503ad011602292db00960bc455a836285e34c34025d25b25b6011404881a71bca012c202801f17c608041b482f1127a01dc40584b704a20522025c1a700950bc6022855d24b62ad421a42ed817e0272175c7dd000d06be2fb81ae846f378c7d883371f39085e08d8622816b1a7446980b4842b196c1878217042a1744a12800b00d220a411b42e38dfa069c17085790d9608dc25f91c3005649141eb8ffd1cde093c08e42378dfa491411b42e183fe16b437e92450022069c11b84af0b062fec6c283371ac108de1eb908720da0c1471941bd8baa51e2025c2e10ab900d62818183006a012c04282f103460c740de404185da010446c935b046d086e10d8088854b0ce44428e9a853f136c74342639e623d343968f590c26321a102c4d909c63ab20e8c0bf21fd037e06f8a1482e316542c78a9e8047280c0118a08824307440b8832905de3e5202dc12100b507467c984d51f3d064e70c82ef20e1063609387950b664a320becc050069058e7a4833f1e9d054608d8944828f042c042405b80b63702090c1931e76) (ReplayFast.packedGroup 6 0x3cfc19b807b1b99003601d8f490072079c24c8c97193200d418c807125b60e2c9008f5702763ca4006804304f6393c79281a9022e3d4a01cc03b1e92010401f8f4f192e32640ff81bf090a002478e8dcd05ce05cc79980391e4a0b940268edf01b6125ca0c866b028a3d4c1a18f571eb61b0426540398092002401d8f491e3a010424282e71b9a00e479b803f1e9e08bc0278edf008a31341228d011c9e45d40f78246808b00ec7a48041090a373401f8f4f045e11bc79f805d00723cdc0188044809f010401d8f49090a373401f8f4f045e02fc00080091e3a05cc79982e700723cdc64a82c105d206bc7ad87d10e4e46fc998809928f50126004803b1e923c7402084851b9a05cc799846f1e7e017401c8f3700620b9c01f8f4f024e0b041728f25045e06bc022c7cd0115010601d85011e9100fe01d8f490906140201dc03b1e6e00fc0208607008a3cfc194922f1b990116020803f007603cc79b4041807e00ec79b8f4f05de0c346e68f3f25ae020c7ad87271eb900fe01d80391e6d00ee01f803b083613a41a080811cf6373201fc03b08ea3cfc26c8f570156106c27484db1d120a640cf403b8156010401f803a808313a40b180bf09323d3c20d8e4f099a0c6c01b913d0542125440c881d0d8a1e747ab88871e52077c0208055008a3a2405080b70dce01240c5949d1d9d0126086810f13a5011603580cc80834c0c79f84db1d263a2201fcf4f0d8a3d5c3638f5309d2058c13780bf007e551c9818e8b1e7e136c744403f89d2058c20d84e905663d3c3638f530d8a3d5c33292711d12136c92c8f3e807713a40b1841b008200ec0229275056649c201dc0411e9e17d42748163083612640fa884323160d4c01d8ecf09d200fc022ce8909b611dc79f403f807e01ac0519271049203aa020c4e902c63d3c6e680ab00621264903924103e900e605f84811e3a00e44e9800103d200f201cc47f1e9e11a479f847b1e9237341738173009e3ccc01c81a70852136c0eb8e89023601042d2923b011901067a490731ea61b1c60b8f2505ca03ba01cd1bb086e3c943068c170d8e3d4a01acdcd192e11bc1a48f37006a0d8c00482e71e3900d6237817d06923cda017c54f233d00ae90a88d9007e088a014c0190595009e32d80f88043080c28180410122008401382b3007a00d407c87c90d4e1662013c2430122080c2818021008216b43b784ff01a100862a58076803b279c0888a748033060c25f825104460efc19340138e1a0b5c0f181650efd0016002802b0026006400e81e702b900660098005034e00840f384bf095e12f40ff817d261a00442ae929700320abc6368375070a0ef42a3836b037605249514019804212f4132951107da079c0be84bf0aba0014008930d0b5a12bc009802b034e126401383b5005209dc0d083930a8e073c01e8019017208dc7398f0b1c6e4e7c0ed83c480535444a874027804e008425e826503ce4c34009800500560d9c37482e305460852013c021097a09940f3817d0aba001498685ad002600aca14812505c60b840a58541039d00860098005005200bc010803900da2f6c961825b06be0ada010c02d017e4cec014802f07c200b42148005002600ac345802105220a24107820d0526081c09584930ce24dd42708389098e0904147802705760b1c20181b6804300b405f80010d76004c010803c805f00a401680bf025a1c7c017804505461aec9ff800104ea044a022c02f005200b405f871f025a00ac154829104ea056c00085b50e1a3a1c0248f46805f00a401680bf0e3e0014009802b005e0a8c5ed80399bca101405c402f85521aec2398641040d00a6014802d8aba080c92d8013000a00ac0d3802d1bca2ad40258369005e0daa016c01f00b6157410181a7005a012c1768039024237cc0b480c5060e272a01cc2ed00b605bc0fc812102d2496c0698039024a05b201cd25b27120462016c091005a0ab4157820f041a0a4c23981e5085a18443c98e9b10121dbc0b0402d80fe0da404e40138cb600a432d80bf0416196c0f39337034e01842f1806900261014025887f01ca518a009c65b017e01840f39337013e04b400281a700ce0f840098333070207cc295887f02f60ddc32d81e70e0e07541c886c30079004e03080670026178c034865b017e011400284df00724cd40f9814f054600b4072403980c2019c009865b017e137c942827f03ce4cdc04f8045000a14ac18a83350afe0a8c12e83b701ca0144016c40d090e00e2009c65b03ce4cdc04f80bf025a011400281a7023616cc13e8275024e041c7b28013032e047c47380530b06095cabe802d0079019e03085e300d2196c0f39337013e02fc0d38067023616cc13e827507ca3344082832f03ae0a8c20180b3264e084c295406780d204b40ad8001067649142da8f5880c3075432d80bf025a079c022802b034e17c4000833b00de012c030806680df00040f3811b00cf056c2da8f3d1eaa13647a34061876a09f413a8073238101160028609266e196c32a80bf1a120114014852b03f634dc0a7812d00d207e40d584df17ee05d2016c1e70056001400e80bf034e19cc361887f03ae00b40148039800a04b40ea840501fa05cc0f5402d83ce00140d389a3009600a6014836906d60ad40f38005055a0abc1f3802d00722094017857f063609bc18a4039800a)) (q (ReplayFast.packedGroup 6 0x278c424843a800b06f42f88005248a285c3128a14804b157400fc03d017e064402880d3006a07e42d6801f00490146017803d017e0644a1481a7006a16b4025809b007a064422c834705ba27e2012c0bf0cb6026c02083b5056a0d7c012823b02f101063498040803f16b405f865b003d010692286fd024e3c1a01ac0bf07aa000c0a681550e3a049c349865b1e150066001812f0849001e01e803500a200f402b800d017e0644020800303f20164003870f003228044e590cf00a6057a02cc03d0cb61a9c8b28fac808304bc02c870f0081016601e84251401015e13e81ab0486038c00c80418a9a001a00cc0190e1e111c53a92a9139500d601a804104fa04bc01e805913961a9c02d81910cb6026c50c800500ae4574718405b807a02fc00081e914d9016613e803d00b202fc00084f90676206ca2688bf0f0a1c04510405984ea09f40c2805909f20c2438f833b0cb60a5202cc09107b2035c0d3803d00b212342a34059868e112202ac059007901065338041007a21dc45f878514ce016c01e4041817e27342058000806b00d4020805514cd016e03f8059832210fa02aca45007a280c9f888c30f8a0f6c09a89cc808300bc00680bf01da1aec243804100aa0b241a38ebb0602036402c857b140240045044059a57a567490a8455260a157a02ac5ad095e000c83b8ff3257a48542c94041801a02fc04881a7008216b40018da30a8d0106017800d017e02440d380410b06151c29f83470af6074c8534041868e35c201ac035219e0a8c0a44035807a00d40a486a7001a057c05f804107be4fe4460889500aa06441a386c90ce619fc0bb81c113ed015601782c904ca13a424d4041807a27044ee8a0104a60f641a5870f142201049f14035805e00f40af80351406280418f800d10ee1a9c50880bf118219fc1a381910bf100d6017803d006a0c7c028c9cd14ce29eca268051000202fc0c84035805e069c01a81e7017e075c006876e806b057c01a80d300a70f7c01e819100a229d433f86a7068e0952028c34b0b1500d64e68a67026a00d2027c73b125d003619d800c809b0f6434c40498766023a023c131083d00460088280808b0f7c1e98a028077004c01d81e2808704bc0a8403f810a0944023812880770e7c0a3403981ba00c201aca7b033a2a0a017c045006a00f401d8039005e1a9c10083d50d26049c788402f808a080c01c827f0482011c1dc803507c200f401d811b0aee15d42b9856904020f540ff818d0f1604a43ca923b02024bdc154832b09a24bf401785a5059900ee0228043040600e4096811b22ba00ec3ee870d007e02ac002821c807f07fc01f403b807209fc120804707721aec1f18045040615d43ee803500760a34210404584060002021c203000200f410182010d4e1c341758fba80831b9403440358072080c08d8034807700e41f08203023615dc01286af056a0ed41af84df054e335a01cc0430076080c0008041283e010c020803900762e944e688c5102a438c4e140418076080c000803d008206b42794043807600e4943803b07be046c0d9804109460aba020c1c707fd00ee0208203000200ec1ff40418406000408d83ff13820f4c1ad80cf0dca01041008bd280834ecc19188bc807f0804856403b8236270439489dc8073080c19d40358e1a0032018ca7b13a61ca44f7400d801a04b42da8000801b056c38f803500620a8c05a81f9001900c6018800c806b1aec0784031825a1014798800702e616b46e58f4725560ea479e82950902019414f402d8a06086a00cc70f14d9005e06f8286802b02fc010400b891e1242001c09b0006002c2e8801702fa223c00a83d70cb600f40df817d034600d47d84017800606fc0ff8091001a005c00c864301f201dc018863918b6061c13d4019807a002c32d80f90c6e1a9c85a4017801a005c32d8038802f000c00a800b0ba217740068643007603e40ca863b26a600b4722400b800606fc0ff8091001a196c00c80f905fa06e40188015007200ec5fd8501256a468c13d801700165274259889880770d240b382bc8073116c71b4031807a06447d881571d7d0066001865b03fe02440be8015001200f425f8019006200d60c88f0b044e39ca018c23719920d8a00ac00d05ce06c2001c0030c8605bc00a80311c5a0cfc70c864302de15742a48e4523464be4016403186920bbc8338be3215a1c9c4a890aa802b000c321816f012218ec018834905de419c6bc90ad002a159a018c64302de18ec0488e2d17f6391419f8e19002a00b63938e42802b17442ee94250df215742178131068a12d421a4003800638b471b8015000600b40e58e2c805b000c71b8e2d005a069c01a402da54a14ea00ac62d0c621072001c00d002a42740018fef1e060b3c0799081006242b443385dd0c6600b495890168063181c9684003801a419c09980310c624b6c5f19017215a000c0048039000a175432c403980b2021a001c13317c642b496d90172366419c018800d00ae05ac3c881e10ac61e543eb93a7058246f425d8002802b196c00a40358a86075a00ac341032600d40048ff5002900d61a0819302de003401a863922063afc26e8558806b362c0b780910406152429e84c524b642e42618e731ffe4b6c081901d0bf6093c139400d801a3d3c01d8f490072079c32d400d80763d2401c81e7001a) (q (ReplayFast.packedGroup 6 0x1bb43a188b10f0a0dcc00e80970d26078c000400f800a03d401e800b0cfa001c00681f902e209040da80af248a10e43a1400b800e00340fc8003000a002454f800b0486284407d8001817e0002005c007001a07e44fb8005001201e400180bf0016000404b924514ca0eac02f400d800e00140058097001a099403483bb047a1a44a1286ff0546097c619915b090e148c349812718e1003600280070006002c04b83e1017e000400886fd248a1c346d490c7036e09041dc93d3007e0c4c97b95388017000c05f8001000a001c004800d04fa06ac121812f003a1064a268111153d000e0178005000e000c28082c88007157400281cb01ea00f40c88003001e16b4009800b1fe21f2400a801b153e03844f74015807a1a9c831400b800a072c00380f5007a425433e82d5153e002c2b04013807a064400281cb000e06d437e92450cb64262001c007000a000c2a6801304fe0ee40da80ff007d004e01e81910cb6001c00290b900821c3c04b801c801700141658ff1105e0102003c005000e03d4005858f14f5002e00280f5007a001c353801911821e1c47e800b00c622fc3c288bd1092002400a801314ae23c400b867b0cee29ec29385fd0a161c44322861e802f001407a803d000e1a9c00c88c10f0e23f40058063112a22f441a8013002e2a0c24780ab11e2060425686c9015e00dc05082ff0bea1c448ba882713d2462c366817f00660e3200cc02f00260004003803d21d221dc1e58045284e299a00bc02f000e005452b803d0d4e004c000800501ea19f42ca837b075a22ac8a58bff21ae291450188770c46054c5334015800e001407a803d14f6163c00a8a830cfa02c44f483bf04a202bc14d8833106e435c4598bf121d10056002800714f600f435380ab002600041e080bf000a03d401e85010322006c023905f0f92418a009c005000e03d401e870d002627a40bf8597091e451c45e85351009004e003801315060014004870d01ea00f48ba83c7015e005452b8351131a299c15c8a03026e4eac04a88bd117e1b9441a917f053a19cc29c84ac802b001c002800914f603eca268a0305a2299a009c007000a002400989e9007629ea009c0050221001e003802307a60062003c005007a03d40098741000e0054536873b000a00241ad803d07da03d400b803113de108c00085970386143c37d8a09101a1a4c0c293970fce013c40480d704660a1452540178e82001c00a8a6d0e760014004835b007a060c1968a09038e1af452588090111005601e8005002a02ac9e24015800a03d401e868102be19f40038673002e00041e6800906b6048c3878021077a008c14e86e5141200544f78075101a204486b8785003d008e0038a9e80430014004812301ea00f433e8007002e00041e68a5d14120ac400a89ee803f1cc43608762802f001400b800880330014004835b007a0fc407a401786b649e41b7804c800f00640038005001200f41f68045002e284400f80010e3627e200fc0bf281e042c8ba80af000a00241ad803d01ea072c00d81910282203c44f82df0e72057c3729360802f001400481c705b6005c00f80050012071ca408a18802f007c0028009038e0d6c00b801907da008200fc0050012071c00c803d06ae129440686e5003d00860c182af04720f0c0448705017e024200fc3ed038e0d6c15782ad26c202f42818005047e0f9c1f682872972035c10682af015a00b200cc007000a002401e83ed027e01141fc89dd13be251c1ab4013a826057a003c007002600bc1f481bb285204bc06e800080270014004803d01ea004c1e986050151004e01e83d307f2279c11889e2800f001c2d5815e800f00f4002941301e90016017800507da069c0098019000e433c00a855d03ce075c3b782c50555001e1f6803d000e000405f942900fe00840e6801f13cd00861f6807f007a272c00fd4a3171e0152003c3ed007a00c400f84f3025e001a00fc03d039a1a9c31480dd0086279a00cc019000a007c05f801300420fb401e89bf0d4e0694a14807e8033001400f80bf003200f40c8835b2286528c0af88bf0b923a6a00fc0010032004c00283ed01c60fa40a88297025e00e200cc01902be433c002801f13b62a7c1fb89f6803f00141d390d30079006601e91430009004e009803d032200141a3858c8027001405f8001002616f40af83ed008a00644e0802306b6284427b80ce8033001405f8001002616f40af83ed0e1a4ecc98d941f118a0c04061881501aa438c9088142802702fc000800507da0524867813907460fb441f93c0800f26fc1d283ed02a201fc9e04005807a001c00280130002273453d80fb140607dc0a84013817e001ca14802f000e001400989cd012200f450185ad0032000c0e2854b005200ac0134013805e001c00289cd034e075ca14876f140600f40038005032229ec3539387068e22fc4608785112a17f43648a570ce6093437281f10e710016017802503ce069c025802f004a079c164801f025a000401e80050c96004c86789df14520124510401382be28a451083b100250016017802503ce0b240d381d7003e04b4000870d007a100c0028035027a1cba01ac2a907c21b9492282f7056a34eca1d82f509a21e6c3d382d8800b100c86782a3000a010415a80350dca0bdc17a945d012500d6386851f0e5e0f7444f8a531496) (ReplayFast.packedGroup 0 0x7001a07e40018005001203d401e8171001619f4070800f13de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36251 : (runProg 6 (evenMask 217) (s36251,get4 s36251 0) p36251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h39 h60 h63 h64 h72 h76 h80 h84 h88 h103 h106 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s36251 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,Z7559,(R u1 Z3 1)⟩,⟨Z936,(R (R Z4772 u8 8) u72 72),Z936,Z936⟩,⟨(R u88 Z1643 88),Z6036,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2532 49),Z6830,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z141,Z3794,(R Z7775 u64 64),Z141⟩,⟨(R Z1170 u24 24),(R (R (R Z4855 u8 8) u72 72) u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u108 Z1859 108),Z6242,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2750,Z7054,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4015 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R Z5027 u76 76),Z1362,Z1362⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6418,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7267,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4377,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),Z5521,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z6658,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3325,(R Z7442 u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R Z7629 u64 64),(R u65 Z30 65)⟩,⟨Z992,(R (R (R (R Z4792 u8 8) u72 72) u84 84) u106 106),Z992,Z992⟩,⟨Z1730,Z6088,Z1730,Z1730⟩,⟨(R u49 Z2586 49),Z6854,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3860,Z7809,(R u1 Z195 1)⟩,⟨Z1200,(R (R Z4889 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1936,(R Z6300 u80 80),Z1936,Z1936⟩,⟨(R Z2786 u120 120),Z7092,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z502,(R (R Z4044 u8 8) u72 72),Z502,Z502⟩,⟨Z1400,(R Z5198 u84 84),Z1400,Z1400⟩,⟨Z2156,Z6502,Z2156,Z2156⟩,⟨(R Z3049 u124 124),Z7312,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4593 u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1501 29),Z5666,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2363 109),Z6696,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3382,(R Z7463 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3688,Z7719,(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),(R (R Z4813 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1801,Z6152,Z1801,Z1801⟩,⟨Z2626,(R Z6880 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z283,Z3884,(R Z7847 u64 64),Z283⟩,⟨Z1307,(R Z4931 u76 76),Z1307,Z1307⟩,⟨Z1966,(R Z6340 u80 80),Z1966,Z1966⟩,⟨Z2841,Z7165,Z2841,Z2841⟩⟩,⟨⟨Z531,(R (R Z4106 u76 76) u120 120),Z531,Z531⟩,⟨Z1418,(R (R Z5320 u84 84) u106 106),Z1418,Z1418⟩,⟨(R u108 Z2219 108),Z6548,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3158,Z7371,Z3158,Z3158⟩⟩,⟨⟨Z778,(R (R (R Z4734 u8 8) u72 72) u76 76),Z778,Z778⟩,⟨(R u93 Z1533 93),Z5958,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u108 Z2473 108),Z6770,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3463,(R (R Z7488 u64 64) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3738,Z7743,(R u1 Z100 1)⟩,⟨Z1127,(R (R Z4833 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1834,Z6198,Z1834,Z1834⟩,⟨(R u49 Z2682 49),Z7003,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z3992 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1345,(R Z4973 u76 76),Z1345,Z1345⟩,⟨(R u39 Z1990 39),Z6372,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2934 113),Z7207,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z566,(R Z4228 u106 106),Z566,Z566⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5375 u84 84) u106 106),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2298 45),Z6590,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7400 u80 80),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4753 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),Z5996,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),(R Z6791 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3528,Z7523,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,Z7582,(R u1 Z18 1)⟩,⟨Z960,(R (R (R Z4777 u8 8) u72 72) u106 106),Z960,Z960⟩,⟨Z1659,Z6060,Z1659,Z1659⟩,⟨(R u113 Z2552 113),Z6835,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3801,Z7785,(R Z163 u8 8)⟩,⟨(R u88 Z1175 88),(R (R Z4863 u8 8) u72 72),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u108 Z1864 108),Z6270,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2768,(R Z7067 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z455,(R (R (R Z4024 u8 8) u72 72) u106 106),Z455,Z455⟩,⟨Z1374,(R (R Z5052 u76 76) u120 120),Z1374,Z1374⟩,⟨(R u45 Z2084 45),Z6430,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3003 60),Z7281,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4488 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),Z5533,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z6668,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3337,(R Z7447 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3645,(R Z7696 u64 64),Z35⟩,⟨Z999,(R (R (R Z4797 u8 8) u72 72) u84 84),Z999,Z999⟩,⟨Z1750,Z6106,Z1750,Z1750⟩,⟨(R u49 Z2590 49),Z6859,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R Z7814 u64 64),(R u65 Z232 65)⟩,⟨(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R Z4896 u8 8) u72 72),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120)⟩,⟨Z1945,(R Z6312 u80 80),Z1945,Z1945⟩,⟨(R u63 Z2796 63),Z7118,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4062 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1404,Z5223,Z1404,Z1404⟩,⟨(R Z2160 u44 44),Z6514,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 Z3056 60),(R Z7331 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z722,(R Z4650 u106 106),Z722,Z722⟩,⟨(R u29 Z1505 29),(R Z5757 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2412 109),(R Z6706 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3422,(R (R Z7467 u64 64) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,Z7725,(R u65 Z67 65)⟩,⟨Z1102,(R (R Z4817 u8 8) u72 72),Z1102,Z1102⟩,⟨(R Z1814 u103 103),Z6164,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u60 Z2645 60),Z6895,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z293,(R (R (R Z3974 u8 8) u72 72) u76 76),Z293,Z293⟩,⟨Z1323,(R (R Z4942 u76 76) u84 84),Z1323,Z1323⟩,⟨Z1971,(R (R Z6346 u64 64) u80 80),Z1971,Z1971⟩,⟨(R Z2861 u64 64),Z7177,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z550,Z4152,Z550,Z550⟩,⟨(R u60 Z1422 60),(R Z5341 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u108 Z2223 108),Z6560,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7376 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z784,(R (R (R Z4738 u8 8) u72 72) u76 76),Z784,Z784⟩,⟨Z1552,Z5968,Z1552,Z1552⟩,⟨(R u49 Z2490 49),Z6775,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3472,Z7495,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,Z7754,(R u1 Z104 1)⟩,⟨(R u88 Z1134 88),(R (R Z4839 u8 8) u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u108 Z1846 108),Z6210,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2714 113),(R Z7015 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z3998 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1349,(R Z4980 u76 76),Z1349,Z1349⟩,⟨Z2030,Z6384,Z2030,Z2030⟩,⟨(R u60 Z2949 60),Z7243,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z571,(R Z4275 u84 84),Z571,Z571⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z5383 u84 84) u106 106),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2313 109),Z6606,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7409 u80 80),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z883,(R (R Z4757 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1591 93),Z6008,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),Z6798,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3538,Z7536,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R Z7587 u64 64),(R u65 Z22 65)⟩,⟨Z981,(R (R Z4782 u8 8) u72 72),Z981,Z981⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6068,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),Z6840,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z167 u8 8),Z3826,(R Z7793 u64 64),(R Z167 u8 8)⟩,⟨(R u88 Z1180 88),(R (R Z4870 u8 8) u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6286,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2778,(R (R Z7081 u64 64) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z471,(R (R Z4030 u8 8) u72 72),Z471,Z471⟩,⟨Z1389,(R Z5079 u84 84),Z1389,Z1389⟩,⟨(R u109 Z2122 109),Z6440,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3009 60),(R Z7289 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z686,(R Z4527 u106 106),Z686,Z686⟩,⟨(R u93 Z1493 93),Z5549,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),Z6676,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3352,(R (R Z7452 u64 64) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,Z7701,(R u1 Z39 1)⟩,⟨Z1009,(R (R Z4802 u8 8) u72 72),Z1009,Z1009⟩,⟨(R Z1760 u106 106),Z6118,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2604 113),Z6870,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z256,Z3876,(R Z7836 u64 64),Z256⟩,⟨Z1254,(R Z4907 u76 76),Z1254,Z1254⟩,⟨Z1953,(R Z6320 u80 80),Z1953,Z1953⟩,⟨(R u63 (R u39 Z2804 39) 63),Z7124,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨Z513,(R Z4075 u76 76),Z513,Z513⟩,⟨Z1409,Z5233,Z1409,Z1409⟩,⟨Z2204,Z6524,Z2204,Z2204⟩,⟨(R (R u60 Z3074 60) u64 64),Z7351,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z747 u47 47),(R (R Z4658 u106 106) u120 120),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u29 Z1509 29),(R Z5775 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2457 u44 44) u47 47),Z6753,(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩,⟨Z3437,(R (R Z7478 u64 64) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R Z7731 u64 64),(R u65 Z71 65)⟩,⟨(R Z1116 u24 24),(R (R (R Z4822 u8 8) u72 72) u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1819,(R Z6176 u80 80),Z1819,Z1819⟩,⟨Z2651,(R Z6941 u80 80),Z2651,Z2651⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z3979 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1333,(R (R (R Z4948 u76 76) u84 84) u120 120),Z1333,Z1333⟩,⟨Z1975,Z6358,Z1975,Z1975⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7191 u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z556,(R Z4174 u120 120),Z556,Z556⟩,⟨Z1427,(R Z5350 u84 84),Z1427,Z1427⟩,⟨Z2232,Z6570,Z2232,Z2232⟩,⟨Z3198,Z7390,Z3198,Z3198⟩⟩,⟨⟨Z793,(R (R (R Z4742 u8 8) u72 72) u76 76),Z793,Z793⟩,⟨(R u29 Z1556 29),Z5976,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),(R Z6780 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3495,Z7513,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R Z7758 u64 64),(R u65 Z118 65)⟩,⟨Z1138,(R (R Z4844 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1850,Z6218,Z1850,Z1850⟩,⟨Z2731,Z7025,Z2731,Z2731⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4005 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1353,(R (R Z4998 u76 76) u120 120),Z1353,Z1353⟩,⟨(R u39 Z2035 39),Z6396,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u60 Z2962 60),Z7248,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z579,(R (R Z4285 u84 84) u106 106),Z579,Z579⟩,⟨(R u29 Z1470 29),(R (R Z5401 u84 84) u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),Z6614,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7417 u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z907,(R (R Z4762 u8 8) u72 72),Z907,Z907⟩,⟨(R (R Z1628 u24 24) u64 64),Z6016,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6805 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3563,Z7541,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,Z7618,(R u65 Z26 65)⟩,⟨(R Z985 u84 84),(R (R (R Z4787 u8 8) u72 72) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6080,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6847 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3833,Z7805,(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1184 88),(R (R (R Z4883 u8 8) u72 72) u106 106),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1924,(R Z6292 u64 64),Z1924,Z1924⟩,⟨(R Z2782 u120 120),Z7086,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z478,(R (R (R Z4035 u8 8) u72 72) u120 120),Z478,Z478⟩,⟨Z1393,(R Z5123 u120 120),Z1393,Z1393⟩,⟨Z2146,Z6494,Z2146,Z2146⟩,⟨Z3045,(R Z7303 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z694,Z4556,Z694,Z694⟩,⟨(R u93 Z1497 93),(R Z5610 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2339 45),Z6682,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3359,(R Z7457 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,Z7707,(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),(R (R Z4807 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,Z6140,Z1765,Z1765⟩,⟨(R u113 Z2614 113),Z6874,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3880,(R Z7842 u64 64),(R Z270 u8 8)⟩,⟨(R u93 Z1287 93),(R Z4923 u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1960,(R Z6332 u80 80),Z1960,Z1960⟩,⟨(R (R Z2836 u103 103) u120 120),Z7146,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z522,(R Z4098 u76 76),Z522,Z522⟩,⟨Z1413,Z5271,Z1413,Z1413⟩,⟨(R (R Z2212 u44 44) u47 47),Z6536,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7362,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4688,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5848 u106 106) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u108 Z2466 108),Z6758,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3456,(R Z7484 u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3722,Z7736,(R u1 Z90 1)⟩,⟨(R Z1121 u24 24),(R (R Z4828 u8 8) u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1825,Z6184,Z1825,Z1825⟩,⟨(R (R Z2678 u84 84) u124 124),Z6951,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z314,(R (R Z3984 u8 8) u72 72),Z314,Z314⟩,⟨Z1341,(R Z4967 u76 76),Z1341,Z1341⟩,⟨(R u39 Z1983 39),Z6366,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2921 113),(R Z7200 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z560 u76 76),Z4202,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u60 Z1431 60),(R Z5357 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u108 (R (R Z2290 u76 76) u106 106) 108),Z6582,(R u108 (R (R Z2290 u76 76) u106 106) 108),(R u108 (R (R Z2290 u76 76) u106 106) 108)⟩,⟨Z3206,Z7395,Z3206,Z3206⟩⟩,⟨⟨(R Z802 u8 8),(R (R (R (R Z4747 u8 8) u72 72) u76 76) u120 120),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5988,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2510 113),(R Z6785 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3503,Z7518,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,Z7770,(R u65 Z128 65)⟩,⟨Z1148,(R (R Z4850 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1854,(R Z6230 u64 64),Z1854,Z1854⟩,⟨Z2743,Z7032,Z2743,Z2743⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4010 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1357,(R Z5015 u76 76),Z1357,Z1357⟩,⟨Z2044,Z6408,Z2044,Z2044⟩,⟨(R (R Z2993 u106 106) u124 124),Z7259,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z589 u44 44),Z4336,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u29 Z1475 29),Z5445,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2322 109),(R Z6626 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3318,(R Z7436 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z931 u84 84),(R (R (R Z4768 u8 8) u72 72) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1632 u24 24) u64 64),Z6024,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u49 Z2528 49),Z6813,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3570,(R Z7545 u64 64),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R Z7563 u64 64),(R u1 Z5 1)⟩,⟨Z941,(R (R Z4773 u8 8) u72 72),Z941,Z941⟩,⟨(R u88 Z1647 88),(R Z6042 u80 80),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2549 113),Z6831,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z155,Z3795,Z7782,Z155⟩,⟨(R Z1171 u24 24),(R (R Z4857 u8 8) u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u108 Z1861 108),Z6244,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2754,Z7057,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4016 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1368,(R (R (R Z5038 u76 76) u106 106) u120 120),Z1368,Z1368⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6420,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2999,(R Z7271 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4442 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),(R Z5525 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z6660,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3328,(R (R Z7443 u64 64) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,Z7688,(R u65 Z31 65)⟩,⟨Z993,(R (R (R Z4793 u8 8) u72 72) u84 84),Z993,Z993⟩,⟨Z1735,Z6092,Z1735,Z1735⟩,⟨(R u49 Z2587 49),(R Z6855 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,Z7810,(R u65 Z221 65)⟩,⟨(R u88 Z1229 88),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1937,(R Z6306 u80 80),Z1937,Z1937⟩,⟨Z2787,Z7093,Z2787,Z2787⟩⟩,⟨⟨(R Z506 u76 76),(R Z4050 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1401,(R Z5199 u84 84),Z1401,Z1401⟩,⟨(R Z2157 u44 44),Z6504,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7318,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4596 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1502 29),Z5670,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),(R Z6698 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3385,(R Z7464 u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3690,Z7720,(R u65 Z64 65)⟩,⟨Z1091,(R (R Z4814 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1811,Z6154,Z1811,Z1811⟩,⟨Z2628,(R Z6882 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z290,Z3885,(R Z7848 u64 64),Z290⟩,⟨Z1315,(R (R Z4933 u76 76) u120 120),Z1315,Z1315⟩,⟨Z1967,(R Z6341 u80 80),Z1967,Z1967⟩,⟨Z2843,Z7168,Z2843,Z2843⟩⟩,⟨⟨Z533,(R Z4114 u76 76),Z533,Z533⟩,⟨Z1419,(R Z5322 u84 84),Z1419,Z1419⟩,⟨(R u108 Z2220 108),Z6550,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7372,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z780,(R (R (R (R Z4735 u8 8) u72 72) u76 76) u84 84),Z780,Z780⟩,⟨(R u93 Z1534 93),Z5960,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2475,Z6771,Z2475,Z2475⟩,⟨Z3464,Z7490,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,Z7744,(R u1 Z101 1)⟩,⟨Z1128,(R (R (R Z4834 u8 8) u72 72) u120 120),Z1128,Z1128⟩,⟨Z1837,Z6200,Z1837,Z1837⟩,⟨(R Z2705 u61 61),Z7010,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z340,(R (R Z3994 u8 8) u72 72),Z340,Z340⟩,⟨Z1346,(R (R Z4975 u76 76) u120 120),Z1346,Z1346⟩,⟨(R u39 Z1996 39),Z6378,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2942,Z7239,Z2942,Z2942⟩⟩,⟨⟨Z567,(R Z4238 u120 120),Z567,Z567⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5376 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2299 45),Z6592,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7402 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4754 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),Z5998,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3530,Z7531,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,Z7583,(R u65 Z19 65)⟩,⟨Z962,(R (R Z4778 u8 8) u72 72),Z962,Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6062,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),Z6836,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3813,(R Z7786 u64 64),(R Z164 u8 8)⟩,⟨(R u88 Z1177 88),(R (R (R Z4864 u8 8) u72 72) u120 120),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1867,Z6272,Z1867,Z1867⟩,⟨Z2769,(R Z7068 u80 80),Z2769,Z2769⟩⟩,⟨⟨Z459,(R (R Z4027 u8 8) u72 72),Z459,Z459⟩,⟨Z1380,(R Z5057 u84 84),Z1380,Z1380⟩,⟨(R u45 Z2089 45),Z6432,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7282 u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z671,Z4490,Z671,Z671⟩,⟨(R u93 Z1490 93),(R Z5535 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),(R Z6670 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3339,(R Z7448 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,Z7697,(R u1 Z36 1)⟩,⟨Z1003,(R (R Z4799 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1751,(R Z6110 u80 80),Z1751,Z1751⟩,⟨(R u49 Z2591 49),Z6861,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R Z7816 u64 64),(R u65 Z233 65)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R (R Z4899 u8 8) u72 72) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1946,(R Z6314 u80 80),Z1946,Z1946⟩,⟨(R u39 Z2797 39),Z7119,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4065 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1406,Z5224,Z1406,Z1406⟩,⟨(R Z2162 u44 44),Z6516,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u60 Z3061 60),Z7345,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z724,(R Z4651 u106 106),Z724,Z724⟩,⟨(R u29 Z1506 29),Z5759,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),(R Z6708 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3424,(R Z7474 u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R Z7726 u64 64),(R u65 Z68 65)⟩,⟨Z1112,(R (R (R Z4819 u8 8) u72 72) u106 106),Z1112,Z1112⟩,⟨Z1815,(R Z6168 u64 64),Z1815,Z1815⟩,⟨(R u60 Z2646 60),Z6921,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z3975 u8 8) u72 72) u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1327,(R (R (R Z4945 u76 76) u84 84) u106 106),Z1327,Z1327⟩,⟨Z1972,(R (R Z6348 u64 64) u80 80),Z1972,Z1972⟩,⟨(R (R Z2862 u24 24) u64 64),Z7180,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z551,Z4156,Z551,Z551⟩,⟨(R u60 Z1423 60),(R Z5342 u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u108 Z2224 108),Z6564,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3195,Z7383,Z3195,Z3195⟩⟩,⟨⟨Z787,(R (R (R Z4739 u8 8) u72 72) u76 76),Z787,Z787⟩,⟨Z1553,(R Z5970 u80 80),Z1553,Z1553⟩,⟨(R u49 Z2497 49),Z6777,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3488,Z7496,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,Z7755,(R u65 Z115 65)⟩,⟨(R u88 Z1135 88),(R (R Z4840 u8 8) u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1847,Z6212,Z1847,Z1847⟩,⟨(R u113 Z2719 113),Z7022,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3999 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1350,(R Z4981 u76 76),Z1350,Z1350⟩,⟨(R u39 Z2031 39),Z6386,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2953,Z7244,Z2953,Z2953⟩⟩,⟨⟨Z573,(R Z4276 u84 84),Z573,Z573⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z5386 u84 84) u120 120),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2314 109),Z6608,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3306,(R (R Z7410 u64 64) u80 80),Z3306,Z3306⟩⟩,⟨⟨Z894,(R (R Z4758 u8 8) u72 72),Z894,Z894⟩,⟨(R u93 Z1593 93),Z6010,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),Z6800,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3540,Z7537,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,Z7606,(R u65 Z23 65)⟩,⟨Z982,(R (R (R Z4784 u8 8) u72 72) u84 84),Z982,Z982⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6070,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),Z6842,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3827,(R Z7796 u64 64),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u88 Z1181 88),(R (R Z4871 u8 8) u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z1905 109),Z6288,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2779,Z7082,Z2779,Z2779⟩⟩,⟨⟨Z472,(R (R Z4031 u8 8) u72 72),Z472,Z472⟩,⟨Z1390,(R (R Z5081 u84 84) u106 106),Z1390,Z1390⟩,⟨(R Z2133 u106 106),Z6444,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3012 63),(R Z7291 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z688,Z4546,Z688,Z688⟩,⟨(R u93 Z1494 93),Z5557,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),Z6678,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3353,(R Z7453 u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3671,Z7703,(R u1 Z40 1)⟩,⟨Z1042,(R (R Z4803 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1761,Z6126,Z1761,Z1761⟩,⟨(R u113 Z2605 113),Z6871,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,Z3877,Z7838,Z267⟩,⟨(R u29 Z1255 29),(R Z4911 u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1954,(R Z6326 u80 80),Z1954,Z1954⟩,⟨(R u63 (R u39 Z2807 39) 63),Z7126,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z517,(R Z4088 u76 76),Z517,Z517⟩,⟨Z1410,Z5259,Z1410,Z1410⟩,⟨Z2209,Z6528,Z2209,Z2209⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7352 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z748 u47 47),(R (R Z4660 u106 106) u120 120),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u29 Z1510 29),Z5777,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z6754,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,⟨Z3451,(R Z7480 u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z87,Z3716,(R Z7732 u64 64),Z87⟩,⟨(R Z1117 u24 24),(R (R Z4824 u8 8) u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1821,Z6178,Z1821,Z1821⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6944 u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z298,(R (R Z3980 u8 8) u72 72),Z298,Z298⟩,⟨Z1335,(R Z4952 u76 76),Z1335,Z1335⟩,⟨Z1976,Z6360,Z1976,Z1976⟩,⟨Z2893,(R Z7194 u80 80),Z2893,Z2893⟩⟩,⟨⟨Z557,(R Z4176 u120 120),Z557,Z557⟩,⟨(R u60 Z1428 60),(R Z5353 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2235,Z6572,Z2235,Z2235⟩,⟨Z3199,(R Z7391 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z796,(R (R (R (R Z4744 u8 8) u72 72) u76 76) u106 106),Z796,Z796⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5978,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2507 113),(R Z6782 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3496,Z7514,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,Z7761,(R u65 Z125 65)⟩,⟨Z1139,(R (R (R Z4845 u8 8) u72 72) u120 120),Z1139,Z1139⟩,⟨Z1851,Z6220,Z1851,Z1851⟩,⟨Z2734,(R Z7026 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z406,(R (R Z4006 u8 8) u72 72),Z406,Z406⟩,⟨Z1354,(R Z5003 u76 76),Z1354,Z1354⟩,⟨(R u39 Z2036 39),(R Z6398 u64 64),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2965,Z7249,Z2965,Z2965⟩⟩,⟨⟨Z582,(R (R Z4298 u84 84) u120 120),Z582,Z582⟩,⟨(R u29 Z1471 29),Z5419,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2319 109),Z6616,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7421 u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z908,(R (R Z4763 u8 8) u72 72),Z908,Z908⟩,⟨(R Z1629 u64 64),Z6018,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2524 49),Z6807,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3564,Z7542,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,Z7620,(R u65 Z27 65)⟩,⟨(R Z986 u84 84),(R (R (R Z4788 u8 8) u72 72) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1712,Z6082,Z1712,Z1712⟩,⟨(R u49 Z2577 49),Z6848,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3854,Z7806,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1186,(R (R (R Z4884 u8 8) u72 72) u106 106),Z1186,Z1186⟩,⟨Z1925,(R Z6294 u80 80),Z1925,Z1925⟩,⟨(R Z2783 u120 120),Z7087,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z480,(R (R (R Z4036 u8 8) u72 72) u120 120),Z480,Z480⟩,⟨Z1394,(R Z5150 u106 106),Z1394,Z1394⟩,⟨Z2153,Z6496,Z2153,Z2153⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7305 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z695,(R Z4573 u120 120),Z695,Z695⟩,⟨(R u93 Z1498 93),(R Z5613 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),Z6684,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3373,(R Z7459 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,Z7708,(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),(R (R Z4808 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1789,Z6146,Z1789,Z1789⟩,⟨(R u113 Z2615 113),Z6875,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3881,Z7844,(R Z273 u8 8)⟩,⟨(R u93 Z1292 93),(R Z4926 u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1961,(R Z6334 u80 80),Z1961,Z1961⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7148,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z524,(R Z4099 u76 76),Z524,Z524⟩,⟨Z1414,Z5275,Z1414,Z1414⟩,⟨(R (R Z2214 u44 44) u47 47),Z6538,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7364,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z773 u80 80),Z4704,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1530 93),Z5942,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u108 Z2467 108),Z6759,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3458,(R (R Z7485 u64 64) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,Z7739,(R u1 Z91 1)⟩,⟨(R u88 Z1122 88),(R (R Z4829 u8 8) u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1828,Z6190,Z1828,Z1828⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6983,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u39 Z315 39),(R (R (R Z3986 u8 8) u72 72) u84 84),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1342,(R Z4968 u76 76),Z1342,Z1342⟩,⟨(R u39 Z1984 39),Z6368,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2927 113),(R (R Z7201 u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z561 u76 76),Z4208,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u60 Z1432 60),(R (R Z5359 u84 84) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R u108 (R (R Z2291 u76 76) u106 106) 108) u124 124),Z6584,(R (R u108 (R (R Z2291 u76 76) u106 106) 108) u124 124),(R (R u108 (R (R Z2291 u76 76) u106 106) 108) u124 124)⟩,⟨Z3207,(R Z7396 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R Z803 u8 8),(R (R (R Z4749 u8 8) u72 72) u76 76),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u29 Z1567 29),Z5990,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),(R Z6787 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3505,Z7519,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,Z7771,(R u65 Z129 65)⟩,⟨Z1160,(R (R (R Z4852 u8 8) u72 72) u106 106),Z1160,Z1160⟩,⟨(R u108 Z1855 108),(R Z6232 u64 64),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2746,Z7039,Z2746,Z2746⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4011 u8 8) u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1358,(R (R Z5017 u76 76) u120 120),Z1358,Z1358⟩,⟨(R Z2056 u8 8),Z6412,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2994 u124 124),Z7260,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4342 u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u29 Z1477 29),Z5467,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),(R Z6628 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3319,(R Z7438 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4769 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u88 Z1637 88),(R Z6026 u64 64),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2529 49),Z6814,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3572,Z7552,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3591,Z7579,(R u1 Z12 1)⟩,⟨Z957,(R (R Z4774 u8 8) u72 72),Z957,Z957⟩,⟨(R u88 Z1650 88),Z6046,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2550 113),Z6833,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z161,Z3799,Z7783,Z161⟩,⟨(R Z1172 u24 24),(R (R Z4859 u8 8) u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u108 Z1862 108),Z6250,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2755,Z7062,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4022 u8 8) u72 72) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R (R Z5043 u76 76) u120 120),Z1369,Z1369⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6426,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7278,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4444 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),(R Z5528 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,Z6662,Z2329,Z2329⟩,⟨Z3333,(R Z7444 u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,Z7689,(R u65 Z32 65)⟩,⟨Z997,(R (R (R Z4794 u8 8) u72 72) u84 84),Z997,Z997⟩,⟨Z1736,(R Z6100 u64 64),Z1736,Z1736⟩,⟨(R u49 Z2588 49),Z6857,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3864,(R Z7811 u64 64),(R u65 Z226 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R (R Z4892 u8 8) u72 72),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1940,(R Z6308 u80 80),Z1940,Z1940⟩,⟨(R u39 Z2793 39),(R Z7094 u64 64),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4052 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1402,(R (R Z5204 u84 84) u120 120),Z1402,Z1402⟩,⟨(R Z2158 u44 44),Z6510,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3051 u127 127),(R Z7319 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4608 u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1503 29),(R Z5694 u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2365 109),(R Z6700 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3413,(R Z7465 u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,(R Z7722 u64 64),(R u65 Z65 65)⟩,⟨Z1095,(R (R Z4815 u8 8) u72 72),Z1095,Z1095⟩,⟨(R Z1812 u103 103),Z6156,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u60 Z2633 60),(R Z6883 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z291,Z3886,(R Z7851 u64 64),Z291⟩,⟨Z1321,(R (R Z4939 u76 76) u84 84),Z1321,Z1321⟩,⟨Z1968,(R Z6342 u80 80),Z1968,Z1968⟩,⟨Z2846,(R Z7169 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z534,(R Z4116 u76 76),Z534,Z534⟩,⟨(R u60 Z1420 60),(R Z5328 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 Z2221 108),Z6552,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7373,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z781,(R (R (R Z4736 u8 8) u72 72) u76 76),Z781,Z781⟩,⟨(R u93 Z1535 93),Z5962,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u108 Z2478 108),Z6773,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3465,Z7492,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3741,Z7746,(R u1 Z102 1)⟩,⟨(R u88 Z1132 88),(R (R Z4836 u8 8) u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1839 u44 44),Z6202,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2708 113),Z7011,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z343,(R (R Z3995 u8 8) u72 72),Z343,Z343⟩,⟨Z1347,(R Z4977 u76 76),Z1347,Z1347⟩,⟨(R (R u39 Z1998 39) u47 47),Z6380,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2946,Z7240,Z2946,Z2946⟩⟩,⟨⟨Z568,Z4248,Z568,Z568⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5378 u84 84) u120 120),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2306 45),Z6596,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7403 u80 80),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4755 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),Z6000,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),Z6793,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3531,Z7533,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,Z7584,(R u65 Z20 65)⟩,⟨Z979,(R (R Z4779 u8 8) u72 72),Z979,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6064,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6838 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z165,Z3816,Z7789,Z165⟩,⟨(R u88 Z1178 88),(R (R Z4866 u8 8) u72 72),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1871,Z6274,Z1871,Z1871⟩,⟨Z2770,(R Z7074 u80 80),Z2770,Z2770⟩⟩,⟨⟨Z460,(R (R Z4028 u8 8) u72 72),Z460,Z460⟩,⟨Z1383,(R Z5075 u84 84),Z1383,Z1383⟩,⟨(R u45 Z2090 45),Z6434,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7285,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z682,Z4492,Z682,Z682⟩,⟨(R u93 Z1491 93),Z5540,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),(R Z6672 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3341,(R Z7450 u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,Z7699,(R u1 Z37 1)⟩,⟨Z1004,(R (R Z4800 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1757,(R Z6112 u80 80),Z1757,Z1757⟩,⟨(R u113 Z2602 113),(R Z6862 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z244,Z3874,(R Z7817 u64 64),Z244⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R Z4905 u76 76) u84 84),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120)⟩,⟨Z1948,(R Z6316 u80 80),Z1948,Z1948⟩,⟨(R u63 (R u39 Z2801 39) 63),Z7120,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4070 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1407,Z5226,Z1407,Z1407⟩,⟨Z2189,Z6518,Z2189,Z2189⟩,⟨(R u60 Z3067 60),Z7348,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z729,(R Z4652 u106 106),Z729,Z729⟩,⟨(R u29 Z1507 29),(R (R Z5770 u106 106) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,(R Z6712 u64 64),Z2435,Z2435⟩,⟨Z3427,(R Z7475 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,Z7728,(R u65 Z69 65)⟩,⟨Z1113,(R (R Z4820 u8 8) u72 72),Z1113,Z1113⟩,⟨(R Z1817 u103 103),Z6170,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2647,Z6926,Z2647,Z2647⟩⟩,⟨⟨(R Z295 u72 72),(R (R (R Z3976 u8 8) u72 72) u76 76),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1329,(R (R Z4946 u76 76) u84 84),Z1329,Z1329⟩,⟨Z1973,Z6350,Z1973,Z1973⟩,⟨(R (R Z2864 u24 24) u64 64),Z7183,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z554,(R Z4162 u106 106),Z554,Z554⟩,⟨Z1425,(R Z5343 u84 84),Z1425,Z1425⟩,⟨(R u108 Z2225 108),(R Z6566 u64 64),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3196,Z7386,Z3196,Z3196⟩⟩,⟨⟨Z789,(R (R (R Z4740 u8 8) u72 72) u76 76),Z789,Z789⟩,⟨(R u29 Z1554 29),(R Z5972 u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2498 49),(R Z6778 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3489,Z7498,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,Z7756,(R u65 Z116 65)⟩,⟨(R u88 Z1136 88),(R (R (R Z4842 u8 8) u72 72) u106 106),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1848,Z6214,Z1848,Z1848⟩,⟨(R u113 Z2720 113),Z7023,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4002 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1351,(R Z4991 u76 76),Z1351,Z1351⟩,⟨(R u39 Z2032 39),Z6388,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u60 Z2958 60),Z7245,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z576,(R Z4277 u84 84),Z576,Z576⟩,⟨(R u29 Z1468 29),(R Z5388 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),Z6610,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7412 u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z904,(R (R Z4759 u8 8) u72 72),Z904,Z904⟩,⟨Z1606,Z6012,Z1606,Z1606⟩,⟨(R u113 Z2521 113),Z6801,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3542,(R Z7538 u64 64),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,Z7607,(R u65 Z24 65)⟩,⟨(R Z983 u84 84),(R (R (R Z4785 u8 8) u72 72) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6072,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),Z6843,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3829,Z7803,(R (R Z189 u72 72) u76 76)⟩,⟨(R u88 Z1182 88),(R (R (R Z4872 u8 8) u72 72) u120 120),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u109 Z1906 109),(R Z6289 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2780,Z7084,Z2780,Z2780⟩⟩,⟨⟨Z475,(R (R Z4032 u8 8) u72 72),Z475,Z475⟩,⟨Z1391,Z5104,Z1391,Z1391⟩,⟨Z2144,(R Z6446 u64 64),Z2144,Z2144⟩,⟨(R u63 Z3018 63),(R Z7296 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z689,Z4548,Z689,Z689⟩,⟨(R u93 Z1495 93),(R Z5570 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),Z6680,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3355,(R Z7455 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R Z7704 u64 64),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),(R (R Z4804 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1762 u106 106),Z6132,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2612 113),Z6872,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3878,(R Z7839 u64 64),(R Z268 u8 8)⟩,⟨(R u93 Z1281 93),(R (R Z4914 u76 76) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1956,(R Z6328 u80 80),Z1956,Z1956⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7131,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z518,(R (R Z4094 u76 76) u106 106),Z518,Z518⟩,⟨Z1411,Z5268,Z1411,Z1411⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6532 u64 64),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u60 (R Z3076 u44 44) 60),Z7357,(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨(R Z750 u47 47),(R Z4666 u106 106),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u93 Z1527 93),(R Z5784 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u47 47) u64 64),Z6755,(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,⟨Z3452,(R Z7481 u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3718,Z7733,Z88⟩,⟨(R Z1118 u24 24),(R (R Z4826 u8 8) u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1822,Z6180,Z1822,Z1822⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z6945 u64 64) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z3982 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1336,(R Z4960 u76 76),Z1336,Z1336⟩,⟨(R u39 Z1978 39),Z6362,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u49 Z2895 49),(R Z7197 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z558,Z4182,Z558,Z558⟩,⟨(R u60 Z1429 60),(R Z5354 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2241,Z6578,Z2241,Z2241⟩,⟨Z3202,Z7393,Z3202,Z3202⟩⟩,⟨⟨(R Z798 u8 8),(R (R (R Z4745 u8 8) u72 72) u76 76),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u29 Z1564 29),Z5980,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),(R Z6783 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3498,Z7516,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R Z7762 u64 64),(R u65 Z126 65)⟩,⟨Z1140,(R (R Z4847 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u108 Z1852 108),Z6224,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2736,Z7029,Z2736,Z2736⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4007 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,(R (R Z5008 u76 76) u120 120),Z1355,Z1355⟩,⟨(R u39 Z2038 39),(R Z6400 u64 64),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2979,Z7251,Z2979,Z2979⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4300 u84 84) u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u29 Z1473 29),Z5420,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),Z6620,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z7422 u64 64) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z926,(R (R (R Z4764 u8 8) u72 72) u120 120),Z926,Z926⟩,⟨(R (R Z1630 u24 24) u64 64),Z6020,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u49 Z2525 49),Z6810,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3566,Z7543,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R Z7622 u64 64),(R u65 Z28 65)⟩,⟨Z988,(R (R (R Z4789 u8 8) u72 72) u84 84),Z988,Z988⟩,⟨Z1723,Z6084,Z1723,Z1723⟩,⟨(R u49 Z2578 49),Z6850,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3858,(R Z7807 u64 64),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1187,(R (R (R (R Z4885 u8 8) u72 72) u106 106) u120 120),Z1187,Z1187⟩,⟨Z1930,(R Z6296 u80 80),Z1930,Z1930⟩,⟨(R Z2784 u120 120),Z7089,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z483,(R (R Z4042 u8 8) u72 72),Z483,Z483⟩,⟨Z1395,(R Z5153 u120 120),Z1395,Z1395⟩,⟨Z2154,Z6498,Z2154,Z2154⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7306 u64 64) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z696,(R Z4576 u120 120),Z696,Z696⟩,⟨(R u93 Z1499 93),Z5615,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),(R Z6688 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3375,(R (R Z7460 u64 64) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R Z7711 u64 64),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z4809 u8 8) u72 72) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1799,Z6148,Z1799,Z1799⟩,⟨(R u113 Z2616 113),Z6876,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z281,Z3882,(R Z7845 u64 64),Z281⟩,⟨(R u93 Z1293 93),(R Z4927 u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1962,(R Z6336 u80 80),Z1962,Z1962⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7161,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z525,(R Z4100 u76 76),Z525,Z525⟩,⟨Z1416,(R Z5315 u84 84),Z1416,Z1416⟩,⟨(R u108 Z2217 108),Z6540,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7368,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4716 u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1531 93),Z5954,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2469,(R Z6763 u64 64),Z2469,Z2469⟩,⟨Z3460,(R Z7486 u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R Z7740 u64 64),(R u1 Z92 1)⟩,⟨(R u88 Z1124 88),(R (R (R Z4831 u8 8) u72 72) u106 106),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1830,Z6192,Z1830,Z1830⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6984,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z3990 u8 8) u72 72),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1343,(R Z4970 u76 76),Z1343,Z1343⟩,⟨(R u39 Z1987 39),Z6369,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2928 113),Z7204,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4210,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u60 Z1433 60),(R Z5361 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R u108 (R (R Z2292 u76 76) u106 106) 108) u124 124),Z6586,(R (R u108 (R (R Z2292 u76 76) u106 106) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u106 106) 108) u124 124)⟩,⟨Z3208,(R Z7397 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4751 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5992,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2512 113),(R Z6788 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3506,(R Z7521 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,Z7772,(R u65 Z130 65)⟩,⟨Z1165,(R (R Z4853 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1856,(R Z6236 u80 80),Z1856,Z1856⟩,⟨Z2748,Z7047,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4012 u8 8) u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1359,(R Z5019 u76 76),Z1359,Z1359⟩,⟨Z2067,Z6414,Z2067,Z2067⟩,⟨(R (R Z2995 u106 106) u124 124),Z7263,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z618,(R Z4356 u120 120),Z618,Z618⟩,⟨(R (R u29 Z1483 29) u61 61),Z5471,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2324 109),Z6654,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3320,(R Z7439 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4770 u8 8) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1639,(R Z6028 u64 64),Z1639,Z1639⟩,⟨(R u49 Z2530 49),(R Z6817 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3574,Z7554,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3594,Z7580,(R u1 Z15 1)⟩,⟨Z959,(R (R Z4775 u8 8) u72 72),Z959,Z959⟩,⟨(R Z1655 u80 80),Z6058,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2551 113),Z6834,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z162 u8 8),Z3800,Z7784,(R Z162 u8 8)⟩,⟨(R Z1173 u24 24),(R (R (R Z4861 u8 8) u72 72) u106 106),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1863,Z6258,Z1863,Z1863⟩,⟨Z2757,Z7066,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4023 u8 8) u72 72) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,(R (R Z5047 u76 76) u120 120),Z1370,Z1370⟩,⟨(R (R Z2082 u72 72) u120 120),Z6428,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u60 Z3002 60),Z7280,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4446,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),Z5530,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),Z6664,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3335,(R Z7445 u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,Z7691,(R u65 Z34 65)⟩,⟨Z998,(R (R (R (R Z4795 u8 8) u72 72) u84 84) u120 120),Z998,Z998⟩,⟨Z1737,Z6102,Z1737,Z1737⟩,⟨(R u49 Z2589 49),Z6858,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,Z7813,(R u65 Z227 65)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R (R Z4894 u8 8) u72 72) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1943,(R Z6310 u80 80),Z1943,Z1943⟩,⟨(R u63 (R u39 Z2795 39) 63),Z7096,(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4056 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1403,Z5208,Z1403,Z1403⟩,⟨(R Z2159 u44 44),Z6512,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z3054 60),Z7330,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z721 u80 80),Z4616,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1504 29),(R Z5754 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2409 109),Z6704,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3417,(R Z7466 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,Z7723,(R u65 Z66 65)⟩,⟨Z1101,(R (R Z4816 u8 8) u72 72),Z1101,Z1101⟩,⟨(R Z1813 u103 103),Z6160,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u60 Z2639 60),Z6887,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z292,(R Z3946 u106 106),(R Z7852 u64 64),Z292⟩,⟨Z1322,(R (R Z4941 u76 76) u84 84),Z1322,Z1322⟩,⟨Z1969,(R Z6344 u80 80),Z1969,Z1969⟩,⟨Z2852,(R Z7172 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z536,Z4138,Z536,Z536⟩,⟨Z1421,(R Z5330 u84 84),Z1421,Z1421⟩,⟨(R u108 Z2222 108),Z6556,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7375,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z783,(R (R (R Z4737 u8 8) u72 72) u76 76),Z783,Z783⟩,⟨(R u93 Z1536 93),Z5966,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2485 u80 80),Z6774,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3471,Z7493,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R Z7747 u64 64),(R u1 Z103 1)⟩,⟨(R u88 Z1133 88),(R (R Z4838 u8 8) u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1845,Z6204,Z1845,Z1845⟩,⟨(R u113 Z2713 113),Z7012,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z3996 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1348,(R Z4979 u76 76),Z1348,Z1348⟩,⟨(R (R u39 Z2001 39) u47 47),Z6382,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u60 Z2947 60),Z7242,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z570,(R Z4266 u84 84),Z570,Z570⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5380 u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z6600 u64 64),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7405 u80 80),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4756 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),Z6006,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z6795,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3536,Z7535,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z7585,(R u65 Z21 65)⟩,⟨Z980,(R (R (R Z4780 u8 8) u72 72) u120 120),Z980,Z980⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6066,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),Z6839,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z166 u8 8),Z3823,(R Z7790 u64 64),(R Z166 u8 8)⟩,⟨(R u88 Z1179 88),(R (R (R Z4869 u8 8) u72 72) u106 106),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6278,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2777,(R Z7080 u80 80),Z2777,Z2777⟩⟩,⟨⟨Z466,(R (R Z4029 u8 8) u72 72),Z466,Z466⟩,⟨Z1388,(R Z5076 u84 84),Z1388,Z1388⟩,⟨(R u109 Z2121 109),Z6436,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7286 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z685,(R Z4500 u120 120),Z685,Z685⟩,⟨(R u93 Z1492 93),(R Z5547 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),Z6674,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3351,(R Z7451 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,Z7700,(R u1 Z38 1)⟩,⟨Z1005,(R (R Z4801 u8 8) u72 72),Z1005,Z1005⟩,⟨(R Z1759 u106 106),Z6114,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2603 113),Z6869,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,Z3875,Z7835,Z247⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R Z4906 u76 76),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120)⟩,⟨Z1951,(R Z6318 u80 80),Z1951,Z1951⟩,⟨(R u39 Z2803 39),Z7122,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z512,(R Z4074 u76 76),Z512,Z512⟩,⟨Z1408,(R Z5228 u106 106),Z1408,Z1408⟩,⟨Z2203,Z6520,Z2203,Z2203⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7349,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z746 u47 47),(R Z4656 u106 106),(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R u29 Z1508 29),(R Z5772 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6726,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨Z3434,(R Z7477 u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R Z7729 u64 64),(R u65 Z70 65)⟩,⟨Z1114,(R (R Z4821 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1818,(R Z6174 u80 80),Z1818,Z1818⟩,⟨(R u60 Z2648 60),(R Z6931 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z3978 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1330,(R (R Z4947 u76 76) u84 84),Z1330,Z1330⟩,⟨Z1974,Z6352,Z1974,Z1974⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7187 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z555,(R Z4164 u106 106),Z555,Z555⟩,⟨(R u60 Z1426 60),(R (R Z5345 u84 84) u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2229,(R Z6568 u64 64),Z2229,Z2229⟩,⟨Z3197,(R Z7387 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z790,(R (R (R Z4741 u8 8) u72 72) u76 76),Z790,Z790⟩,⟨(R u29 Z1555 29),Z5974,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),(R Z6779 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3491,(R Z7500 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,Z7757,(R u65 Z117 65)⟩,⟨(R u88 Z1137 88),(R (R Z4843 u8 8) u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u108 Z1849 108),Z6216,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2726 113),Z7024,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4003 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1352,(R Z4996 u76 76),Z1352,Z1352⟩,⟨(R u39 Z2033 39),Z6392,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u60 Z2959 60),(R Z7247 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z577,(R Z4280 u84 84),Z577,Z577⟩,⟨(R u29 Z1469 29),(R (R (R Z5399 u84 84) u106 106) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2316 109),Z6612,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7415 u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z906,(R (R (R Z4761 u8 8) u72 72) u106 106),Z906,Z906⟩,⟨(R Z1627 u24 24),Z6014,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2522,Z6802,Z2522,Z2522⟩,⟨Z3543,Z7540,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R Z7611 u64 64),(R u65 Z25 65)⟩,⟨(R Z984 u84 84),(R (R (R Z4786 u8 8) u72 72) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6078,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,Z6846,Z2575,Z2575⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3830,Z7804,(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 Z1183 88),(R (R Z4874 u8 8) u72 72),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R Z1920 u103 103),(R Z6290 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2781 u120 120),Z7085,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z476,(R (R (R Z4034 u8 8) u72 72) u120 120),Z476,Z476⟩,⟨Z1392,Z5117,Z1392,Z1392⟩,⟨Z2145,(R Z6448 u64 64),Z2145,Z2145⟩,⟨Z3041,(R Z7302 u80 80),Z3041,Z3041⟩⟩,⟨⟨Z693,Z4553,Z693,Z693⟩,⟨(R u93 Z1496 93),Z5587,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2338 45),Z6681,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3357,(R Z7456 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,Z7706,(R u1 Z42 1)⟩,⟨(R u29 Z1056 29),(R (R (R Z4806 u8 8) u72 72) u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1763 u106 106),Z6136,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2613 113),(R Z6873 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3879,(R Z7841 u64 64),(R Z269 u8 8)⟩,⟨(R u93 Z1286 93),(R (R Z4917 u76 76) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1957,(R Z6330 u80 80),Z1957,Z1957⟩,⟨(R (R Z2835 u120 120) u127 127),Z7132,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z519,(R (R Z4096 u76 76) u106 106),Z519,Z519⟩,⟨Z1412,(R Z5270 u106 106),Z1412,Z1412⟩,⟨(R (R Z2211 u44 44) u47 47),Z6534,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7361 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4686,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5800 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z6756,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,⟨Z3454,(R (R Z7482 u64 64) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,Z7735,(R u1 Z89 1)⟩,⟨(R Z1119 u24 24),(R (R Z4827 u8 8) u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1824,Z6182,Z1824,Z1824⟩,⟨(R (R Z2677 u84 84) u120 120),Z6950,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z300,(R (R Z3983 u8 8) u72 72),Z300,Z300⟩,⟨Z1337,(R (R Z4962 u76 76) u120 120),Z1337,Z1337⟩,⟨(R u39 Z1981 39),Z6365,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R Z2916 u61 61),(R Z7199 u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R Z559 u76 76),Z4184,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1430,(R (R Z5356 u84 84) u106 106),Z1430,Z1430⟩,⟨(R u108 Z2273 108),Z6580,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3205,(R Z7394 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R Z799 u8 8),(R (R (R Z4746 u8 8) u72 72) u76 76),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u29 Z1565 29),Z5986,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),(R Z6784 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3500,Z7517,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R Z7765 u64 64),(R u65 Z127 65)⟩,⟨Z1146,(R (R Z4849 u8 8) u72 72),Z1146,Z1146⟩,⟨(R u108 Z1853 108),Z6228,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2737,(R Z7030 u64 64),Z2737,Z2737⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4008 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1356,(R (R Z5014 u76 76) u106 106),Z1356,Z1356⟩,⟨Z2042,Z6406,Z2042,Z2042⟩,⟨Z2990,Z7257,Z2990,Z2990⟩⟩,⟨⟨(R Z588 u44 44),(R Z4308 u84 84),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u29 Z1474 29),Z5429,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),Z6624,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3317,(R Z7435 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4766 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1631 u24 24) u64 64),Z6022,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u49 Z2526 49),Z6812,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3568,Z7544,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3637,Z7625,(R u65 Z29 65)⟩,⟨Z991,(R (R (R Z4790 u8 8) u72 72) u84 84),Z991,Z991⟩,⟨Z1729,Z6086,Z1729,Z1729⟩,⟨(R u49 Z2579 49),Z6851,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z194,Z3859,Z7808,Z194⟩,⟨Z1193,(R (R (R Z4887 u8 8) u72 72) u106 106),Z1193,Z1193⟩,⟨Z1931,(R Z6298 u80 80),Z1931,Z1931⟩,⟨Z2785,Z7091,Z2785,Z2785⟩⟩,⟨⟨Z491,(R (R Z4043 u8 8) u72 72),Z491,Z491⟩,⟨Z1396,(R Z5196 u84 84),Z1396,Z1396⟩,⟨Z2155,Z6500,Z2155,Z2155⟩,⟨(R (R Z3048 u124 124) u127 127),Z7311,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z714,Z4584,Z714,Z714⟩,⟨Z1500,(R Z5618 u106 106),Z1500,Z1500⟩,⟨(R u109 Z2359 109),Z6692,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3376,(R Z7462 u80 80),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3686,Z7718,(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),(R (R Z4811 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1800,Z6150,Z1800,Z1800⟩,⟨(R u113 Z2617 113),(R Z6877 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z282,Z3883,Z7846,Z282⟩,⟨Z1304,(R Z4928 u76 76),Z1304,Z1304⟩,⟨Z1963,(R Z6338 u80 80),Z1963,Z1963⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7162 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z528,(R (R Z4105 u76 76) u120 120),Z528,Z528⟩,⟨(R u60 Z1417 60),(R Z5317 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2218 108),Z6546,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7369 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z776,(R (R (R Z4733 u8 8) u72 72) u76 76),Z776,Z776⟩,⟨(R u93 Z1532 93),Z5956,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u108 Z2472 108),Z6768,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3462,(R (R Z7487 u64 64) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3737,Z7742,(R u1 Z99 1)⟩,⟨(R u88 Z1125 88),(R (R Z4832 u8 8) u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1831,Z6196,Z1831,Z1831⟩,⟨Z2681,Z6990,Z2681,Z2681⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z3991 u8 8) u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1344,(R (R Z4972 u76 76) u106 106),Z1344,Z1344⟩,⟨(R u39 Z1989 39),Z6370,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2933 113),Z7206,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z563 u76 76),Z4216,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1440,(R Z5373 u84 84),Z1440,Z1440⟩,⟨(R (R u108 (R (R Z2294 u76 76) u106 106) 108) u124 124),Z6588,(R (R u108 (R (R Z2294 u76 76) u106 106) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u106 106) 108) u124 124)⟩,⟨Z3209,(R Z7398 u80 80),Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4752 u8 8) u72 72) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5994,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2513 113),(R Z6789 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3527,Z7522,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z139,Z3793,Z7774,Z139⟩,⟨Z1167,(R (R Z4854 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u108 Z1858 108),Z6238,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2749,(R Z7053 u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4014 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,(R (R Z5025 u76 76) u120 120),Z1360,Z1360⟩,⟨(R (R Z2077 u103 103) u120 120),Z6416,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7266,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4364,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),(R Z5474 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),Z6656,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3323,(R Z7440 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z934,(R (R Z4771 u8 8) u72 72),Z934,Z934⟩,⟨(R u88 Z1641 88),Z6032,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2531 49),Z6829,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3575,(R Z7556 u64 64),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36251 ok36251)
